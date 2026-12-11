import NeumeCore.Editing.Track

/-!
# 通用两阶段检查引擎

不依赖具体工作区或时间线容器：第一阶段传输由调用方提供 `transport` 回调，
第二阶段按 `ChannelSpec` 在抽象上下文 `Ctx` 上做静态摘要裁决或 `:probe` 放行。
全程无短路聚合全部错误，单条失败即一票否决；通过后按遍历序折叠端口绑定（同端口后写覆盖前写）。
-/
set_option autoImplicit false

namespace NeumeCore.Generic

/-- Channel 裁决阶段：静态期比对摘要，probe 期豁免静态裁决。 -/
inductive ResolveStage where
  | static
  | probe
  deriving Repr, DecidableEq

/-- 引擎端口引用。 -/
structure PortRef (Node Port : Type) where
  node : Node
  port : Port
  deriving Repr, DecidableEq

/-- 摘要比对结果。 -/
inductive DigestCheckResult (Payload : Type) where
  | ok (payload : Payload)
  | conflict (expectedDigest actualDigest : String)
  deriving Repr, DecidableEq

/-- 对当前底料计算摘要并与 `patch.baseDigest` 零容忍比对。 -/
def resolveDigest {Base Payload : Type} (digest : Base → String)
    (patch : EditPatch Payload) (freshBase : Base) : DigestCheckResult Payload :=
  let actual := digest freshBase
  if actual == patch.baseDigest then
    .ok patch.payload
  else
    .conflict patch.baseDigest actual

/-- 引擎无关的 Channel 规约：在抽象上下文 `Ctx` 上投影底料并扇出端口绑定。 -/
structure ChannelSpec (Ctx Payload Base ProjErr Node Port Val : Type) where
  resolveStage : ResolveStage := .static
  projection : Ctx → EditPatch Payload → Except ProjErr Base
  target : EditPatch Payload → Payload → List (PortRef Node Port × Val)

/-- Channel 注册表（按 channel 名称索引）。 -/
abbrev ChannelRegistry (Ctx Payload Base ProjErr Node Port Val : Type) :=
  List (String × ChannelSpec Ctx Payload Base ProjErr Node Port Val)

/-- 四类检查失败原因。 -/
inductive CheckEntryKind (ProjErr : Type) where
  | transport (reason : DeadReason)
  | unknownChannel
  | conflict (expectedDigest actualDigest : String)
  | projectionFailed (err : ProjErr)
  deriving Repr, DecidableEq

/-- 单条检查失败条目。 -/
structure CheckEntry (Payload ProjErr : Type) where
  kind : CheckEntryKind ProjErr
  trackId : TrackId
  patch : EditPatch Payload
  channel : String
  deriving Repr, DecidableEq

/-- 两阶段检查的最终裁决。 -/
inductive Verdict (Payload ProjErr Node Port Val : Type) where
  | passed
      (interventions : List (PortRef Node Port × Val))
      (survivors : List (EditPatch Payload))
  | failed (entries : List (CheckEntry Payload ProjErr))
  deriving Repr, DecidableEq

/-- 把单条 transport 死亡记录包装为 `CheckEntry`。 -/
def mkTransportEntry {Payload ProjErr : Type}
    (patch : EditPatch Payload) (reason : DeadReason) : CheckEntry Payload ProjErr :=
  { kind := .transport reason
    trackId := patch.trackId
    patch := patch
    channel := patch.channel }

/-- 对单条幸存 patch 按指定 `ChannelSpec` 执行裁决。 -/
def resolveOne {Ctx Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ctx : Ctx)
    (patch : EditPatch Payload)
    (spec : ChannelSpec Ctx Payload Base ProjErr Node Port Val) :
    Except (CheckEntry Payload ProjErr) Payload :=
  match spec.resolveStage with
  | .probe => .ok patch.payload
  | .static =>
      match spec.projection ctx patch with
      | .error err =>
          .error
            { kind := .projectionFailed err
              trackId := patch.trackId
              patch := patch
              channel := patch.channel }
      | .ok freshBase =>
          match resolveDigest digest patch freshBase with
          | .ok payload => .ok payload
          | .conflict exp act =>
              .error
                { kind := .conflict exp act
                  trackId := patch.trackId
                  patch := patch
                  channel := patch.channel }

/-- 按 channel 注册表裁决单条幸存 patch。 -/
def resolvePatch {Ctx Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ctx : Ctx)
    (channels : ChannelRegistry Ctx Payload Base ProjErr Node Port Val)
    (patch : EditPatch Payload) :
    Except (CheckEntry Payload ProjErr) Payload :=
  match lookupAssoc channels patch.channel with
  | none =>
      .error
        { kind := .unknownChannel
          trackId := patch.trackId
          patch := patch
          channel := patch.channel }
  | some spec => resolveOne digest ctx patch spec

/-- 对全部幸存 patch 无短路逐条裁决，精确划分为 `(resolved, entries)`。 -/
def resolveAll {Ctx Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ctx : Ctx)
    (channels : ChannelRegistry Ctx Payload Base ProjErr Node Port Val) :
    List (EditPatch Payload) →
    List (EditPatch Payload × Payload) × List (CheckEntry Payload ProjErr)
  | [] => ([], [])
  | patch :: rest =>
      let (okRest, errRest) := resolveAll digest ctx channels rest
      match resolvePatch digest ctx channels patch with
      | .ok payload => ((patch, payload) :: okRest, errRest)
      | .error entry => (okRest, entry :: errRest)

/-- 将一组 `(PortRef, Val)` 绑定按顺序写入累加映射（同端口后写覆盖前写）。 -/
def putBindings {Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (acc : List (PortRef Node Port × Val))
    (bindings : List (PortRef Node Port × Val)) :
    List (PortRef Node Port × Val) :=
  bindings.foldl (fun inner (portRef, val) => putAssoc inner portRef val) acc

/-- 折叠单条已裁决 patch 的端口绑定。 -/
def foldChannel {Ctx Payload Base ProjErr Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (channels : ChannelRegistry Ctx Payload Base ProjErr Node Port Val)
    (acc : List (PortRef Node Port × Val)) (entry : EditPatch Payload × Payload) :
    List (PortRef Node Port × Val) :=
  match lookupAssoc channels entry.1.channel with
  | none => acc
  | some spec => putBindings acc (spec.target entry.1 entry.2)

/-- 把通过裁决的 `(patch, payload)` 列表折叠为无重复端口键的引擎干预映射。 -/
def foldResolved {Ctx Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (channels : ChannelRegistry Ctx Payload Base ProjErr Node Port Val)
    (resolved : List (EditPatch Payload × Payload)) :
    List (PortRef Node Port × Val) :=
  resolved.foldl (foldChannel channels) []

/--
通用两阶段检查总入口：
1. 调用宿主提供的 `transport` 回调；
2. 对幸存 patch 无短路跑 Resolve；
3. 合并两阶段条目：空则折叠端口返回 `.passed`，非空则一票否决返回 `.failed`。
-/
def runCheckWith {Ctx Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (transport : Ctx → List (EditPatch Payload) × List (CheckEntry Payload ProjErr))
    (digest : Base → String)
    (ctx : Ctx)
    (channels : ChannelRegistry Ctx Payload Base ProjErr Node Port Val) :
    Verdict Payload ProjErr Node Port Val :=
  let (survivors, transportEntries) := transport ctx
  let (resolved, resolveEntries) := resolveAll digest ctx channels survivors
  match transportEntries ++ resolveEntries with
  | [] => .passed (foldResolved channels resolved) survivors
  | entries => .failed entries

end NeumeCore.Generic
