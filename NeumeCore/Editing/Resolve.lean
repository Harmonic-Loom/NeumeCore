import NeumeCore.Editing.Workspace

/-!
# NeumeCore.Resolve

引擎无关的两阶段检查与端口折叠（镜像 `Coconut.Render.Resolve` 与 `Tamale.Patch.resolve/2`）。

设计要点：
- **两阶段流水线（`runCheck`）**：
  1. **Transport（`transportAll`）**：遍历工作区全部轨道（`Workspace.allTracks`，含 globals），
     复用既有 `WarpProvider.forCoord` 与 `Track.transportPatches`；传输失败者转化为
     `CheckEntryKind.transport` 条目。
  2. **Resolve（`resolveAll`）**：对幸存 patch 按 `channel` 查找调用方传入的 `ChannelSpec`：
     - 未注册 channel → `CheckEntryKind.unknownChannel`；
     - `resolveStage = .probe` → 跳过静态 digest 裁决（不调用 `projection` / `digest`），原样放行 payload；
     - `resolveStage = .static` → 调用 `projection ws patch` 产出当前底料，再以 `digest` 与
       `patch.baseDigest` 零容忍比对，失配记 `CheckEntryKind.conflict`，投影失败记 `CheckEntryKind.projectionFailed`。
- **无短路聚合 + 单条一票否决**：两阶段全部条目合并聚合，仅当合并列表为空时返回
  `Verdict.passed interventions survivors`；存在任意一条失败即整体返回 `Verdict.failed entries`。
- **端口折叠（`foldResolved`）**：通过裁决的 `(patch, payload)` 经各 channel 的 `target` 扇出为
  `(PortRef, Val)` 绑定列表，按遍历序以 `putAssoc` 折叠（同端口后写覆盖前写，端口键无重复）。
- 本模块保持彻底引擎无关：不引入语音学、音素、声库、ONNX 或运行时执行身份。
-/

set_option autoImplicit false

namespace NeumeCore
namespace Resolve

/-- Channel 裁决阶段：静态期由 Coconut 比对 digest，probe 期放行给上层宿主裁决。 -/
inductive ResolveStage where
  | static
  | probe
  deriving Repr, DecidableEq

/-- 引擎端口引用（镜像 `{:port, node, port}`）。 -/
structure PortRef (Node Port : Type) where
  node : Node
  port : Port
  deriving Repr, DecidableEq

/-- 摘要比对结果（镜像 `Tamale.Patch.resolve/2`）。 -/
inductive DigestCheckResult (Payload : Type) where
  | ok (payload : Payload)
  | conflict (expectedDigest actualDigest : String)
  deriving Repr, DecidableEq

/-- 镜像 `Tamale.Patch.resolve/2`：对当前底料计算摘要并与 `patch.baseDigest` 零容忍比对。 -/
def resolveDigest {Base Payload : Type} (digest : Base → String)
    (patch : EditPatch Payload) (freshBase : Base) : DigestCheckResult Payload :=
  let actual := digest freshBase
  if actual == patch.baseDigest then
    .ok patch.payload
  else
    .conflict patch.baseDigest actual

/--
引擎无关的 Channel 规约（镜像 `Coconut.Render.Channel`）。
- `resolveStage`：`.static` 走 `projection` + `digest` 比对；`.probe` 跳过静态裁决原样放行 payload；
- `projection`：从当前工作区与已 transport 的 patch 投影出当前底料；
- `target`：把裁决通过的 `(patch, payload)` 扇出为端口绑定列表（单端口为单元素列表，fanout 为多元素列表）。
-/
structure ChannelSpec (V Meta Extras Payload Base ProjErr Node Port Val : Type) where
  resolveStage : ResolveStage := .static
  projection : Workspace V Meta Extras Payload → EditPatch Payload → Except ProjErr Base
  target : EditPatch Payload → Payload → List (PortRef Node Port × Val)

/-- Channel 注册表（按 channel 名称索引）。 -/
abbrev ChannelRegistry (V Meta Extras Payload Base ProjErr Node Port Val : Type) :=
  List (String × ChannelSpec V Meta Extras Payload Base ProjErr Node Port Val)

/-- 四类检查失败原因（镜像 `Coconut.Render.Resolve.check_entry` 的 `kind`）。 -/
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

/-- 两阶段检查的最终裁决（镜像 `run_check/3` 返回值）。 -/
inductive Verdict (Payload ProjErr Node Port Val : Type) where
  | passed
      (interventions : List (PortRef Node Port × Val))
      (survivors : List (EditPatch Payload))
  | failed (entries : List (CheckEntry Payload ProjErr))
  deriving Repr, DecidableEq

/-- 统计工作区全部轨道（含 globals）上的存活 patch 总数。 -/
def totalPatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) : Nat :=
  ((Workspace.allTracks ws).map (fun (_, t) => t.patches.length)).sum

-- ============================================================
-- 阶段一：Transport
-- ============================================================

/-- 把单条 transport 死亡记录包装为 `CheckEntry`。 -/
def mkTransportEntry {Payload ProjErr : Type}
    (patch : EditPatch Payload) (reason : DeadReason) : CheckEntry Payload ProjErr :=
  { kind := .transport reason
    trackId := patch.trackId
    patch := patch
    channel := patch.channel }

/-- 对单条轨道执行检查期 Transport（空 patch 列表快速短路返回空对）。 -/
def transportTrack {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (track : Track V Meta Extras Payload) :
    List (EditPatch Payload) × List (CheckEntry Payload ProjErr) :=
  if track.patches.isEmpty then
    ([], [])
  else
    let provider :=
      WarpProvider.forCoord track.coordDomain track.spansByVersion (Track.metricAnchors track.patches)
        (Workspace.warpContext ws track)
    let (survivors, dead) := Track.transportPatches track (some provider)
    let entries := dead.map (fun (p, reason) => mkTransportEntry p reason)
    (survivors, entries)

/-- 对轨道列表顺序执行检查期 Transport，保持轨道与轨道内 patch 的原始顺序。 -/
def transportTracks {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload) :
    List (TrackId × Track V Meta Extras Payload) →
    List (EditPatch Payload) × List (CheckEntry Payload ProjErr)
  | [] => ([], [])
  | (_, track) :: rest =>
      let (surv, entries) := transportTrack (ProjErr := ProjErr) ws track
      let (survRest, entriesRest) := transportTracks ws rest
      (surv ++ survRest, entries ++ entriesRest)

/-- 对工作区全部轨道（globals 在前，tracks 在后）执行检查期 Transport。 -/
def transportAll {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload) :
    List (EditPatch Payload) × List (CheckEntry Payload ProjErr) :=
  transportTracks ws (Workspace.allTracks ws)

-- ============================================================
-- 阶段二：Resolve
-- ============================================================

/-- 对单条幸存 patch 按指定 `ChannelSpec` 执行裁决。 -/
def resolveOne {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (patch : EditPatch Payload)
    (spec : ChannelSpec V Meta Extras Payload Base ProjErr Node Port Val) :
    Except (CheckEntry Payload ProjErr) Payload :=
  match spec.resolveStage with
  | .probe => .ok patch.payload
  | .static =>
      match spec.projection ws patch with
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
def resolvePatch {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry V Meta Extras Payload Base ProjErr Node Port Val)
    (patch : EditPatch Payload) :
    Except (CheckEntry Payload ProjErr) Payload :=
  match lookupAssoc channels patch.channel with
  | none =>
      .error
        { kind := .unknownChannel
          trackId := patch.trackId
          patch := patch
          channel := patch.channel }
  | some spec => resolveOne digest ws patch spec

/-- 对全部幸存 patch 无短路逐条裁决，精确划分为 `(resolved, entries)`。 -/
def resolveAll {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry V Meta Extras Payload Base ProjErr Node Port Val) :
    List (EditPatch Payload) →
    List (EditPatch Payload × Payload) × List (CheckEntry Payload ProjErr)
  | [] => ([], [])
  | patch :: rest =>
      let (okRest, errRest) := resolveAll digest ws channels rest
      match resolvePatch digest ws channels patch with
      | .ok payload => ((patch, payload) :: okRest, errRest)
      | .error entry => (okRest, entry :: errRest)

-- ============================================================
-- 端口折叠与总入口
-- ============================================================

/-- 将一组 `(PortRef, Val)` 绑定按顺序写入累加映射（同端口后写覆盖前写）。 -/
def putBindings {Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (acc : List (PortRef Node Port × Val))
    (bindings : List (PortRef Node Port × Val)) :
    List (PortRef Node Port × Val) :=
  bindings.foldl (fun inner (portRef, val) => putAssoc inner portRef val) acc

/-- 把通过裁决的 `(patch, payload)` 列表折叠为无重复端口键的引擎干预映射。 -/
def foldResolved {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (channels : ChannelRegistry V Meta Extras Payload Base ProjErr Node Port Val)
    (resolved : List (EditPatch Payload × Payload)) :
    List (PortRef Node Port × Val) :=
  resolved.foldl
    (fun acc (patch, payload) =>
      match lookupAssoc channels patch.channel with
      | none => acc
      | some spec => putBindings acc (spec.target patch payload))
    []

/--
两阶段检查总入口（镜像 `Coconut.Render.Resolve.run_check/3`）：
1. 对全工作区轨道跑 Transport；
2. 对幸存 patch 无短路跑 Resolve；
3. 合并两阶段条目：空则折叠端口返回 `.passed`，非空则一票否决返回 `.failed`。
-/
def runCheck {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry V Meta Extras Payload Base ProjErr Node Port Val) :
    Verdict Payload ProjErr Node Port Val :=
  let (survivors, transportEntries) := transportAll (ProjErr := ProjErr) ws
  let (resolved, resolveEntries) := resolveAll digest ws channels survivors
  match transportEntries ++ resolveEntries with
  | [] => .passed (foldResolved channels resolved) survivors
  | entries => .failed entries

end Resolve
end NeumeCore
