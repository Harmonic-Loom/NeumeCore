import NeumeCore.Editing.History
import NeumeCore.Editing.Track

/-!
# NeumeCore.RuntimeSpec

轻量纯状态机三件套：
1. `RenderJob`：五态纯值渲染任务状态机（镜像 `Neume.RenderJob`）；
2. `MixRouting`：轨道 mix 参数校验与 `solo`/`mute` 路由决策（镜像 `Neume.TrackConfig` 与 `Neume.MixPipeline.audible_tracks/1`）；
3. `GlobalsGate` & `TrackGlobals`：引擎全局旋钮门禁（镜像 `Coconut.Render.Engine`）与轨道 `extras[:neume][:globals]` 合并/无壳清理（镜像 `Neume.Editor.update_globals/2`）。

本模块只建模纯值语义，不含 OTP 进程、并发队列、取消令牌实现或音频 DSP。
-/

set_option autoImplicit false

namespace NeumeCore

-- ============================================================
-- 1. RenderJob 五态纯值状态机
-- ============================================================

/-- 渲染任务五种状态（`completed` / `failed` / `cancelled` 为终态）。 -/
inductive RenderJobStatus where
  | queued
  | running
  | completed
  | failed
  | cancelled
  deriving Repr, DecidableEq

namespace RenderJobStatus

/-- 判断是否为终态（终态拒绝一切后续状态转移）。 -/
def isTerminal : RenderJobStatus → Bool
  | .queued | .running => false
  | .completed | .failed | .cancelled => true

end RenderJobStatus

/-- 渲染任务领域值：钉住提交时的 `sourcePin`（Coconut History node id）。 -/
structure RenderJob (Artifact Err : Type) where
  id : String
  projectId : String
  sourcePin : NodeId
  status : RenderJobStatus := .queued
  artifact : Option Artifact := none
  error : Option Err := none
  deriving Repr, DecidableEq

/-- 渲染任务构造与状态转移错误。 -/
inductive RenderJobError where
  | emptyJobId
  | emptyProjectId
  | missingArtifact
  | missingFailureReason
  | invalidTransition (fromStatus toStatus : RenderJobStatus)
  deriving Repr, DecidableEq

namespace RenderJob

/-- 渲染任务结构不变量：标识非空，且产物/错误字段与状态严格对应。 -/
def Valid {Artifact Err : Type} (job : RenderJob Artifact Err) : Prop :=
  job.id ≠ "" ∧
  job.projectId ≠ "" ∧
  match job.status with
  | .queued | .running | .cancelled => job.artifact = none ∧ job.error = none
  | .completed => job.artifact.isSome = true ∧ job.error = none
  | .failed => job.artifact = none ∧ job.error.isSome = true

/-- 创建钉住 `sourcePin` 的排队中渲染任务。 -/
def new {Artifact Err : Type} (id projectId : String) (sourcePin : NodeId) :
    Except RenderJobError (RenderJob Artifact Err) :=
  if id = "" then
    .error .emptyJobId
  else if projectId = "" then
    .error .emptyProjectId
  else
    .ok
      { id := id
        projectId := projectId
        sourcePin := sourcePin
        status := .queued
        artifact := none
        error := none }

/-- 把排队中任务转移为运行中。 -/
def start {Artifact Err : Type} (job : RenderJob Artifact Err) :
    Except RenderJobError (RenderJob Artifact Err) :=
  match job.status with
  | .queued => .ok { job with status := .running }
  | s => .error (.invalidTransition s .running)

/-- 用渲染制品完成运行中任务（缺少制品时拒绝）。 -/
def complete {Artifact Err : Type} (job : RenderJob Artifact Err) (artifact : Option Artifact) :
    Except RenderJobError (RenderJob Artifact Err) :=
  match job.status with
  | .running =>
      match artifact with
      | some a => .ok { job with status := .completed, artifact := some a, error := none }
      | none => .error .missingArtifact
  | s => .error (.invalidTransition s .completed)

/-- 用失败原因终止运行中任务（缺少原因时拒绝）。 -/
def fail {Artifact Err : Type} (job : RenderJob Artifact Err) (reason : Option Err) :
    Except RenderJobError (RenderJob Artifact Err) :=
  match job.status with
  | .running =>
      match reason with
      | some r => .ok { job with status := .failed, artifact := none, error := some r }
      | none => .error .missingFailureReason
  | s => .error (.invalidTransition s .failed)

/-- 协作取消排队中或运行中任务；终态不可再次取消。 -/
def cancel {Artifact Err : Type} (job : RenderJob Artifact Err) :
    Except RenderJobError (RenderJob Artifact Err) :=
  match job.status with
  | .queued | .running => .ok { job with status := .cancelled }
  | s => .error (.invalidTransition s .cancelled)

end RenderJob

-- ============================================================
-- 2. Mix 配置校验与 solo/mute 路由
-- ============================================================

/-- 轨道持久化 mix 配置（镜像 `Neume.TrackConfig`）。 -/
structure TrackMix where
  gain : Coord := 1
  pan : Coord := 0
  mute : Bool := false
  solo : Bool := false
  deriving Repr, DecidableEq

namespace TrackMix

def default : TrackMix := { gain := 1, pan := 0, mute := false, solo := false }

/-- 合法域：`gain ≥ 0` 且 `-1 ≤ pan ≤ 1`。 -/
def Valid (m : TrackMix) : Prop :=
  (0 : Coord) ≤ m.gain ∧ (-1 : Coord) ≤ m.pan ∧ m.pan ≤ 1

/-- 可执行合法性判定。 -/
def validate (m : TrackMix) : Bool :=
  decide ((0 : Coord) ≤ m.gain) && decide ((-1 : Coord) ≤ m.pan) && decide (m.pan ≤ 1)

end TrackMix

/-- 参与 solo/mute 路由的抽象轨道条目（载荷对路由完全不透明）。 -/
structure RoutableTrack (Payload : Type) where
  trackId : TrackId
  mix : TrackMix
  payload : Payload
  deriving Repr, DecidableEq

namespace MixRouting

/-- 仅修改载荷而不触碰 `trackId` 与 `mix`（用于刻画路由与音符内容无关）。 -/
def mapPayload {α β : Type} (f : α → β) (t : RoutableTrack α) : RoutableTrack β :=
  { trackId := t.trackId, mix := t.mix, payload := f t.payload }

/-- 按 `trackId` 升序稳定插入（相等 `trackId` 保留原顺序）。 -/
def insertByTrackId {Payload : Type} (t : RoutableTrack Payload) :
    List (RoutableTrack Payload) → List (RoutableTrack Payload)
  | [] => [t]
  | current :: rest =>
      if decide (t.trackId ≤ current.trackId) then
        t :: current :: rest
      else
        current :: insertByTrackId t rest

/-- 本地稳定排序，保证混音图构建顺序确定。 -/
def sortByTrackId {Payload : Type} :
    List (RoutableTrack Payload) → List (RoutableTrack Payload)
  | [] => []
  | t :: rest => insertByTrackId t (sortByTrackId rest)

/-- 单条轨道在已知是否存在 solo 轨时的发声判定。 -/
def isAudible {Payload : Type} (hasSolo : Bool) (t : RoutableTrack Payload) : Bool :=
  !t.mix.mute && (!hasSolo || t.mix.solo)

/--
`MixPipeline.audible_tracks/1` 纯投影：
- 先按 `trackId` 排序；
- 无 solo 轨时保留所有非 mute 轨；
- 存在 solo 轨时只保留 solo 且非 mute 轨（mute 始终压制 solo）。
-/
def audibleTracks {Payload : Type} (tracks : List (RoutableTrack Payload)) :
    List (RoutableTrack Payload) :=
  let sorted := sortByTrackId tracks
  let hasSolo := sorted.any (fun t => t.mix.solo)
  sorted.filter (isAudible hasSolo)

end MixRouting

-- ============================================================
-- 3. Globals 门禁与轨道 Extras 同步
-- ============================================================

/-- 全局旋钮值：精确有理数或符号枚举值。 -/
inductive GlobalValue where
  | num (val : Coord)
  | sym (val : String)
  deriving Repr, DecidableEq

/-- 引擎能力声明中的单键规格（镜像 `Coconut.Render.Engine.global_spec`）。 -/
inductive GlobalSpec where
  | range (lo hi : Coord)
  | enum (allowed : List String)
  deriving Repr, DecidableEq

/-- Globals 门禁失败原因。 -/
inductive GlobalReason where
  | unknownGlobal
  | notANumber
  | outOfRange (lo hi : Coord)
  | notInEnum (allowed : List String)
  deriving Repr, DecidableEq

/-- 单条 globals 门禁失败记录。 -/
structure GlobalEntry where
  key : String
  reason : GlobalReason
  deriving Repr, DecidableEq

/-- Globals 门禁总裁决（无短路聚合，单条一票否决）。 -/
inductive GlobalsVerdict where
  | passed
  | vetoed (entries : List GlobalEntry)
  deriving Repr, DecidableEq

namespace GlobalsGate

/-- 校验单个值是否符合声明的 `GlobalSpec`。 -/
def conform (spec : GlobalSpec) (val : GlobalValue) : Except GlobalReason Unit :=
  match spec, val with
  | .range lo hi, .num x =>
      if decide (lo ≤ x) && decide (x ≤ hi) then
        .ok ()
      else
        .error (.outOfRange lo hi)
  | .range _ _, .sym _ => .error .notANumber
  | .enum allowed, .sym s =>
      if allowed.contains s then
        .ok ()
      else
        .error (.notInEnum allowed)
  | .enum allowed, .num _ => .error (.notInEnum allowed)

/-- 校验单条 `(key, val)`；通过返回 `none`，失败返回 `some entry`。 -/
def checkGlobal (declared : List (String × GlobalSpec)) (key : String) (val : GlobalValue) :
    Option GlobalEntry :=
  match lookupAssoc declared key with
  | none => some { key := key, reason := .unknownGlobal }
  | some spec =>
      match conform spec val with
      | .ok () => none
      | .error reason => some { key := key, reason := reason }

/-- 无短路聚合全部不合法 globals 条目。 -/
def validateGlobals (declared : List (String × GlobalSpec))
    (globals : List (String × GlobalValue)) : List GlobalEntry :=
  globals.filterMap (fun (k, v) => checkGlobal declared k v)

/-- Globals 门禁总入口：空错误表放行，非空一票否决。 -/
def runGate (declared : List (String × GlobalSpec))
    (globals : List (String × GlobalValue)) : GlobalsVerdict :=
  match validateGlobals declared globals with
  | [] => .passed
  | entries => .vetoed entries

end GlobalsGate

/-- 轨道 `extras[:neume]` 命名空间结构（镜像 `Neume.Editor` / `Neume.TrackConfig`）。 -/
structure NeumeExtras where
  globals : Option (List (String × GlobalValue)) := none
  voicebank : Option String := none
  mix : Option TrackMix := none
  deriving Repr, DecidableEq

namespace TrackGlobals

/-- key 合并：`some v` 覆盖写入，`none` 删除该键（镜像 `Editor.merge_knobs/2`）。 -/
def mergeKnobs (current : List (String × GlobalValue))
    (updates : List (String × Option GlobalValue)) : List (String × GlobalValue) :=
  updates.foldl
    (fun acc (k, mv) =>
      match mv with
      | none => removeAssoc acc k
      | some v => putAssoc acc k v)
    current

/-- 读取轨道当前挂载的 globals（缺失时为空列表）。 -/
def mountedGlobals (ns : Option NeumeExtras) : List (String × GlobalValue) :=
  match ns with
  | none => []
  | some e => e.globals.getD []

/--
写回 `extras[:neume][:globals]`（镜像 `Editor.put_ns_globals/2`）：
- `globals = []` 时摘除 `:globals` 字段；
- 若命名空间所有字段均空，则整体摘除 `extras[:neume]`，空写不留壳。
-/
def putNsGlobals (ns : Option NeumeExtras) (globals : List (String × GlobalValue)) :
    Option NeumeExtras :=
  let base := ns.getD {}
  let nextGlobals := if globals.isEmpty then none else some globals
  let updated := { base with globals := nextGlobals }
  if updated.globals.isNone && updated.voicebank.isNone && updated.mix.isNone then
    none
  else
    some updated

/--
更新轨道 globals 并决定是否产生历史边（镜像 `Editor.update_globals/2` 的 `put_globals`）：
- 规范化写回后与原 `ns` 相等 → 返回 `none`（无变化不落历史边）；
- 有变化 → 返回 `some nextNs`（应经 `Command.putTrackExtras` 落一条历史边）。
-/
def updateGlobalsEdge (ns : Option NeumeExtras)
    (updates : List (String × Option GlobalValue)) : Option (Option NeumeExtras) :=
  let merged := mergeKnobs (mountedGlobals ns) updates
  let nextNs := putNsGlobals ns merged
  if nextNs = ns then none else some nextNs

end TrackGlobals

end NeumeCore
