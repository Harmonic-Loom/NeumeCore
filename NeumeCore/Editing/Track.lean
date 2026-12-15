import NeumeCore.Editing.WarpProvider
import NeumeCore.Temporal.SpaceLaws

/-!
# NeumeCore.Track

轨道聚合模型（镜像 `Coconut.Edit.Track` 与 `Coconut.Edit.Patch`）。

设计要点：
- 以代数类型 `TrackKind`（`vocal | tempo | audio`）替代 Elixir 模块反射，直接决定
  `coordDomain`（`:tick | :frame`）与 `:tempo_derive` 能力。
- 每条轨道持有 `Space ElemId` 与六张旁表：`elementsById`、`spansByVersion`、
  `versionClock`、`patches`、`deadPatches`、`seenPatchIds`；Patch ID 在 Track 内永不复用。
- 写时同步 `sync` 更新元素表、稀疏区间快照表并在 transport 前移除 `patchesRemove`；
  `transportPatches` 把存活 patch 精确划分为 `(survivors, dead)`（不静默丢弃）。
- `truncate` 同步截断 `space`、`spansByVersion` 与 `versionClock`，对后两者保留
  `≤ oldestLiveVersion` 的最新基线，确保存活日志条目的快照与时钟查询不变。
-/

set_option autoImplicit false

namespace NeumeCore

abbrev TrackId := String
abbrev ElemId := String
abbrev PatchId := String

/-- Patch 在所属 Workspace 内按 Track 隔离；跨 Workspace 的持久引用须由宿主再加 Workspace 身份。 -/
abbrev PatchRef := TrackId × PatchId

/-- 通用关联表查找。 -/
def lookupAssoc {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else lookupAssoc rest target

/-- 通用关联表写入/原地更新（不引入重复键）。 -/
def putAssoc {K V : Type} [DecidableEq K] : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k' = k then (k, v) :: rest
      else (k', v') :: putAssoc rest k v

/-- 通用关联表按键删除。 -/
def removeAssoc {K V : Type} [DecidableEq K] : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k =>
      if k' = k then removeAssoc rest k
      else (k', v') :: removeAssoc rest k

/-- 检查字符串键列表是否无重复。 -/
def uniqueKeysBool {K : Type} [DecidableEq K] : List K → Bool
  | [] => true
  | k :: rest => !(rest.contains k) && uniqueKeysBool rest

/-- 返回列表中的首个重复键。 -/
def firstDuplicate {K : Type} [DecidableEq K] : List K → Option K
  | [] => none
  | k :: rest => if rest.contains k then some k else firstDuplicate rest

/-- 检查两个键列表是否表示同一有限集合。 -/
def sameKeySetBool {K : Type} [DecidableEq K] (xs ys : List K) : Bool :=
  xs.all (fun k => ys.contains k) && ys.all (fun k => xs.contains k)

/-- 取版本号不超过 `version` 的最新记录（同版本取靠后者，与 `WarpProvider.spansAt` 一致）。 -/
def latestAt {α : Type} (table : List (Version × α)) (version : Version) :
    Option (Version × α) :=
  let rec loop (best : Option (Version × α)) : List (Version × α) → Option (Version × α)
    | [] => best
    | (v, val) :: rest =>
        if v ≤ version then
          match best with
          | none => loop (some (v, val)) rest
          | some (bestV, _) =>
              if v ≥ bestV then loop (some (v, val)) rest else loop best rest
        else
          loop best rest
  loop none table

/-- 取版本表中的最新一条记录（最大版本号；同版本取靠后者）。 -/
def latestEntry {α : Type} (table : List (Version × α)) : Option (Version × α) :=
  let rec loop (best : Option (Version × α)) : List (Version × α) → Option (Version × α)
    | [] => best
    | (v, val) :: rest =>
        match best with
        | none => loop (some (v, val)) rest
        | some (bestV, _) =>
            if v ≥ bestV then loop (some (v, val)) rest else loop best rest
  loop none table

/--
带基线保留的版本表截断（镜像 `Track.truncate/2` 与 `truncate_clock/2`）：
保留所有 `v > cut` 的条目，并额外保留 `≤ cut` 中最新的一条作为基线。
-/
def truncateVersioned {α : Type} (table : List (Version × α)) (cut : Version) :
    List (Version × α) :=
  let kept := table.filter (fun entry => decide (cut < entry.1))
  match latestAt table cut with
  | none => kept
  | some baseline => baseline :: kept

/-- 轨道类型：以封闭代数类型替代 Elixir 运行时模块反射。 -/
inductive TrackKind where
  | vocal
  | tempo
  | audio
  deriving Repr, DecidableEq

namespace TrackKind

/-- 轨道的原生时间坐标系。 -/
def coordDomain : TrackKind → CoordDomain
  | .vocal => .tick
  | .tempo => .tick
  | .audio => .frame

/-- 是否具备 `:tempo_derive` 能力（保留给 `"global:tempo"` 槽位）。 -/
def supportsTempoDerive : TrackKind → Bool
  | .tempo => true
  | _ => false

end TrackKind

/-- 轨道元素负载：tempo 轨携带精确整数 milli-bpm，其余轨携带泛化业务负载 `V`。 -/
inductive TrackElement (V : Type) where
  | content (val : V)
  | tempo (milliBpm : Nat)
  deriving Repr, DecidableEq

/-- 挂载于轨道上的用户干预（镜像 `Coconut.Edit.Patch`）。 -/
structure EditPatch (Payload : Type) where
  id : Option PatchId
  trackId : TrackId
  anchor : Anchor ElemId CoordDomain
  channel : String := "default"
  baseDigest : String := ""
  anchorVersion : Nat := 1
  payload : Payload
  deriving Repr, DecidableEq

/-- Patch 进入轨道坟场时的可见失败原因。 -/
inductive DeadReason where
  | transportResult (res : Transport.Result ElemId CoordDomain)
  | transportError (err : Transport.Error ElemId WarpProviderError)
  | echoMapResult (res : Coverage)
  | echoWarpFailed (err : WarpConstructionError)
  | discarded (reason : String)
  deriving Repr, DecidableEq

/-- 旁表增量：写入或墓碑删除。 -/
inductive Delta (α : Type) where
  | upsert (val : α)
  | delete
  deriving Repr, DecidableEq

/-- 单个批次附带的旁表变更（镜像 `Coconut.Edit.Operation.side_changes`）。 -/
structure SideChanges (V Payload : Type) where
  elements : List (ElemId × Delta (TrackElement V)) := []
  spanSnapshot : List (ElemId × Delta Interval) := []
  patchesRemove : List PatchId := []
  patchesAdd : List (EditPatch Payload) := []
  deriving Repr, DecidableEq

/-- 轨道状态校验错误。 -/
inductive TrackError where
  | duplicateTrackIds
  | elementsTableMismatch
  | spansTableMismatch
  | invalidTrackSpan (id : ElemId) (span : Interval)
  | missingPatchId
  | duplicatePatchId (patchId : PatchId)
  | patchTrackMismatch (expected actual : TrackId)
  | unregisteredPatchId (patchId : PatchId)
  deriving Repr, DecidableEq

/-- 轨道完整状态（镜像 `Coconut.Edit.Track`）。 -/
structure Track (V Meta Extras Payload : Type) where
  id : TrackId
  kind : TrackKind
  name : Option String := none
  metadata : Meta
  extras : Extras
  space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] }
  spansByVersion : TrackSpans ElemId := []
  versionClock : List (Version × Version) := []
  elementsById : List (ElemId × TrackElement V) := []
  patches : List (EditPatch Payload) := []
  deadPatches : List (EditPatch Payload × DeadReason) := []
  /-- 永久身份墓碑：坟场排空、旁表移除均不得清除。 -/
  seenPatchIds : List PatchId := []
  deriving Repr, DecidableEq

namespace Track

/-- 轨道的原生坐标系。 -/
def coordDomain {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload) : CoordDomain :=
  t.kind.coordDomain

/-- 最新一份已记录的区间快照表（`Move`-only 批次不写快照，因此可能落后于 `space.version`）。 -/
def latestSpans {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload) :
    List (ElemId × Interval) :=
  match latestEntry t.spansByVersion with
  | none => []
  | some (_, spans) => spans

/-- 版本号不超过 `version` 的最新区间快照。 -/
def spansAt {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (version : Version) : List (ElemId × Interval) :=
  WarpProvider.spansAt t.spansByVersion version

/-- 查单轨 `Space` 版本对应的工程 `editVersion`（精确命中优先，否则取 `≤ version` 最新记录）。 -/
def editVersionAt {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (version : Version) : Option Version :=
  (latestAt t.versionClock version).map Prod.snd

/--
记录单轨 `version_clock`：纯内容编辑（空 op 批次）不递增 `Space.version`，
不得覆写既有 clock 条目的提交时刻。
-/
def recordClock {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (newSpaceVersion newEditVersion : Version) : List (Version × Version) :=
  if newSpaceVersion = t.space.version then
    t.versionClock
  else
    putAssoc t.versionClock newSpaceVersion newEditVersion

/-- 将增量列表应用到关联表。 -/
def applyDeltas {α : Type} (table : List (ElemId × α))
    (deltas : List (ElemId × Delta α)) : List (ElemId × α) :=
  deltas.foldl
    (fun acc (id, d) =>
      match d with
      | .upsert val => putAssoc acc id val
      | .delete => removeAssoc acc id)
    table

/--
批次提交后同步轨道旁表（镜像 `Track.sync/3`）：
- 更新 `elementsById`；
- 仅当 `spanSnapshot` 非空时在 `newSpaceVersion` 写入最新区间快照；
- 在写时 transport 之前按 `PatchId` 移除 `patchesRemove`；
- `patchesAdd` 不在此处加入，而是在写时 transport 之后挂载。
-/
def sync {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (newSpaceVersion : Version) (changes : SideChanges V Payload) :
    Track V Meta Extras Payload :=
  let elements' :=
    if changes.elements.isEmpty then t.elementsById
    else applyDeltas t.elementsById changes.elements
  let spansByVersion' :=
    if changes.spanSnapshot.isEmpty then t.spansByVersion
    else
      let nextSpans := applyDeltas (latestSpans t) changes.spanSnapshot
      putAssoc t.spansByVersion newSpaceVersion nextSpans
  let patches' :=
    if changes.patchesRemove.isEmpty then t.patches
    else t.patches.filter (fun p =>
      match p.id with
      | some pid => !(changes.patchesRemove.contains pid)
      | none => true)
  { t with
    elementsById := elements'
    spansByVersion := spansByVersion'
    patches := patches' }

/-- 检查区间满足非负且严格正长度（`0 ≤ start < stop`）。 -/
def validSpanBool (span : Interval) : Bool :=
  decide ((0 : Coord) ≤ span.1 ∧ span.1 < span.2)

/-- 检查最新区间表中的每一项都满足 `0 ≤ start < stop`。 -/
def checkSpans : List (ElemId × Interval) → Except TrackError Unit
  | [] => .ok ()
  | (id, span) :: rest =>
      if validSpanBool span then checkSpans rest
      else .error (.invalidTrackSpan id span)

/-- 校验即将入库的 Patch：必须有未使用的 ID、归属本轨，且批内不重复。 -/
def validateNewPatches {Payload : Type} (trackId : TrackId) (seen : List PatchId) :
    List (EditPatch Payload) → Except TrackError Unit
  | [] => .ok ()
  | p :: rest =>
      match p.id with
      | none => .error .missingPatchId
      | some pid =>
          if p.trackId != trackId then
            .error (.patchTrackMismatch trackId p.trackId)
          else if seen.contains pid || rest.any (fun q => q.id == some pid) then
            .error (.duplicatePatchId pid)
          else
            validateNewPatches trackId seen rest

/-- 校验已入库 Patch：归属、ID 唯一性及永久墓碑登记缺一不可。 -/
def validateStoredPatches {Payload : Type} (trackId : TrackId) (seen : List PatchId) :
    List (EditPatch Payload) → Except TrackError Unit
  | [] => .ok ()
  | p :: rest =>
      match p.id with
      | none => .error .missingPatchId
      | some pid =>
          if p.trackId != trackId then
            .error (.patchTrackMismatch trackId p.trackId)
          else if rest.any (fun q => q.id == some pid) then
            .error (.duplicatePatchId pid)
          else if !(seen.contains pid) then
            .error (.unregisteredPatchId pid)
          else
            validateStoredPatches trackId seen rest

/-- 预登记一批新 Patch 的永久 ID；实际挂载可在后续 transport 完成后进行。 -/
def reservePatches {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (patches : List (EditPatch Payload)) : Except TrackError (Track V Meta Extras Payload) :=
  match validateNewPatches t.id t.seenPatchIds patches with
  | .error e => .error e
  | .ok () =>
      .ok { t with seenPatchIds := t.seenPatchIds ++ patches.filterMap (fun p => p.id) }

/-- 校验三表键集与 span；该结构谓词刻意不随 Patch 重排变化。 -/
def validateState {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload) :
    Except TrackError Unit := do
  let liveIds := t.space.ids
  let elemIds := t.elementsById.map Prod.fst
  let spanList := latestSpans t
  let spanIds := spanList.map Prod.fst
  if !(uniqueKeysBool liveIds) then
    .error .duplicateTrackIds
  else if !(uniqueKeysBool elemIds) || !(sameKeySetBool liveIds elemIds) then
    .error .elementsTableMismatch
  else if !(uniqueKeysBool spanIds) || !(sameKeySetBool liveIds spanIds) then
    .error .spansTableMismatch
  else
    checkSpans spanList

/-- 校验 Patch 归属、ID 唯一性和永久墓碑登记。 -/
def validateIdentityState {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload) :
    Except TrackError Unit :=
  match firstDuplicate t.seenPatchIds with
  | some pid => .error (.duplicatePatchId pid)
  | none => validateStoredPatches t.id t.seenPatchIds (t.patches ++ t.deadPatches.map Prod.fst)

/-- 单轨完整校验：结构合法性与 Patch 身份合法性分别判定、依次执行。 -/
def validateFullState {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload) :
    Except TrackError Unit := do
  validateState t
  validateIdentityState t

/-- 提取轨道上所有存活的 Metric 锚。 -/
def metricAnchors {Payload : Type} (patches : List (EditPatch Payload)) :
    List (Anchor.Metric CoordDomain) :=
  patches.filterMap fun p =>
    match p.anchor with
    | .metric m => some m
    | _ => none

/-- 单条 patch 沿轨道 `space` 运输。 -/
def transportOne {Payload : Type} (patch : EditPatch Payload) (space : Space ElemId)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError)) :
    Except (Transport.Error ElemId WarpProviderError) (Transport.Result ElemId CoordDomain) :=
  match patch.anchor with
  | .metric _ =>
      match provider with
      | none => .error .warpProviderRequired
      | some wp => Transport.transport patch.anchor space wp
  | _ =>
      Transport.transport patch.anchor space (fun _ _ => .error .warpProviderRequired)

/-- `transportPatches` 的尾递归核心。 -/
def transportPatchesGo {Payload : Type} (space : Space ElemId)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError))
    (survAcc : List (EditPatch Payload))
    (deadAcc : List (EditPatch Payload × DeadReason)) :
    List (EditPatch Payload) →
    List (EditPatch Payload) × List (EditPatch Payload × DeadReason)
  | [] => (survAcc.reverse, deadAcc.reverse)
  | p :: rest =>
      match transportOne p space provider with
      | .ok (.ok newAnchor) =>
          transportPatchesGo space provider ({ p with anchor := newAnchor } :: survAcc) deadAcc rest
      | .ok res =>
          transportPatchesGo space provider survAcc ((p, .transportResult res) :: deadAcc) rest
      | .error err =>
          transportPatchesGo space provider survAcc ((p, .transportError err) :: deadAcc) rest

/--
运输轨道全部存活 patch，精确划分为 `(survivors, dead)`：
- `.ok (.ok newAnchor)` 进入 `survivors`（保持原顺序，仅更新锚点）；
- 其余 `Transport.Result` 或 `Transport.Error` 进入 `dead`（携带可见失败原因）。
-/
def transportPatches {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError)) :
    List (EditPatch Payload) × List (EditPatch Payload × DeadReason) :=
  transportPatchesGo t.space provider [] [] t.patches

/-- 同步截断轨道的 `space`、`spansByVersion` 与 `versionClock`（后两者保留基线）。 -/
def truncate {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload)
    (oldestLiveVersion : Version) : Track V Meta Extras Payload :=
  { t with
    space := Space.truncate t.space oldestLiveVersion
    spansByVersion := truncateVersioned t.spansByVersion oldestLiveVersion
    versionClock := truncateVersioned t.versionClock oldestLiveVersion }

/-- 把非负整数坐标转回自然数 tick。 -/
def coordToTick? (c : Coord) : Option Nat :=
  if c.den = 1 ∧ 0 ≤ c.num then some c.num.toNat else none

private def insertTempoStep (s : WarpProvider.TempoStep) :
    List WarpProvider.TempoStep → List WarpProvider.TempoStep
  | [] => [s]
  | x :: xs => if s.1 ≤ x.1 then s :: x :: xs else x :: insertTempoStep s xs

private def sortTempoSteps : List WarpProvider.TempoStep → List WarpProvider.TempoStep
  | [] => []
  | x :: xs => insertTempoStep x (sortTempoSteps xs)

/-- 投影 Track **当前状态**的精确 tempo 阶梯；历史查询由 Workspace 的编辑版本快照负责。 -/
def currentTempoSteps {V Meta Extras Payload : Type} (t : Track V Meta Extras Payload) :
    List WarpProvider.TempoStep :=
  let raw :=
    (latestSpans t).filterMap fun (id, (start, _stop)) =>
      match coordToTick? start, lookupAssoc t.elementsById id with
      | some tick, some (.tempo milli) => some (tick, milli)
      | _, _ => none
  sortTempoSteps raw

end Track
end NeumeCore
