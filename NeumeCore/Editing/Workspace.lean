import NeumeCore.Editing.Track

/-!
# NeumeCore.Workspace

多轨编辑聚合根（镜像 `Coconut.Edit.Workspace`）。

设计要点：
- 双命名空间硬隔离：`globals`（`"global:"` 前缀，含内建 `"global:tempo"`）与普通 `tracks` 互不相交；
  全局轨不可删除，普通轨不可携带 `:tempo_derive` 能力。
- 全局 `editVersion` 演进律：动谱面批次、`addTrack` / `removeTrack`、`putTrackExtras` 严格 `+1`；
  `renameTrack`、`putTrackMetadata`、`setTimeSigs`、patch 挂卸与排空坟场均不递增。
- `applyBatches` 五步原子流水线：乐观锁校验 → 逐轨 `Space.applyBatch` + `recordClock` + `Track.sync` →
  触及轨状态复检 → 写时 `transportTouchedTracks`（`patchesAdd` 不参与本轮 transport）→
  若触及 `"global:tempo"` 则触发 `echoTempoTransport`（仅迁移未触及 `:tick` 轨的 `:frame` Metric 锚，
  避免同批触及轨二次迁移，音频轨与非 `:frame` 锚原样不动）。
- Patch ID 铸造参数化为纯函数 `PatchIdMinter := Nat → Nat → PatchId`：Workspace 单调序号
  保证同轨不碰撞，`seenPatchIds` 保证坟场排空后也不复用；resolved ID 原样透传以支撑重放。
- `seenTrackIds` 禁止删轨后的同名重建；`tempoStepsByEditVersion` 保存完整历史快照，
  历史 tempo 查询不得混用当前 `elementsById`。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 拍号 `(分子, 分母)`，要求两者均严格为正。 -/
abbrev TimeSig := Nat × Nat

/-- 拍号事件 `(小节号, 拍号)`；小节号从 1 开始且严格递增。 -/
abbrev TimeSigEvent := Nat × TimeSig

/-- 纯函数式 Patch ID 铸造器：输入 Workspace 单调序号与批内下标，resolved 命令重放时保留铸造结果。 -/
abbrev PatchIdMinter := Nat → Nat → PatchId

/-- 默认确定性 Patch ID 铸造器；ID 只在所属 Workspace 的 Track 内保证唯一。 -/
def defaultPatchIdMinter : PatchIdMinter :=
  fun seq idx => s!"Patch_{seq}_{idx}"

/-- 工作区级错误集合（镜像 `Coconut.Edit.Workspace` 全部守卫）。 -/
inductive WorkspaceError where
  | invalidTpqn (tpqn : Nat)
  | invalidFrameRate (rate : Coord)
  | invalidTimeSigs
  | globalIdReserved (trackId : TrackId)
  | trackIdTaken (trackId : TrackId)
  | trackIdRetired (trackId : TrackId)
  | unregisteredTrackId (trackId : TrackId)
  | tempoTrackInTracks (trackId : TrackId)
  | invalidGlobalTrack (keyId trackId : TrackId)
  | invalidTempoTrack (kind : TrackKind)
  | duplicateTrackKey (trackId : TrackId)
  | globalTrackImmutable (trackId : TrackId)
  | unknownTrack (trackId : TrackId)
  | emptyBatches
  | versionConflict (expected actual : Version)
  | spaceError (trackId : TrackId) (err : SpaceError ElemId)
  | trackInvalid (trackId : TrackId) (err : TrackError)
  | missingFrameRate
  | anchorCoordMismatch (anchorCoord trackDomain : CoordDomain)
  | duplicatePatchDiscard
  | unknownPatch (trackId : TrackId) (patchId : PatchId)
  | ambiguousPatch (trackId : TrackId) (patchId : PatchId)
  deriving Repr, DecidableEq

/-- 单个轨道编辑批次：`(trackId, ops, sideChanges)`。 -/
abbrev TrackBatch (V Payload : Type) := TrackId × List (Op ElemId) × SideChanges V Payload

/-- 工程多轨编辑工作区（镜像 `Coconut.Edit.Workspace`）。 -/
structure Workspace (V Meta Extras Payload : Type) where
  id : String
  editVersion : Version := 0
  tracks : List (TrackId × Track V Meta Extras Payload) := []
  globals : List (TrackId × Track V Meta Extras Payload) := []
  /-- 已分配 Track ID 的永久墓碑，删除轨道时不得清除。 -/
  seenTrackIds : List TrackId := ["global:tempo"]
  /-- 每次 attach 都递增，resolved 重放走同样的状态演进。 -/
  nextPatchSeq : Nat := 0
  /-- tempo 的完整编辑版本快照；历史查询绝不回读当前元素表。 -/
  tempoStepsByEditVersion : List (Version × List WarpProvider.TempoStep) := [(0, [])]
  tpqn : Nat := 480
  frameRate : Option Coord := none
  timeSigs : List TimeSigEvent := [(1, (4, 4))]
  deriving Repr, DecidableEq

namespace Workspace

def globalPrefix : String := "global:"
def tempoGlobalId : TrackId := "global:tempo"

/-- 判断轨道 ID 是否属于全局保留命名空间（使用 `List.isPrefixOf` 保持内核可规约）。 -/
def isGlobalId (trackId : TrackId) : Bool :=
  globalPrefix.toList.isPrefixOf trackId.toList

/-- 构造默认内建 `"global:tempo"` 轨道。 -/
def defaultTempoTrack {V Meta Extras Payload : Type} (meta0 : Meta) (extras0 : Extras) :
    Track V Meta Extras Payload :=
  { id := tempoGlobalId, kind := .tempo, metadata := meta0, extras := extras0 }

/-- 构造带内建 `"global:tempo"` 全局轨的全新工作区。 -/
def empty {V Meta Extras Payload : Type} (id : String) (meta0 : Meta) (extras0 : Extras)
    (tpqn : Nat := 480) (frameRate : Option Coord := none) :
    Workspace V Meta Extras Payload :=
  { id := id
    editVersion := 0
    tracks := []
    globals := [(tempoGlobalId, defaultTempoTrack meta0 extras0)]
    seenTrackIds := [tempoGlobalId]
    nextPatchSeq := 0
    tempoStepsByEditVersion := [(0, [])]
    tpqn := tpqn
    frameRate := frameRate
    timeSigs := [(1, (4, 4))] }

-- ============================================================
-- 拍号与全量工作区校验
-- ============================================================

def validTimeSigBool (sig : TimeSig) : Bool :=
  decide (0 < sig.1 ∧ 0 < sig.2)

def strictlyAscendingBars : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyAscendingBars (b :: rest)

/-- 拍号合法性：首条位于第 1 小节，所有小节号 ≥ 1 且严格递增，拍号分子分母均为正。 -/
def validTimeSigsBool : List TimeSigEvent → Bool
  | (1, sig) :: rest =>
      validTimeSigBool sig &&
      rest.all (fun (bar, s) => decide (1 ≤ bar) && validTimeSigBool s) &&
      strictlyAscendingBars (1 :: rest.map Prod.fst)
  | _ => false

/-- 按 `"global:"` 前缀自动路由查询轨道。 -/
def fetchTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId) :
    Except WorkspaceError (Track V Meta Extras Payload) :=
  let tbl := if isGlobalId trackId then ws.globals else ws.tracks
  match lookupAssoc tbl trackId with
  | some t => .ok t
  | none => .error (.unknownTrack trackId)

/-- 按 `"global:"` 前缀自动路由写回轨道。 -/
def putTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload) :
    Workspace V Meta Extras Payload :=
  if isGlobalId track.id then
    { ws with globals := putAssoc ws.globals track.id track }
  else
    { ws with tracks := putAssoc ws.tracks track.id track }

/-- 全部轨道列表（globals 在前，tracks 在后）。 -/
def allTracks {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) : List (TrackId × Track V Meta Extras Payload) :=
  ws.globals ++ ws.tracks

private def checkGlobalsList {V Meta Extras Payload : Type} :
    List (TrackId × Track V Meta Extras Payload) → Except WorkspaceError Unit
  | [] => .ok ()
  | (k, t) :: rest =>
      if !(isGlobalId k) || k != t.id then
        .error (.invalidGlobalTrack k t.id)
      else
        checkGlobalsList rest

private def checkTracksList {V Meta Extras Payload : Type} :
    List (TrackId × Track V Meta Extras Payload) → Except WorkspaceError Unit
  | [] => .ok ()
  | (k, t) :: rest =>
      if isGlobalId k then
        .error (.globalIdReserved k)
      else if k != t.id then
        .error (.invalidGlobalTrack k t.id)
      else if t.kind.supportsTempoDerive then
        .error (.tempoTrackInTracks k)
      else
        checkTracksList rest

private def checkTrackStatesList {V Meta Extras Payload : Type} :
    List (TrackId × Track V Meta Extras Payload) → Except WorkspaceError Unit
  | [] => .ok ()
  | (tid, t) :: rest =>
      match Track.validateFullState t with
      | .ok () => checkTrackStatesList rest
      | .error e => .error (.trackInvalid tid e)

private def checkSeenTracksList {V Meta Extras Payload : Type} (seen : List TrackId) :
    List (TrackId × Track V Meta Extras Payload) → Except WorkspaceError Unit
  | [] => .ok ()
  | (tid, _) :: rest =>
      if seen.contains tid then checkSeenTracksList seen rest
      else .error (.unregisteredTrackId tid)

/-- 全量校验工作区结构与所有轨道状态不变量。 -/
def validate {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) : Except WorkspaceError Unit := do
  if ws.tpqn = 0 then
    .error (.invalidTpqn ws.tpqn)
  else
    match ws.frameRate with
    | some r =>
        if !(decide ((0 : Coord) < r)) then .error (.invalidFrameRate r)
        else pure ()
    | none => pure ()
    if !(validTimeSigsBool ws.timeSigs) then
      .error .invalidTimeSigs
    else if !(uniqueKeysBool (ws.globals.map Prod.fst)) then
      .error (.duplicateTrackKey "globals")
    else if !(uniqueKeysBool (ws.tracks.map Prod.fst)) then
      .error (.duplicateTrackKey "tracks")
    else
      match firstDuplicate ws.seenTrackIds with
      | some tid => .error (.duplicateTrackKey tid)
      | none =>
          checkSeenTracksList ws.seenTrackIds (allTracks ws)
          checkGlobalsList ws.globals
          checkTracksList ws.tracks
          match lookupAssoc ws.globals tempoGlobalId with
          | none => pure ()
          | some t =>
              if t.kind.supportsTempoDerive then pure ()
              else .error (.invalidTempoTrack t.kind)
          checkTrackStatesList (allTracks ws)

-- ============================================================
-- 轨道结构与轻量字段操作
-- ============================================================

/-- 校验锚点坐标系与轨道域兼容性（仅允许同域，或 `:frame` 锚挂于 `:tick` 轨且已声明 `frameRate`）。 -/
def checkAnchorDomain {V Meta Extras Payload : Type}
    (patch : EditPatch Payload) (track : Track V Meta Extras Payload)
    (ws : Workspace V Meta Extras Payload) : Except WorkspaceError Unit :=
  match patch.anchor with
  | .metric m =>
      let dom := track.coordDomain
      if m.coord = dom then
        .ok ()
      else if m.coord = .frame && dom = .tick then
        match ws.frameRate with
        | none => .error .missingFrameRate
        | some _ => .ok ()
      else
        .error (.anchorCoordMismatch m.coord dom)
  | _ => .ok ()

/-- 对同一批即将入库的 Patch 逐个执行锚点域检查，不跳过失败项后的状态写入。 -/
def validatePatchDomains {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload) :
    List (EditPatch Payload) → Except WorkspaceError Unit
  | [] => .ok ()
  | p :: rest => do
      checkAnchorDomain p track ws
      validatePatchDomains ws track rest

/-- 新增普通轨道：拒绝保留前缀、重复或退役 ID、tempo 类型；递增 `editVersion`。 -/
def addTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  if isGlobalId track.id then
    .error (.globalIdReserved track.id)
  else if (lookupAssoc ws.tracks track.id).isSome then
    .error (.trackIdTaken track.id)
  else if ws.seenTrackIds.contains track.id then
    .error (.trackIdRetired track.id)
  else if track.kind.supportsTempoDerive then
    .error (.tempoTrackInTracks track.id)
  else
    match Track.validateState track with
    | .error e => .error (.trackInvalid track.id e)
    | .ok () =>
        match Track.validateIdentityState track with
        | .error e => .error (.trackInvalid track.id e)
        | .ok () =>
            validatePatchDomains ws track track.patches
            .ok { ws with
              tracks := putAssoc ws.tracks track.id track
              seenTrackIds := ws.seenTrackIds ++ [track.id]
              editVersion := ws.editVersion + 1 }

/-- 删除普通轨道：禁止删除全局轨；递增 `editVersion`。 -/
def removeTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId) :
    Except WorkspaceError (Workspace V Meta Extras Payload) :=
  if isGlobalId trackId && (lookupAssoc ws.globals trackId).isSome then
    .error (.globalTrackImmutable trackId)
  else if (lookupAssoc ws.tracks trackId).isNone then
    .error (.unknownTrack trackId)
  else
    .ok { ws with
      tracks := removeAssoc ws.tracks trackId
      editVersion := ws.editVersion + 1 }

/-- 重命名轨道（纯展示注解，不递增 `editVersion`）。 -/
def renameTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId) (name : Option String) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  let track ← fetchTrack ws trackId
  .ok (putTrack ws { track with name := name })

/-- 替换轨道展示 `metadata`（不递增 `editVersion`）。 -/
def putTrackMetadata {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId) (metadata : Meta) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  let track ← fetchTrack ws trackId
  let updated := { track with metadata := metadata }
  match Track.validateState updated with
  | .error e => .error (.trackInvalid trackId e)
  | .ok () => .ok (putTrack ws updated)

/-- 替换轨道宿主 `extras`（可能参与合成输入，递增 `editVersion`）。 -/
def putTrackExtras {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId) (extras : Extras) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  let track ← fetchTrack ws trackId
  let updated := { track with extras := extras }
  match Track.validateState updated with
  | .error e => .error (.trackInvalid trackId e)
  | .ok () =>
      .ok (putTrack { ws with editVersion := ws.editVersion + 1 } updated)

/-- 替换工程拍号表（纯显示网格数据，不递增 `editVersion`）。 -/
def setTimeSigs {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (events : List TimeSigEvent) :
    Except WorkspaceError (Workspace V Meta Extras Payload) :=
  if validTimeSigsBool events then
    .ok { ws with timeSigs := events }
  else
    .error .invalidTimeSigs

/-- 截断指定轨道的历史日志并同步保留 `spansByVersion`/`versionClock` 基线。 -/
def truncateTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId) (oldestLiveVersion : Version) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  let track ← fetchTrack ws trackId
  .ok (putTrack ws (Track.truncate track oldestLiveVersion))

-- ============================================================
-- Patch 挂载、丢弃与坟场排空
-- ============================================================

/-- 若 patch 未指定 ID 则用纯铸造器分配，已有 ID 原样透传（保证 resolved 重放幂等）。 -/
def mintPatchId {Payload : Type} (minter : PatchIdMinter) (seq idx : Nat)
    (patch : EditPatch Payload) : EditPatch Payload :=
  match patch.id with
  | some _ => patch
  | none => { patch with id := some (minter seq idx) }

/-- 挂载单条 patch：永久去重、登记墓碑并推进单调序号；不递增 `editVersion`。 -/
def attachPatch {V Meta Extras Payload : Type} (minter : PatchIdMinter)
    (seq idx : Nat) (ws : Workspace V Meta Extras Payload)
    (patch : EditPatch Payload) :
    Except WorkspaceError (Workspace V Meta Extras Payload × EditPatch Payload) := do
  let track ← fetchTrack ws patch.trackId
  checkAnchorDomain patch track ws
  let minted := mintPatchId minter seq idx patch
  let reserved ← match Track.reservePatches track [minted] with
    | .ok t => .ok t
    | .error e => .error (.trackInvalid track.id e)
  let track' := { reserved with patches := reserved.patches ++ [minted] }
  .ok ({ (putTrack ws track') with nextPatchSeq := ws.nextPatchSeq + 1 }, minted)

def attachPatchesLoop {V Meta Extras Payload : Type} (minter : PatchIdMinter) :
    Nat → Workspace V Meta Extras Payload →
    List (EditPatch Payload) → List (EditPatch Payload) →
    Except WorkspaceError (Workspace V Meta Extras Payload × List (EditPatch Payload))
  | _, ws, [], acc => .ok (ws, acc.reverse)
  | idx, ws, p :: rest, acc => do
      let (ws', minted) ← attachPatch minter ws.nextPatchSeq idx ws p
      attachPatchesLoop minter (idx + 1) ws' rest (minted :: acc)

/-- 按输入顺序挂载一批 patch，返回更新后工作区与铸造后的 patch 列表（不递增 `editVersion`）。 -/
def attachPatches {V Meta Extras Payload : Type} (minter : PatchIdMinter)
    (ws : Workspace V Meta Extras Payload) (patches : List (EditPatch Payload)) :
    Except WorkspaceError (Workspace V Meta Extras Payload × List (EditPatch Payload)) :=
  attachPatchesLoop minter 0 ws patches []

def validateDiscardRefs {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) :
    List (TrackId × PatchId) → Except WorkspaceError Unit
  | [] => .ok ()
  | (tid, pid) :: rest => do
      let track ← fetchTrack ws tid
      let cnt := (track.patches.filter (fun p => p.id == some pid)).length
      if cnt = 1 then
        validateDiscardRefs ws rest
      else if cnt = 0 then
        .error (.unknownPatch tid pid)
      else
        .error (.ambiguousPatch tid pid)

def discardPatchOne {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (entry : TrackId × PatchId × String) :
    Workspace V Meta Extras Payload :=
  let (tid, pid, reason) := entry
  match fetchTrack ws tid with
  | .error _ => ws
  | .ok track =>
      let discarded := track.patches.filter (fun p => p.id == some pid)
      let active := track.patches.filter (fun p => p.id != some pid)
      let deadAdded := discarded.map (fun p => (p, DeadReason.discarded reason))
      putTrack ws { track with patches := active, deadPatches := track.deadPatches ++ deadAdded }

/-- 原子丢弃一批存活 patch 至各自轨道坟场（先全量校验，再统一移动，不递增 `editVersion`）。 -/
def discardPatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload)
    (entries : List (TrackId × PatchId × String)) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  let refs := entries.map (fun (tid, pid, _) => (tid, pid))
  if !(uniqueKeysBool refs) then
    .error .duplicatePatchDiscard
  else
    validateDiscardRefs ws refs
    .ok (entries.foldl discardPatchOne ws)

/-- 排空全部轨道（含全局轨）的 patch 坟场并返回排空列表（不递增 `editVersion`）。 -/
def takeDeadPatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) :
    List (EditPatch Payload × DeadReason) × Workspace V Meta Extras Payload :=
  let dead := (allTracks ws).flatMap (fun (_, t) => t.deadPatches)
  let ws' := (allTracks ws).foldl
    (fun acc (_, t) => putTrack acc { t with deadPatches := [] })
    ws
  (dead, ws')

-- ============================================================
-- 跨轨 Tempo 关联与 WarpContext
-- ============================================================

/-- 投影当前内建 tempo 轨的完整阶梯。 -/
def currentTempoSteps {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) : List WarpProvider.TempoStep :=
  match lookupAssoc ws.globals tempoGlobalId with
  | none => []
  | some tempo => tempo.currentTempoSteps

/-- 查询 `editVersion` 时刻的 tempo 快照；空阶梯与缺失快照都表示当前无可用 tempo。 -/
def tempoStepsAt {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (editVer : Version) : Option (List WarpProvider.TempoStep) :=
  match latestAt ws.tempoStepsByEditVersion editVer with
  | none => none
  | some (_, []) => none
  | some (_, steps) => some steps

/-- 触及 tempo 的批次在 transport/echo 前记录完整编辑版本快照。 -/
def recordTempoSnapshot {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (newVersion : Version)
    (batches : List (TrackBatch V Payload)) : Workspace V Meta Extras Payload :=
  if (batches.map Prod.fst).contains tempoGlobalId then
    { ws with
      tempoStepsByEditVersion :=
        putAssoc ws.tempoStepsByEditVersion newVersion (currentTempoSteps ws) }
  else
    ws

/-- 为单条轨道构造 `WarpProvider.FrameContext`（供写时 transport 与 check 共享）。 -/
def warpContext {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload) :
    Option WarpProvider.FrameContext :=
  match ws.frameRate with
  | none => none
  | some fps =>
      some
        { tempoPairAt := fun version =>
            match track.editVersionAt version with
            | none => none
            | some e =>
                if e = 0 then none
                else
                  match tempoStepsAt ws (e - 1), tempoStepsAt ws e with
                  | some sOld, some sNew => some (sOld, sNew)
                  | _, _ => none
          frameRate := fps
          tpqn := ws.tpqn }

-- ============================================================
-- Tempo Echo（§5 item 4：tempo 变更后的跨轨回声迁移）
-- ============================================================

/-- 判断轨道上是否存在 `:frame` Metric 锚。 -/
def hasFrameAnchor {V Meta Extras Payload : Type} (track : Track V Meta Extras Payload) : Bool :=
  track.patches.any fun p =>
    match p.anchor with
    | .metric m => m.coord == .frame
    | _ => false

/-- 对单条 patch 执行 tempo echo：仅迁移 `:frame` Metric 锚，其余锚原样存活。 -/
def echoAnchor {Payload : Type} (warp : Warp) (patch : EditPatch Payload) :
    Except DeadReason (EditPatch Payload) :=
  match patch.anchor with
  | .metric m =>
      if m.coord = .frame then
        match Warp.mapInterval warp m.start m.stop with
        | .ok (.ok (newStart, newStop)) =>
            .ok { patch with anchor := .metric { m with start := newStart, stop := newStop } }
        | .ok res => .error (.echoMapResult res)
        | .error _ => .error (.echoMapResult .undefined)
      else
        .ok patch
  | _ => .ok patch

/-- `applyEcho` 的尾递归核心。 -/
def applyEchoGo {Payload : Type} (warp : Warp)
    (survAcc : List (EditPatch Payload))
    (deadAcc : List (EditPatch Payload × DeadReason)) :
    List (EditPatch Payload) →
    List (EditPatch Payload) × List (EditPatch Payload × DeadReason)
  | [] => (survAcc.reverse, deadAcc.reverse)
  | p :: rest =>
      match echoAnchor warp p with
      | .ok p' => applyEchoGo warp (p' :: survAcc) deadAcc rest
      | .error reason => applyEchoGo warp survAcc ((p, reason) :: deadAcc) rest

/-- 对单轨应用 `tempoShift` warp，存活者更新锚点，失败者进入坟场（不丢不重）。 -/
def applyEcho {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload) (warp : Warp) :
    Workspace V Meta Extras Payload :=
  let (survivors, dead) := applyEchoGo warp [] [] track.patches
  putTrack ws { track with patches := survivors, deadPatches := track.deadPatches ++ dead }

/-- 当 `tempoShift` 构造失败时，仅将本轨 `:frame` Metric 锚可见判死，其余锚原样保留。 -/
def killFrameAnchors {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload)
    (reason : WarpConstructionError) : Workspace V Meta Extras Payload :=
  let isFramePatch (p : EditPatch Payload) : Bool :=
    match p.anchor with
    | .metric m => m.coord == .frame
    | _ => false
  let framePatches := track.patches.filter isFramePatch
  let others := track.patches.filter (fun p => !(isFramePatch p))
  let dead := framePatches.map (fun p => (p, DeadReason.echoWarpFailed reason))
  putTrack ws { track with patches := others, deadPatches := track.deadPatches ++ dead }

/-- 对单条需回声的 `:tick` 轨计算 `tempoShift` 并迁移其 `:frame` 锚。 -/
def echoTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload)
    (stepsOld stepsNew : Option (List WarpProvider.TempoStep)) : Workspace V Meta Extras Payload :=
  match ws.frameRate with
  | none => killFrameAnchors ws track .invalidFrameRate
  | some fps =>
      match WarpProvider.tempoShift stepsOld stepsNew fps ws.tpqn (Track.metricAnchors track.patches) with
      | .ok warp => applyEcho ws track warp
      | .error err => killFrameAnchors ws track err

/-- 单轨 echo 门禁：跳过同批已触及轨、非 `:tick` 域轨（如音频轨）及无 `:frame` 锚轨道。 -/
def maybeEchoTrack {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId)
    (track : Track V Meta Extras Payload)
    (stepsOld stepsNew : Option (List WarpProvider.TempoStep)) (touched : List TrackId) :
    Workspace V Meta Extras Payload :=
  if touched.contains trackId || track.coordDomain != .tick || !(hasFrameAnchor track) then
    ws
  else
    echoTrack ws track stepsOld stepsNew

/--
Tempo Echo 总入口（镜像 `echo_tempo_transport/2`）：
仅当 `"global:tempo"` 在本批触及轨中时运行；遍历全部轨道对符合条件的轨执行 `maybeEchoTrack`。
-/
def echoTempoTransport {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (batches : List (TrackBatch V Payload)) :
    Workspace V Meta Extras Payload :=
  let touched := batches.map Prod.fst
  if touched.contains tempoGlobalId then
    let stepsOld := tempoStepsAt ws (ws.editVersion - 1)
    let stepsNew := tempoStepsAt ws ws.editVersion
    (allTracks ws).foldl
      (fun acc (tid, track) => maybeEchoTrack acc tid track stepsOld stepsNew touched)
      ws
  else
    ws

-- ============================================================
-- 批量原子编辑 applyBatches（五步流水线）
-- ============================================================

def applyTrackBatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload)
    (batches : List (TrackBatch V Payload)) (newVersion : Version) :
    Except WorkspaceError (Workspace V Meta Extras Payload) :=
  batches.foldlM
    (fun acc (tid, ops, changes) => do
      let track ← fetchTrack acc tid
      match Space.applyBatch track.space ops with
      | .error e => .error (.spaceError tid e)
      | .ok space' =>
          let clock' := track.recordClock space'.version newVersion
          let synced := Track.sync { track with space := space', versionClock := clock' }
            space'.version changes
          validatePatchDomains acc synced changes.patchesAdd
          let reserved ← match Track.reservePatches synced changes.patchesAdd with
            | .ok t => .ok t
            | .error e => .error (.trackInvalid tid e)
          .ok (putTrack acc reserved))
    ws

def validateTouchedTracks {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (batches : List (TrackBatch V Payload)) :
    Except WorkspaceError Unit :=
  batches.foldlM
    (fun () (tid, _, _) => do
      let track ← fetchTrack ws tid
      match Track.validateState track with
      | .ok () => .ok ()
      | .error e => .error (.trackInvalid tid e))
    ()

def collectTouchedPatches {V Payload : Type} :
    List (TrackBatch V Payload) → List (TrackId × List (EditPatch Payload))
  | [] => []
  | (tid, _, changes) :: rest =>
      let tail := collectTouchedPatches rest
      match lookupAssoc tail tid with
      | some existing => putAssoc tail tid (changes.patchesAdd ++ existing)
      | none => (tid, changes.patchesAdd) :: tail

/-- 对单条触及轨执行写时 transport，再挂载本批新增的 `patchesAdd`（不经本轮 transport）。 -/
def transportTrackPatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId)
    (patchesAdd : List (EditPatch Payload)) : Workspace V Meta Extras Payload :=
  match fetchTrack ws trackId with
  | .error _ => ws
  | .ok track =>
      let provider :=
        WarpProvider.forCoord
          track.coordDomain
          track.spansByVersion
          (Track.metricAnchors track.patches)
          (warpContext ws track)
      let (survivors, dead) := Track.transportPatches track (some provider)
      let track' :=
        { track with
          patches := survivors ++ patchesAdd
          deadPatches := track.deadPatches ++ dead }
      putTrack ws track'

/-- 对所有触及轨执行写时 transport。 -/
def transportTouchedTracks {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (batches : List (TrackBatch V Payload)) :
    Workspace V Meta Extras Payload :=
  (collectTouchedPatches batches).foldl
    (fun acc (tid, patchesAdd) => transportTrackPatches acc tid patchesAdd)
    ws

/--
原子提交一批多轨操作（镜像 `Workspace.apply_batches/3`）：
1. 非空检查 + 外部乐观锁校验 `ws.editVersion == expectedVersion`；
2. 逐轨执行 `Space.applyBatch`、记录 `versionClock`、同步旁表；
3. 复检全部触及轨的状态不变量；
4. 递增 `editVersion`，触及 tempo 时记录完整快照，再对触及轨执行写时 transport；
5. 若触及 `"global:tempo"`，执行 `echoTempoTransport`。
-/
def applyBatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (expectedVersion : Version)
    (batches : List (TrackBatch V Payload)) :
    Except WorkspaceError (Workspace V Meta Extras Payload) := do
  if batches.isEmpty then
    .error .emptyBatches
  else if ws.editVersion ≠ expectedVersion then
    .error (.versionConflict expectedVersion ws.editVersion)
  else
    let newVersion := ws.editVersion + 1
    let ws1 ← applyTrackBatches ws batches newVersion
    validateTouchedTracks ws1 batches
    let ws2 := recordTempoSnapshot { ws1 with editVersion := newVersion } newVersion batches
    let ws3 := transportTouchedTracks ws2 batches
    .ok (echoTempoTransport ws3 batches)

/-- 单轨便捷入口。 -/
def applyBatch {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (trackId : TrackId)
    (expectedVersion : Version) (ops : List (Op ElemId))
    (changes : SideChanges V Payload) :
    Except WorkspaceError (Workspace V Meta Extras Payload) :=
  applyBatches ws expectedVersion [(trackId, ops, changes)]

end Workspace
end NeumeCore
