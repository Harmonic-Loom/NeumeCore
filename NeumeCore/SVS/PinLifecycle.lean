import NeumeCore.SVS.Workspace
import NeumeCore.Editing.WarpProvider
import NeumeCore.Generic.PinBinding
import NeumeCore.Generic.Anchor
import NeumeCore.Generic.CheckPipeline
import NeumeCore.Generic.Repatch

/-!
# NeumeCore.PinLifecycle

D4：Pin 生命周期编排的纯语义模型，覆盖四个协作面：
- 通道分派（`describe` / `base` / `expressible?` / `redirect` / `ensurePhonologyDigest`）；
- 降级（`Lower.lower`、`uniqueOutputPin`、非输出 later-write-wins）；
- 身份裁决（`adjudicate` 跳过 `modelOutputV1`）；
- 三阶段 `checkedProbe` 聚合（lowering 失败仍补跑裁决）、`repatch` 与 `replacePin`。

本模块只建模纯语义状态机与历史边纪律，不引入进程、worker 或编码格式。
-/

set_option autoImplicit false

namespace NeumeCore

namespace PinLifecycle

-- ============================================================
-- 1. Channel、Payload、Base 与错误类型
-- ============================================================

/-- 持久化底料（除 `modelOutputV1` 外均可由输入事实纯推导）。 -/
inductive PinBase where
  | scoreRegionV1 (base : ScoreRegionV1)
  | phonemeCorrespondenceV1 (base : PhonemeCorrespondenceV1)
  deriving Repr, DecidableEq

namespace PinBase

def schema : PinBase → BaseSchema
  | .scoreRegionV1 _ => .scoreRegionV1
  | .phonemeCorrespondenceV1 _ => .phonemeCorrespondenceV1

end PinBase

/-- D4 生命周期各阶段的 tagged error。 -/
inductive LifecycleError where
  | descriptorMismatch (schema : PayloadSchema)
  | unknownNote (noteId : ElemId)
  | unknownTrack (trackId : TrackId)
  | channelPayloadMismatch (channel : PinChannel) (schema : PayloadSchema)
  | outputExtractionRequired
  | missingPhonologyDigest (trackId : TrackId)
  | pitchOffsetOutOfRange (noteId : ElemId) (offset span : Int)
  | segmentRefMismatch (noteId : ElemId) (ref : SegmentRef)
  | phonemeIndexOutOfRange (index len : Nat)
  | invalidDurationValue (durationTick : Int)
  | baseChanged
  | identityUnavailable
  | outputBoundaryViolation (oldSchema newSchema : PayloadSchema)
  | patchNotAlive (patchId : String)
  | ambiguousOutputPins (channel : PinChannel) (noteId : ElemId)
  | missingPinSemantics
  | pinBaseSchemaMismatch (expected actual : BaseSchema)
  | stalePin (expected current : NodeId)
  | commitFailed (reason : HistoryError WorkspaceError)
  | wrongTrack (expected actual : TrackId)
  | staticTransportFailed (reason : DeadReason)
  | modelProbeFailed (reason : String)
  | anchorFailed (reason : Generic.Anchor.Error)
  deriving Repr, DecidableEq

-- ============================================================
-- 2. Channel 分派（`describe/1`）与谱面事实查询
-- ============================================================

def outputMatchesPinChannel : PinChannel → Output.OutputChannel → Bool
  | .pitch, .pitch => true
  | .duration, .duration => true
  | _, _ => false

/-- 校验 payload 与 channel 匹配并返回对应的 `Descriptor`（对照 `PitchPin.describe/1`、`DurationPin.describe/1`）。 -/
def describePayload (channel : PinChannel) (payload : PinPayload) :
    Except LifecycleError Descriptor :=
  match channel, payload with
  | .pitch, .scorePitchV2 _ => .ok (describe .scorePitchV2)
  | .pitchOffset, .pitchOffsetV2 _ => .ok (describe .pitchOffsetV2)
  | .pitch, .pitchCurveV2 _ => .ok (describe .pitchCurveV2)
  | .pitch, .modelOutputV1 .pitch (.pitch _) _ => .ok (describe .modelOutputV1)
  | .duration, .phonemeDurationV2 _ => .ok (describe .phonemeDurationV2)
  | .duration, .modelOutputV1 .duration (.duration _) none => .ok (describe .modelOutputV1)
  | _, _ => .error (.channelPayloadMismatch channel payload.schema)

def pinNoteLe (a b : PinNote) : Bool :=
  a.startTick < b.startTick || (a.startTick == b.startTick && a.id ≤ b.id)

def insertPinNote (x : PinNote) : List PinNote → List PinNote
  | [] => [x]
  | y :: rest => if pinNoteLe x y then x :: y :: rest else y :: insertPinNote x rest

/-- 按 `(startTick, id)` 升序排序（镜像 `Neume.Pin.Lower.memberships/1`）。 -/
def sortPinNotes : List PinNote → List PinNote
  | [] => []
  | x :: rest => insertPinNote x (sortPinNotes rest)

def toSyllableItem (note : PinNote) : SyllableItem :=
  { id := note.id
    startTick := note.startTick
    endTick := note.endTick
    flagged := note.melismaFlag }

def membershipsOf (notes : List PinNote) : List Membership :=
  deriveGroups ((sortPinNotes notes).map toSyllableItem)

def findNote (notes : List PinNote) (noteId : ElemId) : Option PinNote :=
  notes.find? (fun n => n.id == noteId)

def findMembership (memberships : List Membership) (noteId : ElemId) : Option Membership :=
  memberships.find? (fun m => m.id == noteId)

-- ============================================================
-- 3. `ensurePhonologyDigest`、`deriveBase` 与 `mountBase`
-- ============================================================

/-- 声库摘要在场但 runtime 未提供 `phonology_digest` 时拒绝签名 `phoneme_correspondence_v1`。 -/
def ensurePhonologyDigest (trackId : TrackId)
    (voicebankDigest phonologyDigest : Option String) : Except LifecycleError Unit :=
  if voicebankDigest.isSome && phonologyDigest.isNone then
    .error (.missingPhonologyDigest trackId)
  else
    .ok ()

/-- 按 `Descriptor.baseSchema` 现场推导底料（`modelOutputBaseV1` 始终要求模型提取）。 -/
def deriveBase (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (noteId : ElemId)
    (desc : Descriptor) : Except LifecycleError PinBase :=
  match desc.baseSchema with
  | .modelOutputBaseV1 => .error .outputExtractionRequired
  | .scoreRegionV1 =>
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note => .ok (.scoreRegionV1 (deriveScoreRegionV1 trackId note))
  | .phonemeCorrespondenceV1 =>
      match ensurePhonologyDigest trackId voicebankDigest phonologyDigest with
      | .error err => .error err
      | .ok () =>
          let memberships := membershipsOf notes
          match findNote notes noteId, findMembership memberships noteId with
          | some note, some membership =>
              let memberIds := (membersOfUnit membership.headId memberships).map Membership.id
              let unitMembers := memberIds.filterMap (findNote notes)
              .ok (.phonemeCorrespondenceV1
                (derivePhonemeCorrespondenceV1 trackId note membership unitMembers phonologyDigest))
          | _, _ => .error (.unknownNote noteId)

theorem deriveBase_congr (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (noteId : ElemId)
    {desc other : Descriptor} (same : desc.baseSchema = other.baseSchema) :
    deriveBase trackId notes voicebankDigest phonologyDigest noteId desc =
      deriveBase trackId notes voicebankDigest phonologyDigest noteId other := by
  cases desc
  cases other
  dsimp only at same
  rw [same]
  simp [deriveBase]

/-- 挂载期底料入口：传入显式 `:base` 时校验 schema 必须与 `desc.baseSchema` 一致。 -/
def mountBase (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (noteId : ElemId)
    (desc : Descriptor) (explicitBase : Option PinBase) : Except LifecycleError PinBase :=
  match explicitBase with
  | some base =>
      if base.schema == desc.baseSchema then
        .ok base
      else
        .error (.pinBaseSchemaMismatch desc.baseSchema base.schema)
  | none => deriveBase trackId notes voicebankDigest phonologyDigest noteId desc

-- ============================================================
-- 3b. 版本化锚：普通 Pin 的底料求值器
-- ============================================================

/-- 普通 Pin 求值时显式传入的上下文；不含活动会话或“当前工程”全局变量。 -/
structure SupportContext where
  trackId : TrackId
  notes : List PinNote
  voicebankDigest : Option String
  phonologyDigest : Option String
  deriving Repr, DecidableEq

/-- 保存的捕获：稳定的音符引用与写入时记录的底料摘要。 -/
structure SupportCapture where
  noteId : ElemId
  expected : String
  deriving Repr, DecidableEq

abbrev SupportEvidence := Generic.PinBinding.Evidence ElemId String LifecycleError
abbrev SupportOutcome := Except LifecycleError SupportEvidence

def scoreRegionAnchorKey : String := "svs.scoreRegionV1"
def phonemeCorrespondenceAnchorKey : String := "svs.phonemeCorrespondenceV1"

def scoreRegionInterpreter (digest : PinBase → String) :
    Generic.Anchor.Interpreter SupportCapture SupportContext SupportOutcome where
  key := scoreRegionAnchorKey
  version := supportAnchorVersion
  validate := fun _ => .ok ()
  evaluate := fun capture context =>
    match deriveBase context.trackId context.notes context.voicebankDigest
        context.phonologyDigest capture.noteId (describe .scorePitchV2) with
    | .error reason => .error reason
    | .ok base =>
        .ok (Generic.PinBinding.inspectAligned capture.noteId capture.noteId
          capture.expected (digest base)
          (fun expected observed => Generic.PinBinding.exactSupport observed expected)
          (fun _ => .ok ()))

def phonemeCorrespondenceInterpreter (digest : PinBase → String) :
    Generic.Anchor.Interpreter SupportCapture SupportContext SupportOutcome where
  key := phonemeCorrespondenceAnchorKey
  version := supportAnchorVersion
  validate := fun _ => .ok ()
  evaluate := fun capture context =>
    match deriveBase context.trackId context.notes context.voicebankDigest
        context.phonologyDigest capture.noteId (describe .phonemeDurationV2) with
    | .error reason => .error reason
    | .ok base =>
        .ok (Generic.PinBinding.inspectAligned capture.noteId capture.noteId
          capture.expected (digest base)
          (fun expected observed => Generic.PinBinding.exactSupport observed expected)
          (fun _ => .ok ()))

def supportRegistry (digest : PinBase → String) :
    List (Generic.Anchor.Interpreter SupportCapture SupportContext SupportOutcome) :=
  [scoreRegionInterpreter digest, phonemeCorrespondenceInterpreter digest]

-- ============================================================
-- 4. `expressible?`、`redirect/4` 与 `expressible_or_redirect`
-- ============================================================

def checkPitchOffsets (noteId : ElemId) (span : Int) : List Int → Except LifecycleError Unit
  | [] => .ok ()
  | offset :: rest =>
      if 0 ≤ offset ∧ offset < span then
        checkPitchOffsets noteId span rest
      else
        .error (.pitchOffsetOutOfRange noteId offset span)

def checkDurationV2Values {Ph : Type} (noteId : ElemId) (membership : Membership)
    (seq : List Ph) : List SegmentDuration → Except LifecycleError Unit
  | [] => .ok ()
  | v :: rest =>
      if v.durationTick ≤ 0 then
        .error (.invalidDurationValue v.durationTick)
      else if v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex then
        .error (.segmentRefMismatch noteId v.segment)
      else if v.segment.index < seq.length then
        checkDurationV2Values noteId membership seq rest
      else
        .error (.phonemeIndexOutOfRange v.segment.index seq.length)

/-- 全 schema 可表达性判定（严格对照 `PitchPin.expressible?/4` 与 `DurationPin.expressible?/4`）。 -/
def expressible {Ph : Type} (notes : List PinNote) (notePhonemes : NotePhonemes Ph)
    (noteId : ElemId) (payload : PinPayload) : Except LifecycleError Unit :=
  match payload with
  | .scorePitchV2 values =>
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note =>
          let span := (note.endTick : Int) - (note.startTick : Int)
          checkPitchOffsets noteId span (values.map Prod.fst)
  | .pitchOffsetV2 values =>
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note =>
          let span := (note.endTick : Int) - (note.startTick : Int)
          checkPitchOffsets noteId span (values.map Prod.fst)
  | .pitchCurveV2 points =>
      -- 批次 E：Bezier 只判 anchor `offsetTick` 界内，不判 handle 偏移。
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note =>
          let span := (note.endTick : Int) - (note.startTick : Int)
          checkPitchOffsets noteId span (points.map CurvePointV2.offsetTick)
  | .phonemeDurationV2 values =>
      match findMembership (membershipsOf notes) noteId with
      | none => .error (.unknownNote noteId)
      | some membership =>
          match notePhonemes noteId with
          | none => .error (.unknownNote noteId)
          | some seq => checkDurationV2Values noteId membership seq values
  | .modelOutputV1 .. => .error .outputExtractionRequired

/-- 组归属漂移后的机械重写（仅 `phoneme_duration_v2` 支持，对照 `DurationPin.redirect/4`）。 -/
def redirectPayload (notes : List PinNote) (noteId : ElemId) (payload : PinPayload) :
    Option PinPayload :=
  match payload with
  | .phonemeDurationV2 values =>
      match findMembership (membershipsOf notes) noteId with
      | none => none
      | some membership =>
          if values.all (fun v => decide (0 < v.durationTick)) then
            some (.phonemeDurationV2
              (values.map fun v => { v with segment := segmentOf membership v.segment.index }))
          else
            none
  | _ => none

/-- 可表达性优先；失败且可 `redirect` 时机械重定后复核，复核仍失败则返回原始错误。 -/
def expressibleOrRedirect {Ph : Type} (notes : List PinNote) (notePhonemes : NotePhonemes Ph)
    (noteId : ElemId) (payload : PinPayload) : Except LifecycleError (PinPayload × Bool) :=
  Generic.PinBinding.checkOrRedirect (expressible notes notePhonemes noteId)
    (redirectPayload notes noteId) payload

-- ============================================================
-- 5. Lowering（`Neume.Pin.Lower`）
-- ============================================================

/-- 音高 pin 的标量域：绝对音高保持抽象 `Pitch`，相对修正保持精确 `Coord`。 -/
inductive PitchValue where
  | absolute (value : Pitch)
  | offset (value : Coord)
  deriving Repr, DecidableEq

inductive FrameIntent where
  | point (channel : PinChannel) (frame : Coord) (value : PitchValue)
  | duration (segment : SegmentRef) (start length : Coord)
  deriving Repr, DecidableEq

inductive ProjectionFailure where
  | invalid (reason : LifecycleError)
  | unsupported (schema : PayloadSchema)
  | missingStart (segment : SegmentRef)
  | uncovered (tick : Coord)
  | collapsed (segment : SegmentRef)
  deriving Repr, DecidableEq

def projectIntent {Ph : Type} (warp : Warp) (notes : List PinNote) (probe : NotePhonemes Ph)
    (startOf : SegmentRef → Option Coord) (noteId : ElemId) (payload : PinPayload) :
    Except ProjectionFailure (List FrameIntent) := do
  let (effective, _) ← (expressibleOrRedirect notes probe noteId payload).mapError ProjectionFailure.invalid
  let frameAt := fun tick => match Warp.evalAt warp tick with
    | some frame => Except.ok frame
    | none => Except.error (ProjectionFailure.uncovered tick)
  match effective with
  | .scorePitchV2 points =>
    let some note := findNote notes noteId | throw (.invalid (.unknownNote noteId))
    points.mapM fun (offset, value) => do
      let frame ← frameAt ((note.startTick : Coord) + offset)
      return .point .pitch frame (.absolute value)
  | .pitchOffsetV2 points =>
    let some note := findNote notes noteId | throw (.invalid (.unknownNote noteId))
    points.mapM fun (offset, value) => do
      let frame ← frameAt ((note.startTick : Coord) + offset)
      return .point .pitchOffset frame (.offset value)
  | .phonemeDurationV2 values =>
    values.mapM fun value => do
      let some start := startOf value.segment | throw (.missingStart value.segment)
      let first ← frameAt start
      let last ← frameAt (start + value.durationTick)
      if last ≤ first then throw (.collapsed value.segment)
      return .duration value.segment first (last - first)
  | _ => throw (.unsupported effective.schema)

structure ResolvedPin where
  patchId : String
  channel : PinChannel
  noteId : ElemId
  descriptor : Descriptor
  baseDigest : String
  anchorVersion : Nat := 1
  payload : PinPayload
  deriving Repr, DecidableEq

structure LoweredCurvePoint where
  tick : Int
  value : Pitch
  handleLeft : Option (Int × Coord) := none
  handleRight : Option (Int × Coord) := none
  deriving Repr, DecidableEq

inductive LoweredPayload where
  | pitchPoints (points : List (Int × Pitch))
  | pitchOffsets (points : List (Int × Coord))
  | pitchCurve (points : List LoweredCurvePoint)
  | phonemeDuration (durations : List (Int × Int))
  | modelOutput (pin : Output.OutputPin)
  deriving Repr, DecidableEq

namespace LoweredPayload

def isModelOutput : LoweredPayload → Bool
  | .modelOutput _ => true
  | _ => false

end LoweredPayload

def outputPatch (track : SvsTrack) (slot : Output.SlotPatch) : Except Output.OutputEditorError SvsPatch := do
  let (noteId, pin) ← slot.toOutputPin
  let channel : PinChannel := match pin.channel with
    | .pitch => .pitch
    | .duration => .duration
  let mounted := EditPatch.mkSvs slot.id track.id noteId channel pin.baseDigest
    (.modelOutputV1 pin.channel pin.payload pin.feature) track.space.version
  return { mounted with anchorVersion := pin.anchorVersion }

structure LoweredPins where
  pitch : List (ElemId × LoweredPayload) := []
  pitchOffset : List (ElemId × LoweredPayload) := []
  duration : List (ElemId × LoweredPayload) := []
  deriving Repr, DecidableEq

def lowerDurationV2Values (noteId : ElemId) (membership : Membership) :
    List SegmentDuration → Except LifecycleError (List (Int × Int))
  | [] => .ok []
  | v :: rest =>
      if v.durationTick ≤ 0 then
        .error (.invalidDurationValue v.durationTick)
      else if v.segment.unit == membership.headId && v.segment.member == membership.memberIndex then
        match lowerDurationV2Values noteId membership rest with
        | .ok tail => .ok (((v.segment.index : Int), v.durationTick) :: tail)
        | .error err => .error err
      else
        .error (.segmentRefMismatch noteId v.segment)

def lowerIntent (notes : List PinNote) (memberships : List Membership) (noteId : ElemId)
    (intent : PinPayload) : Except LifecycleError LoweredPayload :=
  match intent with
  | .modelOutputV1 .. => .error .outputExtractionRequired
  | .scorePitchV2 values =>
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note => .ok (.pitchPoints (lowerPitchV2 note.startTick values))
  | .pitchOffsetV2 values =>
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note => .ok (.pitchOffsets (lowerPitchV2 note.startTick values))
  | .pitchCurveV2 points =>
      match findNote notes noteId with
      | none => .error (.unknownNote noteId)
      | some note =>
          .ok (.pitchCurve (points.map fun pt =>
            { tick := (note.startTick : Int) + pt.offsetTick
              value := pt.value
              handleLeft := pt.handleLeft
              handleRight := pt.handleRight }))
  | .phonemeDurationV2 values =>
      match findMembership memberships noteId with
      | none => .error (.unknownNote noteId)
      | some membership =>
          match lowerDurationV2Values noteId membership values with
          | .ok entries => .ok (.phonemeDuration entries)
          | .error err => .error err

/-- 单个 `ResolvedPin` 的纯 lowering（不裁剪越界 offset，也不做 probe 序列长度校验）。 -/
def lowerOne (notes : List PinNote) (memberships : List Membership) (pin : ResolvedPin) :
    Except LifecycleError LoweredPayload :=
  if pin.descriptor.payloadSchema ≠ pin.payload.schema then
    .error (.descriptorMismatch pin.descriptor.payloadSchema)
  else
    match pin.payload with
    | .modelOutputV1 channel payload feature =>
        .ok (.modelOutput ⟨some pin.patchId, channel, pin.baseDigest, payload, feature, pin.anchorVersion⟩)
    | intent => lowerIntent notes memberships pin.noteId intent

def putChannelPin (acc : LoweredPins) (channel : PinChannel) (noteId : ElemId)
    (payload : LoweredPayload) : Except LifecycleError LoweredPins :=
  let bucket := match channel with
    | .pitch => acc.pitch
    | .pitchOffset => acc.pitchOffset
    | .duration => acc.duration
  let updated := putAssoc bucket noteId payload
  let result := match channel with
    | .pitch => { acc with pitch := updated }
    | .pitchOffset => { acc with pitchOffset := updated }
    | .duration => { acc with duration := updated }
  match lookupAssoc bucket noteId with
  | some prev =>
      if prev.isModelOutput || payload.isModelOutput then
        .error (.ambiguousOutputPins channel noteId)
      else .ok result
  | none => .ok result

def lowerAux (notes : List PinNote) (memberships : List Membership)
    (acc : LoweredPins) : List ResolvedPin → Except LifecycleError LoweredPins
  | [] => .ok acc
  | pin :: rest =>
      match lowerOne notes memberships pin with
      | .error err => .error err
      | .ok lowered =>
          match putChannelPin acc pin.channel pin.noteId lowered with
          | .error err => .error err
          | .ok nextAcc => lowerAux notes memberships nextAcc rest

/-- 严格对照 `Neume.Pin.Lower.lower/3`：保持原序、输出 pin 冲突拒绝、非输出 pin later-write-wins。 -/
def lower (resolved : List ResolvedPin) (notes : List PinNote) :
    Except LifecycleError LoweredPins :=
  lowerAux notes (membershipsOf notes) {} resolved

-- ============================================================
-- 6. `Identity.adjudicate` 与三阶段 `Editor.check`
-- ============================================================

inductive CheckStage where
  | static
  | pin
  | model
  | probe
  deriving Repr, DecidableEq

structure CheckIssue where
  stage : CheckStage
  trackId : TrackId
  patchId : Option String := none
  noteId : Option ElemId := none
  channel : Option PinChannel := none
  reason : LifecycleError
  deriving Repr, DecidableEq

/-- 单个 patch 身份裁决：跳过 `modelOutputV1`，按 `channel` 语义推导底料并零容忍比对摘要。 -/
def inspectSupport (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patch : SvsPatch) :
    Except LifecycleError (Generic.PinBinding.Evidence ElemId String LifecycleError) := do
  let some channel := patch.pinChannel?
    | throw (.channelPayloadMismatch .pitch patch.payload.schema)
  let descriptor ← describePayload channel patch.payload
  let key ← match descriptor.baseSchema with
    | .scoreRegionV1 => pure scoreRegionAnchorKey
    | .phonemeCorrespondenceV1 => pure phonemeCorrespondenceAnchorKey
    | .modelOutputBaseV1 => throw .outputExtractionRequired
  let saved : Generic.Anchor.Description SupportCapture :=
    { interpreter := key
      version := patch.anchorVersion
      capture := { noteId := patch.noteId, expected := patch.baseDigest } }
  let closure ← (Generic.Anchor.bind (supportRegistry digest) saved).mapError
    LifecycleError.anchorFailed
  closure.run { trackId := trackId, notes := notes
                voicebankDigest := voicebankDigest, phonologyDigest := phonologyDigest }

/-- 接入 Anchor 后，普通底料的求值结果与原有纯裁决表达式一致。 -/
theorem inspectSupport_eq_structural (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patch : SvsPatch)
    (channel : PinChannel) (desc : Descriptor) (base : PinBase)
    (hver : patch.anchorVersion = supportAnchorVersion)
    (hch : patch.pinChannel? = some channel)
    (hdesc : describePayload channel patch.payload = .ok desc)
    (hordinary : desc.baseSchema = .scoreRegionV1 ∨ desc.baseSchema = .phonemeCorrespondenceV1)
    (hbase : deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId desc = .ok base) :
    inspectSupport digest trackId notes voicebankDigest phonologyDigest patch =
      .ok (Generic.PinBinding.inspectAligned patch.noteId patch.noteId patch.baseDigest
        (digest base)
        (fun expected observed => Generic.PinBinding.exactSupport observed expected)
        (fun _ => .ok ())) := by
  rcases hordinary with hs | hp
  · have hsame : desc.baseSchema = (describe .scorePitchV2).baseSchema := by
      simp [hs, describe]
    have hdb : deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId
        (describe .scorePitchV2) = .ok base := by
      rw [← deriveBase_congr trackId notes voicebankDigest phonologyDigest patch.noteId hsame]
      exact hbase
    simp [inspectSupport, hver, hch, hdesc, hs, bind, Except.bind, pure, Except.pure, Except.mapError,
      Generic.Anchor.bind, Generic.Anchor.resolve,
      supportRegistry, scoreRegionInterpreter, phonemeCorrespondenceInterpreter,
      supportAnchorVersion, scoreRegionAnchorKey, phonemeCorrespondenceAnchorKey, hdb]
  · have hsame : desc.baseSchema = (describe .phonemeDurationV2).baseSchema := by
      simp [hp, describe]
    have hdb : deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId
        (describe .phonemeDurationV2) = .ok base := by
      rw [← deriveBase_congr trackId notes voicebankDigest phonologyDigest patch.noteId hsame]
      exact hbase
    simp [inspectSupport, hver, hch, hdesc, hp, bind, Except.bind, pure, Except.pure, Except.mapError,
      Generic.Anchor.bind, Generic.Anchor.resolve,
      supportRegistry, scoreRegionInterpreter, phonemeCorrespondenceInterpreter,
      supportAnchorVersion, scoreRegionAnchorKey, phonemeCorrespondenceAnchorKey, hdb]

def adjudicateOne (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patch : SvsPatch)
    (extras : SvsExtras := {}) : Option CheckIssue :=
  let issue := fun (reason : LifecycleError) => some ({
    stage := .probe
    trackId := trackId
    patchId := some patch.pid
    noteId := some patch.noteId
    channel := patch.pinChannel?
    reason := reason } : CheckIssue)
  if patch.payload.isModelOutput then none
  else if !patch.semanticsImplemented extras then issue .missingPinSemantics
  else match inspectSupport digest trackId notes voicebankDigest phonologyDigest patch with
    | .error (.unknownNote _) => issue .identityUnavailable
    | .error reason => issue reason
    | .ok evidence =>
      match Generic.Intervention.onMatch evidence (fun original current => decide (current = original)) with
      | .ok true => none
      | _ => issue .baseChanged

def projectPatch {Ph : Type} (digest : PinBase → String) (track : SvsTrack)
    (voicebank phonology : Option String) (probe : NotePhonemes Ph) (warp : Warp)
    (startOf : SegmentRef → Option Coord) (patchId : PatchId) :
    Except ProjectionFailure (List FrameIntent) := do
  let some patch := track.patches.find? (fun item => item.pid == patchId)
    | throw (.invalid (.patchNotAlive patchId))
  if !patch.alignedIn track.space then throw (.invalid .identityUnavailable)
  let notes := SvsTrack.notes track
  if let some issue := adjudicateOne digest track.id notes voicebank phonology patch track.extras then
    throw (.invalid issue.reason)
  projectIntent warp notes probe startOf patch.noteId patch.payload

/-- 严格对照 `Neume.Identity.adjudicate/4`：过滤掉 `model_output_v1` 并聚合全部冲突条目。 -/
def adjudicate (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patches : List SvsPatch)
    (extras : SvsExtras := {}) :
    List CheckIssue :=
  patches.filterMap (adjudicateOne digest trackId notes voicebankDigest phonologyDigest · extras)

def resolvePinsAux (trackId : TrackId) (extras : SvsExtras) (acc : List ResolvedPin) :
    List SvsPatch → Except CheckIssue (List ResolvedPin)
  | [] => .ok acc.reverse
  | patch :: rest =>
      if !patch.semanticsImplemented extras then
        .error
          { stage := .probe
            trackId := trackId
            patchId := some patch.pid
            noteId := some patch.noteId
            channel := patch.pinChannel?
            reason := .missingPinSemantics }
      else
        match patch.pinChannel? with
        | none =>
            .error
              { stage := .probe
                trackId := trackId
                patchId := some patch.pid
                noteId := some patch.noteId
                channel := none
                reason := .channelPayloadMismatch .pitch patch.payload.schema }
        | some ch =>
            match describePayload ch patch.payload with
            | .error err =>
                .error
                  { stage := .probe
                    trackId := trackId
                    patchId := some patch.pid
                    noteId := some patch.noteId
                    channel := some ch
                    reason := err }
            | .ok desc =>
                let resolved : ResolvedPin :=
                  { patchId := patch.pid
                    channel := ch
                    noteId := patch.noteId
                    descriptor := desc
                    baseDigest := patch.baseDigest
                    anchorVersion := patch.anchorVersion
                    payload := patch.payload }
                resolvePinsAux trackId extras (resolved :: acc) rest

def resolvePins (trackId : TrackId) (patches : List SvsPatch) (extras : SvsExtras := {}) :
    Except CheckIssue (List ResolvedPin) :=
  resolvePinsAux trackId extras [] patches

structure ProbeInput where
  modelErrors : List String := []
  deriving Repr, DecidableEq

inductive CheckOutcome where
  | passed (pins : LoweredPins)
  | failed (issues : List CheckIssue)
  deriving Repr, DecidableEq

/--
严格对照 `Editor.checked_probe/1`：
1. Stage 1（静态 check）：未对齐锚点（transport 失败）立即短路否决；
2. Stage 2（`resolved_pins` + `lowered_pins`）：若 lowering 失败，仍补跑 `adjudicate`
   并将 `.pin` 与 `.probe` 冲突在同一界面聚合；
3. Stage 3（模型 probe + `Identity.adjudicate`）：两者全空方可通过。
-/
def checkedProbeStages (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {}) :
    Generic.CheckPipeline (List ResolvedPin) LoweredPins CheckIssue LifecycleError where
  staticIssues _ :=
    patches.filterMap fun p =>
      if p.alignedIn space then none
      else some
        { stage := .static
          trackId := trackId
          patchId := some p.pid
          noteId := some p.noteId
          channel := p.pinChannel?
          reason := .staticTransportFailed (.discarded "unaligned") }
  resolve _ := resolvePins trackId patches extras
  lower resolved := lower resolved notes
  lowerIssue err := { stage := .pin, trackId := trackId, reason := err }
  identityIssues _ := adjudicate digest trackId notes voicebankDigest phonologyDigest patches extras
  modelIssues _ := probe.modelErrors.map fun msg =>
    { stage := .model, trackId := trackId, reason := .modelProbeFailed msg }

/-- 公共编排的 SVS 实例；外部返回类型与原入口保持不变。 -/
def checkedProbe (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {}) :
    CheckOutcome :=
  (Generic.runCheckPipeline
    (checkedProbeStages digest trackId notes voicebankDigest phonologyDigest
      patches probe space extras)).fold CheckOutcome.passed CheckOutcome.failed

/-- 直接读取统一 `SvsTrack` 的三阶段检查入口。 -/
def checkedProbeTrack (digest : PinBase → String)
    (track : SvsTrack) (voicebankDigest phonologyDigest : Option String)
    (probe : ProbeInput) : CheckOutcome :=
  checkedProbe digest track.id track.notes voicebankDigest phonologyDigest
    track.patches probe track.space track.extras

-- ============================================================
-- 7. `planRepatch` / `runRepatch`、`replacePin` 与 History 衔接
-- ============================================================

inductive RepatchItemStatus where
  | repatched (redirected : Bool)
  | degraded (reason : LifecycleError)
  deriving Repr, DecidableEq

structure RepatchItemResult where
  patchId : String
  status : RepatchItemStatus
  deriving Repr, DecidableEq

structure RepatchPlan where
  discards : List String
  attaches : List SvsPatch
  results : List RepatchItemResult
  deriving Repr, DecidableEq

def findAlivePatch (patches : List SvsPatch) (patchId : String) : Option SvsPatch :=
  patches.find? (fun p => p.id == some patchId)

def fetchAlivePatches (patches : List SvsPatch) :
    List String → Except LifecycleError (List SvsPatch)
  | [] => .ok []
  | pid :: rest =>
      match findAlivePatch patches pid with
      | none => .error (.patchNotAlive pid)
      | some patch =>
          match fetchAlivePatches patches rest with
          | .ok tail => .ok (patch :: tail)
          | .error err => .error err

def signReplacement (digest : PinBase → String) (freshBase : PinBase) (patch : SvsPatch)
    (fresh : PatchId) (intent : PinPayload) : SvsPatch :=
  { patch with
    id := some fresh
    baseDigest := digest freshBase
    anchorVersion := supportAnchorVersion
    payload := intent }

def planRepatchOne {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (patch : SvsPatch) (newPatchId : String)
    (extras : SvsExtras := {}) :
    Except LifecycleError (SvsPatch × Bool) :=
  if patch.trackId != trackId then
    .error (.wrongTrack trackId patch.trackId)
  else if !patch.semanticsImplemented extras then
    .error .missingPinSemantics
  else
    match patch.pinChannel? with
    | none => .error (.channelPayloadMismatch .pitch patch.payload.schema)
    | some ch =>
        match describePayload ch patch.payload with
        | .error err => .error err
        | .ok desc =>
            match expressibleOrRedirect notes notePhonemes patch.noteId patch.payload with
            | .error err => .error err
            | .ok (effectivePayload, redirected) =>
                match deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId desc with
                | .error err => .error err
                | .ok freshBase =>
                    .ok (signReplacement digest freshBase patch newPatchId effectivePayload, redirected)

/-- 批量重挂计划（对照 `Editor.plan_repatch/6`）。 -/
def repatchPolicy {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (extras : SvsExtras := {}) :
    Generic.RepatchPolicy (SvsPatch × String) (SvsPatch × Bool)
      String SvsPatch RepatchItemResult LifecycleError where
  attempt target := planRepatchOne digest trackId notes voicebankDigest phonologyDigest
    notePhonemes target.1 target.2 extras
  discard target := target.1.pid
  attachment candidate := candidate.1
  succeeded target candidate := ⟨target.1.pid, .repatched candidate.2⟩
  degraded target err := ⟨target.1.pid, .degraded err⟩

def planRepatch {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (targets : List (SvsPatch × String))
    (extras : SvsExtras := {}) : RepatchPlan :=
  let batch := Generic.planReplacements
    (repatchPolicy digest trackId notes voicebankDigest phonologyDigest notePhonemes extras) targets
  ⟨batch.discards, batch.attaches, batch.reports⟩

def prepareRepatch {Ph : Type} (digest : PinBase → String) (h : SvsHistory)
    (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (targets : List (PatchId × PatchId)) (pin : NodeId) : Except LifecycleError RepatchPlan := do
  if pin != h.cursor then throw (.stalePin pin h.cursor)
  let track ← (Workspace.fetchTrack h.present trackId).mapError fun _ => .unknownTrack trackId
  let patches ← fetchAlivePatches track.patches (targets.map Prod.fst)
  return planRepatch digest trackId (SvsTrack.notes track) vb ph np (patches.zip (targets.map Prod.snd)) track.extras

def runRepatch {Ph : Type} (digest : PinBase → String) (h : SvsHistory)
    (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (targets : List (PatchId × PatchId)) (pin : NodeId) :
    Except LifecycleError (SvsHistory × RepatchPlan) :=
  match prepareRepatch digest h trackId vb ph np targets pin with
  | .error err => .error err
  | .ok plan =>
    if plan.discards.isEmpty && plan.attaches.isEmpty then .ok (h, plan)
    else
      match History.run (Command.executeReplay defaultPatchIdMinter) h
          (.repatchPatches (plan.discards.map fun pid => (trackId, pid, "repatch")) plan.attaches "Repatch")
          (some pin) (some "repatch") with
      | .error err => .error (.commitFailed err)
      | .ok next => .ok (next, plan)

/--
显式替换/升级 pin（对照 `Editor.replace_pin/4`）：
- 拒绝以 `modelOutputV1` 为源或目标；
- 普通替换不跨越模型输出边界；
- 校验 `expressible` 并现场重签底料；
- 通过 `Command.repatchPatches` 落一条历史边（undo 一步还原）。
-/
def replacePin {Ph : Type} (digest : PinBase → String) (h : SvsHistory)
    (trackId : TrackId)
    (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (patchId newPatchId : String)
    (newPayload : PinPayload) (pin : Option NodeId := none) :
    Except LifecycleError (SvsHistory × String × PayloadSchema) :=
  match Workspace.fetchTrack h.present trackId with
  | .error _ => .error (.unknownTrack trackId)
  | .ok track =>
      match findAlivePatch track.patches patchId with
      | none => .error (.patchNotAlive patchId)
      | some oldPatch =>
          if !oldPatch.semanticsImplemented track.extras then
            .error .missingPinSemantics
          else
            match oldPatch.pinChannel? with
            | none => .error (.channelPayloadMismatch .pitch oldPatch.payload.schema)
            | some ch =>
                match describePayload ch oldPatch.payload, describePayload ch newPayload with
                | .error err, _ => .error err
                | _, .error err => .error err
                | .ok oldDesc, .ok newDesc =>
                    if !canReplace oldDesc.payloadSchema newDesc.payloadSchema then
                      if newDesc.payloadSchema == .modelOutputV1 then
                        .error .outputExtractionRequired
                      else
                        .error (.outputBoundaryViolation oldDesc.payloadSchema newDesc.payloadSchema)
                    else
                      match expressible (SvsTrack.notes track) notePhonemes oldPatch.noteId newPayload with
                      | .error err => .error err
                      | .ok () =>
                          match deriveBase trackId (SvsTrack.notes track) voicebankDigest phonologyDigest
                              oldPatch.noteId newDesc with
                          | .error err => .error err
                          | .ok freshBase =>
                              let replacement := signReplacement digest freshBase oldPatch newPatchId newPayload
                              let cmd : SvsCommand :=
                                .repatchPatches [(trackId, patchId, "replace_pin")] [replacement] "ReplacePin"
                              match History.run (Command.executeReplay defaultPatchIdMinter) h cmd pin
                                  (some "replace_pin") with
                              | .error (.stalePin expected current) => .error (.stalePin expected current)
                              | .error err => .error (.commitFailed err)
                              | .ok nextH => .ok (nextH, newPatchId, newDesc.payloadSchema)

end PinLifecycle

end NeumeCore
