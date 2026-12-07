import NeumeCore.SVS.Pin
import NeumeCore.SVS.Output
import NeumeCore.Editing.History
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

/-- Neume 的两个 pin channel（对应 `:pitch` 与 `:duration`）。 -/
inductive PinChannel where
  | pitch
  | duration
  deriving Repr, DecidableEq

/-- legacy `pitch_curve_v1` 控制点（绝对 tick + 相对 anchor handle）。 -/
structure CurvePointV1 where
  tick : Int
  value : Coord
  handleLeft : Option (Int × Coord) := none
  handleRight : Option (Int × Coord) := none
  deriving Repr, DecidableEq

/-- v2 `pitch_curve_v2` 控制点（`note_tick` 相对偏移 + 相对 anchor handle）。 -/
structure CurvePointV2 where
  offsetTick : Int
  value : Coord
  handleLeft : Option (Int × Coord) := none
  handleRight : Option (Int × Coord) := none
  deriving Repr, DecidableEq

/-- v2 `phoneme_duration_v2` 单项：stable segment ref + tick 时长。 -/
structure SegmentDuration where
  segment : SegmentRef
  durationTick : Int
  deriving Repr, DecidableEq

/-- 七种 payload schema 对应的纯值负载。 -/
inductive PinPayload where
  | pitchPointsV1 (points : List (Int × Coord))
  | pitchCurveV1 (points : List CurvePointV1)
  | phonemeDurationV1 (durations : List (Int × Int))
  | scorePitchV2 (values : List (Int × Coord))
  | pitchCurveV2 (points : List CurvePointV2)
  | phonemeDurationV2 (values : List SegmentDuration)
  | modelOutputV1 (channel : Output.OutputChannel) (payload : Output.OutputPayload)
  deriving Repr, DecidableEq

namespace PinPayload

def schema : PinPayload → PayloadSchema
  | .pitchPointsV1 _ => .pitchPointsV1
  | .pitchCurveV1 _ => .pitchCurveV1
  | .phonemeDurationV1 _ => .phonemeDurationV1
  | .scorePitchV2 _ => .scorePitchV2
  | .pitchCurveV2 _ => .pitchCurveV2
  | .phonemeDurationV2 _ => .phonemeDurationV2
  | .modelOutputV1 _ _ => .modelOutputV1

def isModelOutput : PinPayload → Bool
  | .modelOutputV1 _ _ => true
  | _ => false

end PinPayload

/-- 持久化底料（除 `modelOutputV1` 外均可由输入事实纯推导）。 -/
inductive PinBase where
  | pinInputV1 (base : PinInputV1)
  | scoreRegionV1 (base : ScoreRegionV1)
  | phonemeCorrespondenceV1 (base : PhonemeCorrespondenceV1)
  deriving Repr, DecidableEq

namespace PinBase

def schema : PinBase → BaseSchema
  | .pinInputV1 _ => .pinInputV1
  | .scoreRegionV1 _ => .scoreRegionV1
  | .phonemeCorrespondenceV1 _ => .phonemeCorrespondenceV1

end PinBase

/-- D4 生命周期各阶段的 tagged error。 -/
inductive LifecycleError where
  | unknownNote (noteId : ElemId)
  | unknownTrack (trackId : TrackId)
  | channelPayloadMismatch (channel : PinChannel) (schema : PayloadSchema)
  | outputExtractionRequired
  | missingPhonologyDigest (trackId : TrackId)
  | pitchOffsetOutOfRange (noteId : ElemId) (offset span : Int)
  | segmentRefMismatch (noteId : ElemId) (ref : SegmentRef)
  | phonemeIndexOutOfRange (index len : Nat)
  | invalidDurationValue (durationTick : Int)
  | invalidDurationIndex (index : Int)
  | baseChanged
  | identityUnavailable
  | pinSchemaDowngrade (oldSchema newSchema : PayloadSchema)
  | patchNotAlive (patchId : String)
  | ambiguousOutputPins (channel : PinChannel) (noteId : ElemId)
  | unsupportedPinSchema (schema : PayloadSchema)
  | missingPinLowering
  | missingPinSemantics
  | pinBaseSchemaMismatch (expected actual : BaseSchema)
  | stalePin (expected current : NodeId)
  | staticTransportFailed (reason : DeadReason)
  | modelProbeFailed (reason : String)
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
  | .pitch, .pitchPointsV1 _ => .ok (describe .pitchPointsV1)
  | .pitch, .pitchCurveV1 _ => .ok (describe .pitchCurveV1)
  | .pitch, .scorePitchV2 _ => .ok (describe .scorePitchV2)
  | .pitch, .pitchCurveV2 _ => .ok (describe .pitchCurveV2)
  | .pitch, .modelOutputV1 .pitch (.pitch _) => .ok (describe .modelOutputV1)
  | .duration, .phonemeDurationV1 _ => .ok (describe .phonemeDurationV1)
  | .duration, .phonemeDurationV2 _ => .ok (describe .phonemeDurationV2)
  | .duration, .modelOutputV1 .duration (.duration _) => .ok (describe .modelOutputV1)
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
  | .pinInputV1 =>
      let memberships := membershipsOf notes
      match findNote notes noteId, findMembership memberships noteId with
      | some note, some membership =>
          let head := (findNote notes membership.headId).getD note
          .ok (.pinInputV1 (derivePinInputV1 voicebankDigest note membership head))
      | _, _ => .error (.unknownNote noteId)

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

def checkDurationV1Indices {Ph : Type} (seq : List Ph) :
    List (Int × Int) → Except LifecycleError Unit
  | [] => .ok ()
  | (idx, _) :: rest =>
      if idx < 0 then
        .error (.invalidDurationIndex idx)
      else if idx.toNat < seq.length then
        checkDurationV1Indices seq rest
      else
        .error (.phonemeIndexOutOfRange idx.toNat seq.length)

/-- 全 schema 可表达性判定（严格对照 `PitchPin.expressible?/4` 与 `DurationPin.expressible?/4`）。 -/
def expressible {Ph : Type} (notes : List PinNote) (notePhonemes : NotePhonemes Ph)
    (noteId : ElemId) (payload : PinPayload) : Except LifecycleError Unit :=
  match payload with
  | .pitchPointsV1 _ | .pitchCurveV1 _ => .ok ()
  | .scorePitchV2 values =>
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
  | .phonemeDurationV1 entries =>
      match notePhonemes noteId with
      | none => .error (.unknownNote noteId)
      | some seq => checkDurationV1Indices seq entries
  | .modelOutputV1 _ _ => .error .outputExtractionRequired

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
  match expressible notes notePhonemes noteId payload with
  | .ok () => .ok (payload, false)
  | .error reason =>
      match redirectPayload notes noteId payload with
      | none => .error reason
      | some rewritten =>
          match expressible notes notePhonemes noteId rewritten with
          | .ok () => .ok (rewritten, true)
          | .error _ => .error reason

-- ============================================================
-- 5. Lowering（`Neume.Pin.Lower`）与 `loweredPins` 回退规则
-- ============================================================

structure ResolvedPin where
  patchId : String
  channel : PinChannel
  noteId : ElemId
  descriptor : Descriptor
  baseDigest : String
  payload : PinPayload
  deriving Repr, DecidableEq

inductive LoweredPayload where
  | pitchPoints (points : List (Int × Coord))
  | pitchCurve (points : List CurvePointV1)
  | phonemeDuration (durations : List (Int × Int))
  | modelOutput
      (patchId baseDigest : String)
      (channel : Output.OutputChannel)
      (payload : Output.OutputPayload)
  deriving Repr, DecidableEq

namespace LoweredPayload

def isModelOutput : LoweredPayload → Bool
  | .modelOutput _ _ _ _ => true
  | _ => false

end LoweredPayload

structure LoweredPins where
  pitch : List (ElemId × LoweredPayload) := []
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

/-- 单个 `ResolvedPin` 的纯 lowering（不裁剪越界 offset，也不做 probe 序列长度校验）。 -/
def lowerOne (notes : List PinNote) (memberships : List Membership) (pin : ResolvedPin) :
    Except LifecycleError LoweredPayload :=
  if pin.descriptor.payloadSchema ≠ pin.payload.schema then
    .error (.unsupportedPinSchema pin.descriptor.payloadSchema)
  else
    match pin.payload with
    | .modelOutputV1 ch outPayload =>
        .ok (.modelOutput pin.patchId pin.baseDigest ch outPayload)
    | .pitchPointsV1 pts => .ok (.pitchPoints pts)
    | .pitchCurveV1 pts => .ok (.pitchCurve pts)
    | .phonemeDurationV1 durs => .ok (.phonemeDuration durs)
    | .scorePitchV2 values =>
        match findNote notes pin.noteId with
        | none => .error (.unknownNote pin.noteId)
        | some note => .ok (.pitchPoints (lowerPitchV2 note.startTick values))
    | .pitchCurveV2 points =>
        match findNote notes pin.noteId with
        | none => .error (.unknownNote pin.noteId)
        | some note =>
            .ok (.pitchCurve (points.map fun pt =>
              { tick := (note.startTick : Int) + pt.offsetTick
                value := pt.value
                handleLeft := pt.handleLeft
                handleRight := pt.handleRight }))
    | .phonemeDurationV2 values =>
        match findMembership memberships pin.noteId with
        | none => .error (.unknownNote pin.noteId)
        | some membership =>
            match lowerDurationV2Values pin.noteId membership values with
            | .ok entries => .ok (.phonemeDuration entries)
            | .error err => .error err

def putChannelPin (acc : LoweredPins) (channel : PinChannel) (noteId : ElemId)
    (payload : LoweredPayload) : Except LifecycleError LoweredPins :=
  let bucket := match channel with | .pitch => acc.pitch | .duration => acc.duration
  match lookupAssoc bucket noteId with
  | some prev =>
      if prev.isModelOutput || payload.isModelOutput then
        .error (.ambiguousOutputPins channel noteId)
      else
        let nextBucket := putAssoc bucket noteId payload
        .ok (match channel with
          | .pitch => { acc with pitch := nextBucket }
          | .duration => { acc with duration := nextBucket })
  | none =>
      let nextBucket := putAssoc bucket noteId payload
      .ok (match channel with
        | .pitch => { acc with pitch := nextBucket }
        | .duration => { acc with duration := nextBucket })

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

/-- runtime 能力标志（`lower_pins/4` 与兼容入口 `checked_pins/1`）。 -/
structure RuntimeCapabilities where
  hasLowerPins : Bool := true
  hasCheckedPins : Bool := true
  deriving Repr, DecidableEq

/-- 严格对照 `Editor.lowered_pins/2` 的回退决策矩阵。 -/
def loweredPins (caps : RuntimeCapabilities) (notes : List PinNote)
    (resolved : List ResolvedPin) (legacyChecked : LoweredPins) :
    Except LifecycleError LoweredPins :=
  if caps.hasLowerPins then
    lower resolved notes
  else
    let schemas := resolved.map (fun r => r.descriptor.payloadSchema)
    if fallbackAllowed schemas then
      if caps.hasCheckedPins then
        .ok legacyChecked
      else
        .error .missingPinLowering
    else
      match schemas.find? (fun s => decide (payloadGeneration s ≠ 1)) with
      | some bad => .error (.unsupportedPinSchema bad)
      | none => .error .missingPinLowering

-- ============================================================
-- 6. `Identity.adjudicate` 与三阶段 `Editor.check`
-- ============================================================

structure TrackPatch where
  id : String
  trackId : TrackId
  noteId : ElemId
  channel : PinChannel
  anchorAligned : Bool := true
  baseDigest : String
  payload : PinPayload
  semanticsImplemented : Bool := true
  deriving Repr, DecidableEq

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
def adjudicateOne (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patch : TrackPatch) : Option CheckIssue :=
  if patch.payload.isModelOutput then
    none
  else if !patch.semanticsImplemented then
    some
      { stage := .probe
        trackId := trackId
        patchId := some patch.id
        noteId := some patch.noteId
        channel := some patch.channel
        reason := .missingPinSemantics }
  else
    match describePayload patch.channel patch.payload with
    | .error err =>
        some
          { stage := .probe
            trackId := trackId
            patchId := some patch.id
            noteId := some patch.noteId
            channel := some patch.channel
            reason := err }
    | .ok desc =>
        match deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId desc with
        | .error (.unknownNote _) =>
            some
              { stage := .probe
                trackId := trackId
                patchId := some patch.id
                noteId := some patch.noteId
                channel := some patch.channel
                reason := .identityUnavailable }
        | .error err =>
            some
              { stage := .probe
                trackId := trackId
                patchId := some patch.id
                noteId := some patch.noteId
                channel := some patch.channel
                reason := err }
        | .ok fresh =>
            if digest fresh == patch.baseDigest then
              none
            else
              some
                { stage := .probe
                  trackId := trackId
                  patchId := some patch.id
                  noteId := some patch.noteId
                  channel := some patch.channel
                  reason := .baseChanged }

/-- 严格对照 `Neume.Identity.adjudicate/4`：过滤掉 `model_output_v1` 并聚合全部冲突条目。 -/
def adjudicate (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patches : List TrackPatch) :
    List CheckIssue :=
  patches.filterMap (adjudicateOne digest trackId notes voicebankDigest phonologyDigest)

def resolvePinsAux (trackId : TrackId) (acc : List ResolvedPin) :
    List TrackPatch → Except CheckIssue (List ResolvedPin)
  | [] => .ok acc.reverse
  | patch :: rest =>
      if !patch.semanticsImplemented then
        .error
          { stage := .probe
            trackId := trackId
            patchId := some patch.id
            noteId := some patch.noteId
            channel := some patch.channel
            reason := .missingPinSemantics }
      else
        match describePayload patch.channel patch.payload with
        | .error err =>
            .error
              { stage := .probe
                trackId := trackId
                patchId := some patch.id
                noteId := some patch.noteId
                channel := some patch.channel
                reason := err }
        | .ok desc =>
            let resolved : ResolvedPin :=
              { patchId := patch.id
                channel := patch.channel
                noteId := patch.noteId
                descriptor := desc
                baseDigest := patch.baseDigest
                payload := patch.payload }
            resolvePinsAux trackId (resolved :: acc) rest

def resolvePins (trackId : TrackId) (patches : List TrackPatch) :
    Except CheckIssue (List ResolvedPin) :=
  resolvePinsAux trackId [] patches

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
def checkedProbeStages (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List TrackPatch) (legacyChecked : LoweredPins) (probe : ProbeInput) :
    Generic.CheckPipeline (List ResolvedPin) LoweredPins CheckIssue LifecycleError where
  staticIssues _ :=
    patches.filterMap fun p =>
      if p.anchorAligned then none
      else some
        { stage := .static
          trackId := trackId
          patchId := some p.id
          noteId := some p.noteId
          channel := some p.channel
          reason := .staticTransportFailed (.discarded "unaligned") }
  resolve _ := resolvePins trackId patches
  lower resolved := loweredPins caps notes resolved legacyChecked
  lowerIssue err := { stage := .pin, trackId := trackId, reason := err }
  identityIssues _ := adjudicate digest trackId notes voicebankDigest phonologyDigest patches
  modelIssues _ := probe.modelErrors.map fun msg =>
    { stage := .model, trackId := trackId, reason := .modelProbeFailed msg }

/-- 公共编排的 SVS 实例；外部返回类型与原入口保持不变。 -/
def checkedProbe (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List TrackPatch) (legacyChecked : LoweredPins) (probe : ProbeInput) :
    CheckOutcome :=
  (Generic.runCheckPipeline
    (checkedProbeStages digest caps trackId notes voicebankDigest phonologyDigest
      patches legacyChecked probe)).fold CheckOutcome.passed CheckOutcome.failed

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
  attaches : List TrackPatch
  results : List RepatchItemResult
  deriving Repr, DecidableEq

/-- 重挂批次历史命令：移除 `discards` 中的旧 patch 并追加 `attaches`。 -/
structure PatchBatchCmd where
  discards : List String
  attaches : List TrackPatch
  deriving Repr, DecidableEq

def applyPatchBatch (patches : List TrackPatch) (cmd : PatchBatchCmd) :
    Except LifecycleError (List TrackPatch × PatchBatchCmd) :=
  .ok (Generic.replaceItems TrackPatch.id patches cmd.discards cmd.attaches, cmd)

abbrev PinHistory := History (List TrackPatch) PatchBatchCmd

def findAlivePatch (patches : List TrackPatch) (patchId : String) : Option TrackPatch :=
  patches.find? (fun p => p.id == patchId)

def fetchAlivePatches (patches : List TrackPatch) :
    List String → Except LifecycleError (List TrackPatch)
  | [] => .ok []
  | pid :: rest =>
      match findAlivePatch patches pid with
      | none => .error (.patchNotAlive pid)
      | some patch =>
          match fetchAlivePatches patches rest with
          | .ok tail => .ok (patch :: tail)
          | .error err => .error err

def planRepatchOne {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (patch : TrackPatch) (newPatchId : String) :
    Except LifecycleError (TrackPatch × Bool) :=
  if !patch.semanticsImplemented then
    .error .missingPinSemantics
  else
    match describePayload patch.channel patch.payload with
    | .error err => .error err
    | .ok desc =>
        match expressibleOrRedirect notes notePhonemes patch.noteId patch.payload with
        | .error err => .error err
        | .ok (effectivePayload, redirected) =>
            match deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId desc with
            | .error err => .error err
            | .ok freshBase =>
                let replacement : TrackPatch :=
                  { patch with
                    id := newPatchId
                    baseDigest := digest freshBase
                    payload := effectivePayload }
                .ok (replacement, redirected)

def planRepatchAux {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (discards : List String) (attaches : List TrackPatch)
    (results : List RepatchItemResult) :
    List (TrackPatch × String) → RepatchPlan
  | [] =>
      { discards := discards.reverse
        attaches := attaches.reverse
        results := results.reverse }
  | (patch, newId) :: rest =>
      match planRepatchOne digest trackId notes voicebankDigest phonologyDigest
          notePhonemes patch newId with
      | .ok (replacement, redirected) =>
          let res : RepatchItemResult :=
            { patchId := patch.id, status := .repatched redirected }
          planRepatchAux digest trackId notes voicebankDigest phonologyDigest notePhonemes
            (patch.id :: discards) (replacement :: attaches) (res :: results) rest
      | .error reason =>
          let res : RepatchItemResult :=
            { patchId := patch.id, status := .degraded reason }
          planRepatchAux digest trackId notes voicebankDigest phonologyDigest notePhonemes
            discards attaches (res :: results) rest

/-- 批量重挂计划（对照 `Editor.plan_repatch/6`）。 -/
def repatchPolicy {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) :
    Generic.RepatchPolicy (TrackPatch × String) (TrackPatch × Bool)
      String TrackPatch RepatchItemResult LifecycleError where
  attempt target := planRepatchOne digest trackId notes voicebankDigest phonologyDigest
    notePhonemes target.1 target.2
  discard target := target.1.id
  attachment candidate := candidate.1
  succeeded target candidate := ⟨target.1.id, .repatched candidate.2⟩
  degraded target err := ⟨target.1.id, .degraded err⟩

def planRepatch {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (targets : List (TrackPatch × String)) : RepatchPlan :=
  let batch := Generic.planReplacements
    (repatchPolicy digest trackId notes voicebankDigest phonologyDigest notePhonemes) targets
  ⟨batch.discards, batch.attaches, batch.reports⟩

/--
执行 repatch 计划（对照 `Editor.run_repatch/3`）：
- 全降级（`discards = [] ∧ attaches = []`）不产生任何历史边；
- 否则在单一历史边内原子完成全部 discard + attach。
-/
def runRepatch (h : PinHistory) (plan : RepatchPlan) (pin : Option NodeId := none) :
    Except (HistoryError LifecycleError) PinHistory :=
  if plan.discards.isEmpty && plan.attaches.isEmpty then
    .ok h
  else
    History.run applyPatchBatch h { discards := plan.discards, attaches := plan.attaches } pin
      (some "repatch")

/--
显式替换/升级 pin（对照 `Editor.replace_pin/4`）：
- 拒绝以 `modelOutputV1` 为源或目标；
- 拒绝跨世代降级（`v2 → legacy`）；
- 校验 `expressible` 并现场重签底料；
- 复用 `PatchBatchCmd` 落一条历史边（undo 一步还原）。
-/
def replacePin {Ph : Type} (digest : PinBase → String) (h : PinHistory)
    (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (patchId newPatchId : String)
    (newPayload : PinPayload) (pin : Option NodeId := none) :
    Except LifecycleError (PinHistory × String × PayloadSchema) :=
  match findAlivePatch h.present patchId with
  | none => .error (.patchNotAlive patchId)
  | some oldPatch =>
      if !oldPatch.semanticsImplemented then
        .error .missingPinSemantics
      else
        match describePayload oldPatch.channel oldPatch.payload,
              describePayload oldPatch.channel newPayload with
        | .error err, _ => .error err
        | _, .error err => .error err
        | .ok oldDesc, .ok newDesc =>
            if !canReplace oldDesc.payloadSchema newDesc.payloadSchema then
              if newDesc.payloadSchema == .modelOutputV1 then
                .error .outputExtractionRequired
              else
                .error (.pinSchemaDowngrade oldDesc.payloadSchema newDesc.payloadSchema)
            else
              match expressible notes notePhonemes oldPatch.noteId newPayload with
              | .error err => .error err
              | .ok () =>
                  match deriveBase trackId notes voicebankDigest phonologyDigest
                      oldPatch.noteId newDesc with
                  | .error err => .error err
                  | .ok freshBase =>
                      let replacement : TrackPatch :=
                        { oldPatch with
                          id := newPatchId
                          baseDigest := digest freshBase
                          payload := newPayload }
                      let cmd : PatchBatchCmd :=
                        { discards := [oldPatch.id], attaches := [replacement] }
                      match History.run applyPatchBatch h cmd pin (some "replace_pin") with
                      | .error (.stalePin expected current) => .error (.stalePin expected current)
                      | .error (.execFailed err) => .error err
                      | .error _ => .error (.patchNotAlive patchId)
                      | .ok nextH => .ok (nextH, newPatchId, newDesc.payloadSchema)

end PinLifecycle

end NeumeCore
