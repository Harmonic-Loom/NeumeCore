import NeumeCore.SVS.OutputCore
import NeumeCore.Generic.CurveChannel
import NeumeCore.Editing.Command

/-!
# Pin / 曲线通道共享类型

承载默认 SVS 工作区组合使用的值类型、错误类型与纯辅助函数。
`PinChannel`、schema 标签和 `BaseSchema` 均为字符串别名，不是闭合枚举；通道分派规则不在此定义，
而由各曲线实例的 `Generic.CurveChannel.Spec` 回调提供。
-/

set_option autoImplicit false

namespace NeumeCore

namespace PinLifecycle

def supportAnchorVersion : Nat := 1

def scoreRegionAnchorKey : String := "svs.scoreRegionV1"
def phonemeCorrespondenceAnchorKey : String := "svs.phonemeCorrespondenceV1"

/-- Pin 通道标签；实例可用任意非冲突字符串注册新通道。 -/
abbrev PinChannel := String

namespace PinChannel
def pitch : PinChannel := "pitch"
def pitchOffset : PinChannel := "pitch_offset"
def duration : PinChannel := "duration"

def toString (ch : PinChannel) : String := ch

def ofString? (s : String) : Option PinChannel := some s

@[simp] theorem ofString_toString (ch : PinChannel) : ofString? ch.toString = some ch := rfl
end PinChannel

/-- v2 `pitch_curve_v2` 控制点（`note_tick` 相对偏移 + 相对 anchor handle）。 -/
structure CurvePointV2 where
  offsetTick : Int
  value : Pitch
  handleLeft : Option (Int × Coord) := none
  handleRight : Option (Int × Coord) := none
  deriving Repr, DecidableEq

/-- v2 `phoneme_duration_v2` 单项：stable segment ref + tick 时长。 -/
structure SegmentDuration where
  segment : SegmentRef
  durationTick : Int
  deriving Repr, DecidableEq

/-- 默认 SVS 示例工作区组合的载荷值类型；生命周期引擎本身通过注册表回调处理载荷。 -/
inductive PinPayload where
  | scorePitchV2 (values : List (Int × Pitch))
  | pitchOffsetV2 (values : List (Int × Coord))
  | pitchCurveV2 (points : List CurvePointV2)
  | phonemeDurationV2 (values : List SegmentDuration)
  | modelOutputV1 (channel : Output.OutputChannel) (payload : Output.OutputPayload)
      (feature : Option (Output.OutputBase × Coord) := none)
  deriving Repr, DecidableEq

namespace PinPayload

def schema : PinPayload → PayloadSchema
  | .scorePitchV2 _ => .scorePitchV2
  | .pitchOffsetV2 _ => .pitchOffsetV2
  | .pitchCurveV2 _ => .pitchCurveV2
  | .phonemeDurationV2 _ => .phonemeDurationV2
  | .modelOutputV1 .. => .modelOutputV1

def isModelOutput : PinPayload → Bool
  | .modelOutputV1 .. => true
  | _ => false

end PinPayload

/-- 内置普通 Pin 的持久化底料值。 -/
inductive PinBase where
  | scoreRegionV1 (base : ScoreRegionV1)
  | phonemeCorrespondenceV1 (base : PhonemeCorrespondenceV1)
  deriving Repr, DecidableEq

namespace PinBase

def schema : PinBase → BaseSchema
  | .scoreRegionV1 _ => .scoreRegionV1
  | .phonemeCorrespondenceV1 _ => .phonemeCorrespondenceV1

end PinBase

/-- 生命周期各阶段的 tagged error。 -/
inductive LifecycleError where
  | unknownChannel (channel : String)
  | duplicateChannel (channel : String)
  | unsupportedPayload
  | unknownBaseSchema (schema : BaseSchema)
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

/-- 注册表错误到领域错误的统一映射。 -/
def curveRegistryError : Generic.CurveChannel.RegistryError → LifecycleError
  | .unknownChannel ch => .unknownChannel ch
  | .duplicateChannel ch => .duplicateChannel ch
  | .unsupportedPayload => .unsupportedPayload

/-- 音高类 pin 的标量域：绝对音高 `Pitch` 与相对偏移 `Coord` 显式分开。 -/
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

/-- 内置 lower 输出的载荷形状；`valuePoints` 供自定义字符串通道输出 `Coord` 点列。 -/
inductive LoweredPayload where
  | pitchPoints (points : List (Int × Pitch))
  | pitchOffsets (points : List (Int × Coord))
  | pitchCurve (points : List LoweredCurvePoint)
  | phonemeDuration (durations : List (Int × Int))
  | modelOutput (pin : Output.OutputPin)
  | valuePoints (channel : PinChannel) (points : List (Int × Coord))
  deriving Repr, DecidableEq

namespace LoweredPayload

def isModelOutput : LoweredPayload → Bool
  | .modelOutput _ => true
  | _ => false

end LoweredPayload

def scorePitchDescriptor : Descriptor := ⟨.scorePitchV2, .scoreRegionV1, .score⟩
def pitchOffsetDescriptor : Descriptor := ⟨.pitchOffsetV2, .scoreRegionV1, .score⟩
def phonemeDurationDescriptor : Descriptor := ⟨.phonemeDurationV2, .phonemeCorrespondenceV1, .correspondence⟩
def pitchCurveDescriptor : Descriptor := ⟨.pitchCurveV2, .scoreRegionV1, .score⟩
def modelOutputDescriptor : Descriptor := ⟨.modelOutputV1, .modelOutputBaseV1, .modelOutput⟩

def baseSupportKeys : List (BaseSchema × String) :=
  [ (.scoreRegionV1, scoreRegionAnchorKey), (.phonemeCorrespondenceV1, phonemeCorrespondenceAnchorKey) ]

/-- 按通道字符串分桶的 lowering 结果；新增通道自动获得新桶，无需改记录字段。 -/
structure LoweredPins where
  buckets : Generic.CurveChannel.BucketMap ElemId LoweredPayload := []
  deriving Repr, DecidableEq

namespace LoweredPins

def empty : LoweredPins := ⟨[]⟩

/-- 按通道字符串字典序规范化桶顺序，使 `LoweredPins` 等值与写入先后无关。 -/
def sortBuckets (bs : Generic.CurveChannel.BucketMap ElemId LoweredPayload) :=
  bs.mergeSort fun a b => decide (a.1 ≤ b.1)

@[simp] theorem sortBuckets_nil : sortBuckets [] = [] := by simp [sortBuckets]
@[simp] theorem sortBuckets_singleton (ch : PinChannel)
    (items : List (ElemId × LoweredPayload)) : sortBuckets [(ch, items)] = [(ch, items)] := by
  simp [sortBuckets]

def forChannel (lp : LoweredPins) (ch : PinChannel) : List (ElemId × LoweredPayload) :=
  Generic.CurveChannel.lookupBucket lp.buckets ch

def pitch (lp : LoweredPins) : List (ElemId × LoweredPayload) := lp.forChannel .pitch
def pitchOffset (lp : LoweredPins) : List (ElemId × LoweredPayload) := lp.forChannel .pitchOffset
def duration (lp : LoweredPins) : List (ElemId × LoweredPayload) := lp.forChannel .duration

end LoweredPins

/-- 曲线通道回调的求值上下文；按单次调用传入，可携带当前 patch 的身份元数据。 -/
structure CurveChannelContext where
  trackId : TrackId := ""
  notes : List PinNote
  voicebankDigest : Option String := none
  phonologyDigest : Option String := none
  phonemeLength : ElemId → Option Nat := fun _ => none
  warp : Warp := .identity
  startOf : SegmentRef → Option Coord := fun _ => none
  patchId : String := ""
  baseDigest : String := ""
  anchorVersion : Nat := supportAnchorVersion

abbrev SvsCurveSpec := Generic.CurveChannel.Spec
  CurveChannelContext ElemId PinPayload Descriptor PinBase LoweredPayload
  FrameIntent LifecycleError ProjectionFailure

-- ============================================================
-- 纯辅助函数（供实例与生命周期包装共用）
-- ============================================================

def pinNoteLe (a b : PinNote) : Bool :=
  a.startTick < b.startTick || (a.startTick == b.startTick && a.id ≤ b.id)

def insertPinNote (x : PinNote) : List PinNote → List PinNote
  | [] => [x]
  | y :: rest => if pinNoteLe x y then x :: y :: rest else y :: insertPinNote x rest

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

def ensurePhonologyDigest (trackId : TrackId)
    (voicebankDigest phonologyDigest : Option String) : Except LifecycleError Unit :=
  if voicebankDigest.isSome && phonologyDigest.isNone then
    .error (.missingPhonologyDigest trackId)
  else
    .ok ()

def checkPitchOffsets (noteId : ElemId) (span : Int) : List Int → Except LifecycleError Unit
  | [] => .ok ()
  | offset :: rest =>
      if 0 ≤ offset ∧ offset < span then
        checkPitchOffsets noteId span rest
      else
        .error (.pitchOffsetOutOfRange noteId offset span)

def checkDurationV2Length (noteId : ElemId) (membership : Membership) (seqLen : Nat) :
    List SegmentDuration → Except LifecycleError Unit
  | [] => .ok ()
  | v :: rest =>
      if v.durationTick ≤ 0 then
        .error (.invalidDurationValue v.durationTick)
      else if v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex then
        .error (.segmentRefMismatch noteId v.segment)
      else if v.segment.index < seqLen then
        checkDurationV2Length noteId membership seqLen rest
      else
        .error (.phonemeIndexOutOfRange v.segment.index seqLen)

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

def frameAtWarp (warp : Warp) (tick : Coord) : Except ProjectionFailure Coord :=
  match Warp.evalAt warp tick with
  | some frame => .ok frame
  | none => .error (.uncovered tick)

/-- 同通道分桶规则：普通意图 later-write-wins，任一方为模型输出则拒绝同音符多 pin。 -/
def putCurveBucket (channel : PinChannel) (bucket : List (ElemId × LoweredPayload))
    (target : ElemId) (value : LoweredPayload) :
    Except LifecycleError (List (ElemId × LoweredPayload)) :=
  match bucket.find? (fun item => item.1 == target) with
  | some prev =>
      if prev.2.isModelOutput || value.isModelOutput then
        .error (.ambiguousOutputPins channel target)
      else
        .ok (Generic.CurveChannel.assocPut bucket target value)
  | none => .ok (Generic.CurveChannel.assocPut bucket target value)

def deriveBaseWith (providers : List (BaseSchema × (CurveChannelContext → ElemId → Except LifecycleError PinBase)))
    (ctx : CurveChannelContext) (noteId : ElemId) (desc : Descriptor) : Except LifecycleError PinBase :=
  match lookupAssoc providers desc.baseSchema with
  | some derive => derive ctx noteId
  | none => .error (.unknownBaseSchema desc.baseSchema)

def defaultBaseProviders :
    List (BaseSchema × (CurveChannelContext → ElemId → Except LifecycleError PinBase)) :=
  [ (BaseSchema.scoreRegionV1, fun ctx noteId =>
      match findNote ctx.notes noteId with
      | none => .error (.unknownNote noteId)
      | some note => .ok (.scoreRegionV1 (deriveScoreRegionV1 ctx.trackId note)))
  , (BaseSchema.phonemeCorrespondenceV1, fun ctx noteId =>
      match ensurePhonologyDigest ctx.trackId ctx.voicebankDigest ctx.phonologyDigest with
      | .error err => .error err
      | .ok () =>
          let memberships := membershipsOf ctx.notes
          match findNote ctx.notes noteId, findMembership memberships noteId with
          | some note, some membership =>
              let memberIds := (membersOfUnit membership.headId memberships).map Membership.id
              let unitMembers := memberIds.filterMap (findNote ctx.notes)
              .ok (.phonemeCorrespondenceV1
                (derivePhonemeCorrespondenceV1 ctx.trackId note membership unitMembers ctx.phonologyDigest))
          | _, _ => .error (.unknownNote noteId))
  , (BaseSchema.modelOutputBaseV1, fun _ _ => .error .outputExtractionRequired) ]

end PinLifecycle

end NeumeCore
