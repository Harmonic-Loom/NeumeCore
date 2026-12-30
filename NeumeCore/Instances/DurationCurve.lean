import NeumeCore.SVS.PinTypes
import NeumeCore.Generic.Curve

/-!
# 时长通道实例

`DurationInstance` 以音素 `SegmentRef` 为键、`Int` tick 时长为值，证明通用通道协议不要求键为数值 tick。
redirect 只按当前 group membership 重写 unit/member 并保留音素下标。
-/

set_option autoImplicit false

namespace NeumeCore.Instances.DurationCurve

open NeumeCore.PinLifecycle

def durationChannel : PinChannel := .duration

def durationSpec : SvsCurveSpec where
  id := durationChannel
  «matches» := fun payload =>
    match payload with
    | .phonemeDurationV2 _ => true
    | .modelOutputV1 stage _ _ => stage == .duration
    | _ => false
  describe := fun payload =>
    match payload with
    | .phonemeDurationV2 _ => .ok phonemeDurationDescriptor
    | .modelOutputV1 .duration (.duration _) none => .ok modelOutputDescriptor
    | _ => .error (.channelPayloadMismatch durationChannel payload.schema)
  deriveBase := fun ctx noteId desc =>
    deriveBaseWith defaultBaseProviders ctx noteId desc
  supportAnchorKey := phonemeCorrespondenceAnchorKey
  expressible := fun ctx noteId payload =>
    match payload with
    | .phonemeDurationV2 values =>
        match findMembership (membershipsOf ctx.notes) noteId with
        | none => .error (.unknownNote noteId)
        | some membership =>
            match ctx.phonemeLength noteId with
            | none => .error (.unknownNote noteId)
            | some seqLen => checkDurationV2Length noteId membership seqLen values
    | .modelOutputV1 .. => .error .outputExtractionRequired
    | _ => .error (.channelPayloadMismatch durationChannel payload.schema)
  redirect := fun ctx noteId payload =>
    match payload with
    | .phonemeDurationV2 values =>
        match findMembership (membershipsOf ctx.notes) noteId with
        | none => none
        | some membership =>
            if values.all (fun v => decide (0 < v.durationTick)) then
              some (.phonemeDurationV2
                (values.map fun v => { v with segment := segmentOf membership v.segment.index }))
            else
              none
    | _ => none
  lower := fun ctx noteId payload =>
    match payload with
    | .modelOutputV1 ch out feature =>
        .ok (.modelOutput
          { patchId := some ctx.patchId
            channel := ch
            baseDigest := ctx.baseDigest
            payload := out
            feature := feature
            anchorVersion := ctx.anchorVersion })
    | .phonemeDurationV2 values =>
        match findMembership (membershipsOf ctx.notes) noteId with
        | none => .error (.unknownNote noteId)
        | some membership =>
            match lowerDurationV2Values noteId membership values with
            | .ok entries => .ok (.phonemeDuration entries)
            | .error err => .error err
    | _ => .error (.channelPayloadMismatch durationChannel payload.schema)
  mergeBucket := putCurveBucket durationChannel
  projectFrames := fun ctx _noteId payload =>
    match payload with
    | .phonemeDurationV2 values =>
        values.mapM fun value => do
          let some start := ctx.startOf value.segment | throw (.missingStart value.segment)
          let first ← frameAtWarp ctx.warp start
          let last ← frameAtWarp ctx.warp (start + value.durationTick)
          if last ≤ first then throw (.collapsed value.segment)
          pure (.duration value.segment first (last - first))
    | _ => throw (.unsupported payload.schema)
  requiresProbe := true
  isModelOutput := PinPayload.isModelOutput

/-- 以公共通用曲线表示 `(音素段引用, tick 时长)` 序列。 -/
def segmentCurve (values : List SegmentDuration) : Generic.Curve SegmentRef Int :=
  { points := values.map fun v => (v.segment, v.durationTick) }

end NeumeCore.Instances.DurationCurve
