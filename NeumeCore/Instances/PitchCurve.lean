import NeumeCore.SVS.PinTypes
import NeumeCore.Generic.Curve

/-!
# 音高曲线通道实例

`PitchInstance`（绝对音高 `Pitch`）与 `PitchOffsetInstance`（相对偏移 `Coord`）只是
`SvsCurveSpec` 的两个实例值。它们自带通道字符串、载荷匹配、底料 schema、可表达性、redirect、
lowering、分桶合并与帧投影规则；增删通道实例不需要修改生命周期引擎。
-/

set_option autoImplicit false

namespace NeumeCore.Instances.PitchCurve

open NeumeCore.PinLifecycle

def pitchChannel : PinChannel := .pitch
def pitchOffsetChannel : PinChannel := .pitchOffset

/-- 绝对音高实例：覆盖 `scorePitchV2`、`pitchCurveV2` 与 pitch 阶段的 `modelOutputV1`。 -/
def pitchSpec : SvsCurveSpec where
  id := pitchChannel
  «matches» := fun payload =>
    match payload with
    | .scorePitchV2 _ => true
    | .pitchCurveV2 _ => true
    | .modelOutputV1 stage _ _ => stage == .pitch
    | _ => false
  describe := fun payload =>
    match payload with
    | .scorePitchV2 _ => .ok scorePitchDescriptor
    | .pitchCurveV2 _ => .ok pitchCurveDescriptor
    | .modelOutputV1 .pitch (.pitch _) _ => .ok modelOutputDescriptor
    | _ => .error (.channelPayloadMismatch pitchChannel payload.schema)
  deriveBase := fun ctx noteId desc =>
    deriveBaseWith defaultBaseProviders ctx noteId desc
  supportAnchorKey := scoreRegionAnchorKey
  expressible := fun ctx noteId payload =>
    match payload with
    | .scorePitchV2 values =>
        match findNote ctx.notes noteId with
        | none => .error (.unknownNote noteId)
        | some note =>
            let span := (note.endTick : Int) - (note.startTick : Int)
            checkPitchOffsets noteId span (values.map Prod.fst)
    | .pitchCurveV2 points =>
        match findNote ctx.notes noteId with
        | none => .error (.unknownNote noteId)
        | some note =>
            let span := (note.endTick : Int) - (note.startTick : Int)
            checkPitchOffsets noteId span (points.map CurvePointV2.offsetTick)
    | .modelOutputV1 .. => .error .outputExtractionRequired
    | _ => .error (.channelPayloadMismatch pitchChannel payload.schema)
  redirect := fun _ _ _ => none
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
    | .scorePitchV2 values =>
        match findNote ctx.notes noteId with
        | none => .error (.unknownNote noteId)
        | some note => .ok (.pitchPoints (lowerPitchV2 note.startTick values))
    | .pitchCurveV2 points =>
        match findNote ctx.notes noteId with
        | none => .error (.unknownNote noteId)
        | some note =>
            .ok (.pitchCurve (points.map fun pt =>
              { tick := (note.startTick : Int) + pt.offsetTick
                value := pt.value
                handleLeft := pt.handleLeft
                handleRight := pt.handleRight }))
    | _ => .error (.channelPayloadMismatch pitchChannel payload.schema)
  mergeBucket := putCurveBucket pitchChannel
  projectFrames := fun ctx noteId payload =>
    match payload with
    | .scorePitchV2 points =>
        match findNote ctx.notes noteId with
        | none => .error (.invalid (.unknownNote noteId))
        | some note =>
            points.mapM fun (offset, value) => do
              let frame ← frameAtWarp ctx.warp ((note.startTick : Coord) + offset)
              pure (.point .pitch frame (.absolute value))
    | _ => .error (.unsupported payload.schema)
  requiresProbe := false
  isModelOutput := PinPayload.isModelOutput

/-- 相对音高偏移实例：独立于绝对音高桶，值保持有符号 `Coord`。 -/
def pitchOffsetSpec : SvsCurveSpec where
  id := pitchOffsetChannel
  «matches» := fun payload =>
    match payload with
    | .pitchOffsetV2 _ => true
    | _ => false
  describe := fun payload =>
    match payload with
    | .pitchOffsetV2 _ => .ok pitchOffsetDescriptor
    | _ => .error (.channelPayloadMismatch pitchOffsetChannel payload.schema)
  deriveBase := fun ctx noteId desc =>
    deriveBaseWith defaultBaseProviders ctx noteId desc
  supportAnchorKey := scoreRegionAnchorKey
  expressible := fun ctx noteId payload =>
    match payload with
    | .pitchOffsetV2 values =>
        match findNote ctx.notes noteId with
        | none => .error (.unknownNote noteId)
        | some note =>
            let span := (note.endTick : Int) - (note.startTick : Int)
            checkPitchOffsets noteId span (values.map Prod.fst)
    | _ => .error (.channelPayloadMismatch pitchOffsetChannel payload.schema)
  redirect := fun _ _ _ => none
  lower := fun ctx noteId payload =>
    match payload with
    | .pitchOffsetV2 values =>
        match findNote ctx.notes noteId with
        | none => .error (.unknownNote noteId)
        | some note => .ok (.pitchOffsets (lowerPitchV2 note.startTick values))
    | _ => .error (.channelPayloadMismatch pitchOffsetChannel payload.schema)
  mergeBucket := putCurveBucket pitchOffsetChannel
  projectFrames := fun ctx noteId payload =>
    match payload with
    | .pitchOffsetV2 points =>
        match findNote ctx.notes noteId with
        | none => .error (.invalid (.unknownNote noteId))
        | some note =>
            points.mapM fun (offset, value) => do
              let frame ← frameAtWarp ctx.warp ((note.startTick : Coord) + offset)
              pure (.point .pitchOffset frame (.offset value))
    | _ => .error (.unsupported payload.schema)
  requiresProbe := false
  isModelOutput := PinPayload.isModelOutput

/-- 以公共通用曲线表示绝对音高点列。 -/
def absoluteCurve (values : List (Int × Pitch)) : Generic.Curve Int Pitch :=
  { points := values }

/-- 以公共通用曲线表示相对音高偏移点列。 -/
def offsetCurve (values : List (Int × Coord)) : Generic.Curve Int Coord :=
  { points := values }

end NeumeCore.Instances.PitchCurve
