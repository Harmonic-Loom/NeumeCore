import NeumeCore.Checks.Support
import NeumeCore.Instances.ScalarCurveLaws
import NeumeCore.SVS.PinLifecycle
import NeumeCore.SVS.Output

set_option autoImplicit false

namespace NeumeCore.CurveChannelChecks

open NeumeCore.CheckSupport
open scoped NeumeCore.CheckSupport
open NeumeCore.PinLifecycle
open NeumeCore.Instances
open NeumeCore.Instances.ScalarCurve

def fixtures : List String := []

-- ============================================================
-- 纯数据参数的包装入口（参数可 JSON 编码，op 回放可忠实复现）
-- ============================================================

private def curveCtx : ScalarCurve.Ctx := { trackId := "t", spans := [("n1", (0, 100))] }

private def energyHalfPayload : ScalarCurve.Payload :=
  { channel := "energy", curve := { points := [(0, (1 / 2 : Coord)), (10, 1)] } }

private def energyTooHighPayload : ScalarCurve.Payload :=
  { channel := "energy", curve := { points := [(0, (3 / 2 : Coord))] } }

private def vibratoAcceptPayload : ScalarCurve.Payload :=
  { channel := "vibrato", curve := { points := [(0, (3 / 2 : Coord)), (10, (-2 : Coord))] } }

private def tensionCurvePayload : ScalarCurve.Payload :=
  { channel := "tension", curve := { points := [(5, (-11 : Coord))] } }

def curveBucketAfterPut : Generic.CurveChannel.BucketMap String ScalarCurve.OutCurve :=
  match ScalarCurve.putDefaultBucket [] "energy" "n1" { points := [(0, 0)] } with
  | .ok buckets => buckets
  | .error _ => []

-- 自定义 Pin 曲线通道（detune_curve）
private def detuneChannel : PinChannel := "detune_curve"

private def detuneSpec : SvsCurveSpec :=
  { id := detuneChannel
    «matches» := fun payload =>
      match payload with
      | .pitchOffsetV2 _ => true
      | _ => false
    describe := fun payload =>
      match payload with
      | .pitchOffsetV2 _ => .ok ⟨payload.schema, .scoreRegionV1, .score⟩
      | _ => .error (.channelPayloadMismatch detuneChannel payload.schema)
    deriveBase := fun c noteId desc =>
      PinLifecycle.deriveBase c.trackId c.notes c.voicebankDigest c.phonologyDigest noteId desc
    supportAnchorKey := scoreRegionAnchorKey
    expressible := fun c noteId payload =>
      match payload with
      | .pitchOffsetV2 values =>
          match findNote c.notes noteId with
          | none => .error (.unknownNote noteId)
          | some note =>
              checkPitchOffsets noteId ((note.endTick : Int) - note.startTick) (values.map Prod.fst)
      | _ => .error (.channelPayloadMismatch detuneChannel payload.schema)
    lower := fun _ _ payload =>
      match payload with
      | .pitchOffsetV2 values => .ok (.valuePoints detuneChannel values)
      | _ => .error (.channelPayloadMismatch detuneChannel payload.schema)
    mergeBucket := fun bucket noteId value =>
      .ok (Generic.CurveChannel.assocPut bucket noteId value)
    projectFrames := fun _ _ _ => .error (.unsupported (.pitchOffsetV2)) }

private def customPinChannels : List SvsCurveSpec := detuneSpec :: defaultCurveChannels

def detuneDescribe (ch : PinChannel) (p : PinPayload) : Except LifecycleError Descriptor :=
  describePayload ch p customPinChannels

def detuneDefaultDescribe (ch : PinChannel) (p : PinPayload) : Except LifecycleError Descriptor :=
  describePayload ch p

private def detuneNote : PinNote :=
  { id := "n1", startTick := 0, endTick := 480, pitch := .midi 60, lyric := none
    explicitPhonemes := none, melismaFlag := false }

def detuneLower (resolved : List ResolvedPin) (notes : List PinNote) : Except LifecycleError LoweredPins :=
  PinLifecycle.lower resolved notes customPinChannels

private def detuneResolved : List ResolvedPin :=
  [ { patchId := "p-detune", channel := detuneChannel, noteId := "n1"
      descriptor := pitchOffsetDescriptor
      baseDigest := "b", payload := .pitchOffsetV2 [(10, 2)] } ]

private def detuneLowered : LoweredPins :=
  match detuneLower detuneResolved [detuneNote] with
  | .ok lp => lp
  | .error _ => {}

def detuneBucketFor (lp : LoweredPins) (ch : PinChannel) : List (ElemId × LoweredPayload) :=
  lp.forChannel ch

-- 自定义模型输出阶段（Values = List Coord，自定义 Payload 结构）
structure CustomCurvePayload where
  points : List (Int × Coord)
  deriving Repr, DecidableEq

def projectLinear (vals : List Coord) (first last : Nat) (_indices : List Nat) : List Coord :=
  (vals.drop first).take (last - first)

def validateLinear (lo hi : Coord) (payload : CustomCurvePayload)
    (proj : Output.OutputProjection (List Coord)) : Except Output.OutputConflictReason Unit :=
  let spanLen : Int := (proj.endFrame - proj.startFrame : Nat)
  if payload.points.all (fun (f, _v) => decide (0 ≤ f ∧ f < spanLen)) &&
      payload.points.all (fun (_, v) => decide (lo ≤ v ∧ v ≤ hi)) then
    .ok ()
  else
    .error .invalidOutputValues

def applyLinear (segs : List Output.OutputSegment) (vals : List Coord)
    (proj : Output.OutputProjection (List Coord)) (payload : CustomCurvePayload) :
    List Coord × List Output.OutputSegment :=
  let repls := payload.points.map fun (f, v) => (proj.startFrame + f.toNat, v)
  (Output.replaceByIndex repls 0 vals, segs)

def energyStage : Output.OutputStageSpec (List Coord) CustomCurvePayload where
  channel := "energy"
  projectValues := projectLinear
  validate := validateLinear 0 1
  applyValues := applyLinear

def tensionStage : Output.OutputStageSpec (List Coord) CustomCurvePayload where
  channel := "tension"
  projectValues := projectLinear
  validate := validateLinear (-12) 12
  applyValues := applyLinear

def linearStages : List (Output.OutputStageSpec (List Coord) CustomCurvePayload) :=
  [energyStage, tensionStage]

private def linearPacket : Output.OutputPacket (List Coord) :=
  { channel := "energy"
    values := [10, 20, 30, 40]
    segments := [{ noteId := some "n1", language := "en", symbol := "a", startFrame := 0, endFrame := 4 }]
    entries := []
    projections := []
    frameRate := 100
    frameOffset := 0 }

def projectLinearStage (ch : Output.OutputChannel) (noteId : String) :
    Except Output.OutputConflictReason (List Coord) :=
  (Output.projectWith linearStages { linearPacket with channel := ch } noteId).map (·.values)

def fallbackProj : Output.OutputProjection (List Coord) :=
  { base := { channel := "tension", startFrame := 0, endFrame := 4, frameRate := 100,
              segments := [], values := [] }
    values := [10, 20, 30, 40], segments := [], startFrame := 0, endFrame := 4
    indices := [], frameRate := 100 }

def linearStageProj (ch : Output.OutputChannel) : Output.OutputProjection (List Coord) :=
  match Output.projectWith linearStages { linearPacket with channel := ch } "n1" with
  | .ok p => p
  | .error _ => fallbackProj

def validateLinearStage (ch : Output.OutputChannel) (pl : CustomCurvePayload) :
    Except Output.OutputConflictReason Unit :=
  Output.validateWith linearStages ch pl (linearStageProj ch)

def applyLinearStage (pl : CustomCurvePayload) : List Coord :=
  (Output.applyValuesWith linearStages linearPacket (linearStageProj "energy") pl).values

def linearDigest (_ : Output.OutputBase (List Coord)) : String := "linear-base"

def mergeLinearValues : List Coord :=
  let pin : Output.OutputPin (List Coord) CustomCurvePayload :=
    { patchId := some "pe", channel := "energy", baseDigest := linearDigest (linearStageProj "energy").base
      payload := { points := [(0, (1 / 2 : Coord)), (3, 1)] } }
  (Output.mergeWith linearStages linearDigest linearPacket [("n1", pin)] {}).values

-- 三阶段模型输出链（duration → tension → pitch）
private def seg (note : String) (s e : Nat) : Output.OutputSegment :=
  { noteId := some note, language := "en", symbol := "a", startFrame := s, endFrame := e }

private def durPkt : Output.OutputPacket :=
  { channel := .duration, values := .duration [10, 20]
    segments := [seg "n1" 0 10, seg "n2" 10 30]
    entries := [], projections := [], frameRate := 100, frameOffset := 0 }

private def tensionChainSpec : Output.OutputStageSpec Output.PacketValues Output.OutputPayload :=
  { Output.pitchStageSpec with channel := "tension" }

private def chainStageSpecs : List (Output.OutputStageSpec Output.PacketValues Output.OutputPayload) :=
  [Output.durationStageSpec, tensionChainSpec, Output.pitchStageSpec]

private def chainStages (tensionFails : Bool) : List Output.ModelStage :=
  [ { channel := .duration, run := fun _ => .ok durPkt, emptyValues := .duration [] }
  , { channel := "tension"
      run := fun _ =>
        if tensionFails then .error "tension-failed"
        else .ok { durPkt with channel := "tension", values := .pitch [60, 62] }
      emptyValues := .pitch [] }
  , { channel := .pitch
      run := fun _ => .ok { durPkt with channel := .pitch, values := .pitch [70, 72] }
      emptyValues := .pitch [] } ]

private def chainDigest (_ : Output.OutputBase) : String := "chain-base"

def chainRun (tensionFails : Bool) : Except String Output.OutputPacket :=
  Output.runModelStages chainDigest (chainStages tensionFails) [] {} chainStageSpecs

def chainProjKeys (tensionFails : Bool) : List String :=
  match chainRun tensionFails with
  | .ok p => p.projections.map Prod.fst
  | .error _ => []

def chainFailureSummary (tensionFails : Bool) : Bool × Output.PacketValues :=
  match chainRun tensionFails with
  | .ok p => (p.available, p.values)
  | .error _ => (true, .pitch [])

def chainFinalValues (tensionFails : Bool) : Output.PacketValues :=
  match chainRun tensionFails with
  | .ok p => p.values
  | .error _ => .pitch []

private def fixtureProducer : Output.OutputProducer :=
  { runDuration := .ok durPkt
    runPitch := fun _ => .ok { durPkt with channel := .pitch, values := .pitch [70, 72] } }

def defaultChainsAgree : Bool :=
  Output.runModelStages chainDigest (Output.defaultModelStages fixtureProducer)
      (Output.defaultPinsByChannel [] []) = Output.runPipeline chainDigest fixtureProducer [] []

def run : IO Unit := do
  vec "CC01 energy curve passes its own bounds" "NeumeCore.Instances.ScalarCurve.expressDefault"
    (curveCtx, "n1", energyHalfPayload) (fun (c, n, p) => ScalarCurve.expressDefault c n p) (.ok ())
  vec "CC02 energy instance rejects value above one" "NeumeCore.Instances.ScalarCurve.expressDefault"
    (curveCtx, "n1", energyTooHighPayload) (fun (c, n, p) => ScalarCurve.expressDefault c n p)
    (.error (.valueOutOfRange (3 / 2 : Coord) 0 1) : Except ScalarCurve.Error Unit)
  vec "CC03 vibrato instance accepts same value energy rejects" "NeumeCore.Instances.ScalarCurve.expressDefault"
    (curveCtx, "n1", vibratoAcceptPayload) (fun (c, n, p) => ScalarCurve.expressDefault c n p) (.ok ())
  vec "CC04 new tension curve instance works without editing engine" "NeumeCore.Instances.ScalarCurve.expressWith"
    ("tension", (-12 : Coord), (12 : Coord), curveCtx, "n1", tensionCurvePayload)
    (fun (ch, lo, hi, c, n, p) => ScalarCurve.expressWith ch lo hi c n p) (.ok ())
  vec "CC05 cross-channel envelope rejected by channel spec" "NeumeCore.Instances.ScalarCurve.describeDefault"
    ("energy", vibratoAcceptPayload) (fun (ch, p) => ScalarCurve.describeDefault ch p)
    (.error (.wrongChannel "energy" "vibrato") : Except ScalarCurve.Error String)
  vec "CC06 unregistered curve channel returns loud error" "NeumeCore.Instances.ScalarCurve.describeDefault"
    ("unknown_curve", energyHalfPayload) (fun (ch, p) => ScalarCurve.describeDefault ch p)
    (.error (.unknownChannel "unknown_curve") : Except ScalarCurve.Error String)
  vec "CC07 energy bucket created under its string id" "NeumeCore.Generic.CurveChannel.lookupBucket"
    (curveBucketAfterPut, "energy")
    (fun (b, ch) => (Generic.CurveChannel.lookupBucket b ch).length) 1
  vec "CC08 energy write leaves vibrato bucket empty" "NeumeCore.Generic.CurveChannel.lookupBucket"
    (curveBucketAfterPut, "vibrato")
    (fun (b, ch) => Generic.CurveChannel.lookupBucket b ch) []

  let target : Generic.Curve Int Coord := { points := [(0, (60 : Coord)), (10, 62)] }
  let srcAgree : Generic.Curve Int Coord := { points := [(10, 62), (20, 64)] }
  let srcClash : Generic.Curve Int Coord := { points := [(0, 65)] }
  vec "CC09 tolerance merge keeps target value and inserts new key" "NeumeCore.Generic.Curve.mergeWithin"
    ((1 / 2 : Coord), target, srcAgree) (fun (t, tgt, src) => Generic.Curve.mergeWithin t tgt src)
    (.ok { points := [(0, 60), (10, 62), (20, 64)] } : Except Int (Generic.Curve Int Coord))
  vec "CC10 tolerance merge reports conflicting key loudly" "NeumeCore.Generic.Curve.mergeWithin"
    ((1 / 2 : Coord), target, srcClash) (fun (t, tgt, src) => Generic.Curve.mergeWithin t tgt src)
    (.error 0 : Except Int (Generic.Curve Int Coord))

  vec "CC11 custom PinLifecycle channel resolves via custom registry"
    "NeumeCore.CurveChannelChecks.detuneDescribe"
    (detuneChannel, .pitchOffsetV2 [(0, 2)]) (fun (ch, p) => detuneDescribe ch p)
    (.ok pitchOffsetDescriptor : Except LifecycleError Descriptor)
  vec "CC12 custom PinLifecycle channel absent from default registry fails loudly"
    "NeumeCore.CurveChannelChecks.detuneDefaultDescribe"
    (detuneChannel, .pitchOffsetV2 [(0, 2)]) (fun (ch, p) => detuneDefaultDescribe ch p)
    (Except.error (.unknownChannel detuneChannel) : Except LifecycleError Descriptor)
  vec "CC13 custom lower creates exactly one channel bucket"
    "NeumeCore.PinLifecycle.LoweredPins.buckets"
    detuneLowered (fun lp => lp.buckets.length) 1
  vec "CC14 custom lower uses valuePoints shape with channel tag"
    "NeumeCore.CurveChannelChecks.detuneBucketFor"
    (detuneLowered, detuneChannel) (fun (lp, ch) => detuneBucketFor lp ch)
    [("n1", LoweredPayload.valuePoints detuneChannel [(10, 2)])]
  vec "CC15 custom lower does not write into default pitchOffset bucket"
    "NeumeCore.CurveChannelChecks.detuneBucketFor"
    (detuneLowered, PinChannel.pitchOffset) (fun (lp, ch) => detuneBucketFor lp ch) []

  vec "CC16 custom List-Coord model stage projects local values"
    "NeumeCore.CurveChannelChecks.projectLinearStage"
    ("energy", "n1") (fun (ch, n) => projectLinearStage ch n)
    (.ok [10, 20, 30, 40] : Except Output.OutputConflictReason (List Coord))
  vec "CC17 tension stage projects values through custom packet"
    "NeumeCore.CurveChannelChecks.projectLinearStage"
    ("tension", "n1") (fun (ch, n) => projectLinearStage ch n)
    (.ok [10, 20, 30, 40] : Except Output.OutputConflictReason (List Coord))
  vec "CC18 tension stage validates signed values its own way"
    "NeumeCore.CurveChannelChecks.validateLinearStage"
    ("tension", ({ points := [(0, (-10 : Coord)), (1, 3)] } : CustomCurvePayload))
    (fun (ch, pl) => validateLinearStage ch pl) (.ok () : Except Output.OutputConflictReason Unit)
  vec "CC19 energy stage rejects negative value"
    "NeumeCore.CurveChannelChecks.validateLinearStage"
    ("energy", ({ points := [(0, (-1 : Coord))] } : CustomCurvePayload))
    (fun (ch, pl) => validateLinearStage ch pl)
    (Except.error .invalidOutputValues : Except Output.OutputConflictReason Unit)
  vec "CC20 unknown model stage fails validation explicitly"
    "NeumeCore.CurveChannelChecks.validateLinearStage"
    ("unknown_stage", ({ points := [] } : CustomCurvePayload)) (fun (ch, pl) => validateLinearStage ch pl)
    (Except.error (.unknownChannel "unknown_stage") : Except Output.OutputConflictReason Unit)
  vec "CC21 applyValuesWith writes through custom stage callback"
    "NeumeCore.CurveChannelChecks.applyLinearStage"
    ({ points := [(0, (1 / 2 : Coord)), (3, 1)] } : CustomCurvePayload)
    applyLinearStage [(1 / 2 : Coord), 20, 30, 1]

  vec "CC22 three stage chain accumulates all three projection keys"
    "NeumeCore.CurveChannelChecks.chainProjKeys" false chainProjKeys ["duration", "tension", "pitch"]
  vec "CC23 three stage chain advances to last stage values"
    "NeumeCore.CurveChannelChecks.chainFinalValues" false chainFinalValues (.pitch [70, 72])
  vec "CC24 middle failure keeps upstream duration and omits downstream pitch"
    "NeumeCore.CurveChannelChecks.chainProjKeys" true chainProjKeys ["duration", "tension"]
  vec "CC25 middle failure marks packet unavailable with empty values"
    "NeumeCore.CurveChannelChecks.chainFailureSummary" true chainFailureSummary (false, .pitch [])
  vec "CC26 default runModelStages matches runPipeline on duration -> pitch"
    "NeumeCore.CurveChannelChecks.defaultChainsAgree" () (fun _ => defaultChainsAgree) true

end NeumeCore.CurveChannelChecks
