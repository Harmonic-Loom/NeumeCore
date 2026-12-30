import NeumeCore.SVS.Workspace
import NeumeCore.Editing.WarpProvider
import NeumeCore.Generic.PinBinding
import NeumeCore.Generic.Anchor
import NeumeCore.Generic.CheckPipeline
import NeumeCore.Generic.Repatch
import NeumeCore.Generic.CurveChannel
import NeumeCore.Instances.PitchCurve
import NeumeCore.Instances.DurationCurve

/-!
# NeumeCore.PinLifecycle

D4：Pin 生命周期编排的纯语义模型。

引擎本身只通过 `SvsCurveSpec` 注册表分派 `describe`、可表达性、redirect、lowering、分桶合并与
帧投影；所有具体通道规则位于 `Instances/PitchCurve` 与 `Instances/DurationCurve`。默认入口的
`channels` 参数缺省为 `defaultCurveChannels`，调用方可传入自定义注册表而无需改引擎代码。
-/

set_option autoImplicit false

namespace NeumeCore

namespace PinLifecycle

-- ============================================================
-- 1. 默认实例注册表与分派入口
-- ============================================================

/-- 默认曲线通道注册表；顺序即同优先级查找顺序，`resolve` 拒绝重复 channel id。 -/
def defaultCurveChannels : List SvsCurveSpec :=
  [NeumeCore.Instances.PitchCurve.pitchSpec,
   NeumeCore.Instances.PitchCurve.pitchOffsetSpec,
   NeumeCore.Instances.DurationCurve.durationSpec]

def outputMatchesPinChannel (pinCh : PinChannel) (outCh : Output.OutputChannel)
    (stages : List (Output.OutputStageSpec Output.PacketValues Output.OutputPayload) :=
      Output.defaultOutputStages) : Bool :=
  match Output.lookupStageSpec stages outCh with
  | some spec => spec.pinChannel == some pinCh
  | none => false

def describePayload (channel : PinChannel) (payload : PinPayload)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError Descriptor :=
  Generic.CurveChannel.describePayload curveRegistryError channels channel payload

-- ============================================================
-- 2. 底料推导、版本化支持锚与可表达性
-- ============================================================

def deriveBase (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (noteId : ElemId)
    (desc : Descriptor)
    (providers := defaultBaseProviders) : Except LifecycleError PinBase :=
  deriveBaseWith providers
    { trackId := trackId
      notes := notes
      voicebankDigest := voicebankDigest
      phonologyDigest := phonologyDigest }
    noteId desc

theorem deriveBase_congr (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (noteId : ElemId)
    {desc other : Descriptor} (same : desc.baseSchema = other.baseSchema) :
    deriveBase trackId notes voicebankDigest phonologyDigest noteId desc =
      deriveBase trackId notes voicebankDigest phonologyDigest noteId other := by
  unfold deriveBase deriveBaseWith
  rw [same]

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

structure SupportContext where
  trackId : TrackId
  notes : List PinNote
  voicebankDigest : Option String
  phonologyDigest : Option String
  deriving Repr, DecidableEq

structure SupportCapture where
  noteId : ElemId
  expected : String
  deriving Repr, DecidableEq

abbrev SupportEvidence := Generic.PinBinding.Evidence ElemId String LifecycleError
abbrev SupportOutcome := Except LifecycleError SupportEvidence

def scoreRegionInterpreter (digest : PinBase → String) :
    Generic.Anchor.Interpreter SupportCapture SupportContext SupportOutcome where
  key := scoreRegionAnchorKey
  version := supportAnchorVersion
  validate := fun _ => .ok ()
  evaluate := fun capture context =>
    match deriveBase context.trackId context.notes context.voicebankDigest
        context.phonologyDigest capture.noteId scorePitchDescriptor with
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
        context.phonologyDigest capture.noteId phonemeDurationDescriptor with
    | .error reason => .error reason
    | .ok base =>
        .ok (Generic.PinBinding.inspectAligned capture.noteId capture.noteId
          capture.expected (digest base)
          (fun expected observed => Generic.PinBinding.exactSupport observed expected)
          (fun _ => .ok ()))

def supportRegistry (digest : PinBase → String) :
    List (Generic.Anchor.Interpreter SupportCapture SupportContext SupportOutcome) :=
  [scoreRegionInterpreter digest, phonemeCorrespondenceInterpreter digest]

def checkDurationV2Values {Ph : Type} (noteId : ElemId) (membership : Membership)
    (seq : List Ph) (values : List SegmentDuration) : Except LifecycleError Unit :=
  checkDurationV2Length noteId membership seq.length values

def expressible {Ph : Type} (notes : List PinNote) (notePhonemes : NotePhonemes Ph)
    (noteId : ElemId) (payload : PinPayload)
    (channels : List SvsCurveSpec := defaultCurveChannels) : Except LifecycleError Unit :=
  let ctx : CurveChannelContext :=
    { notes := notes
      phonemeLength := fun id => (notePhonemes id).map List.length }
  Generic.CurveChannel.expressible curveRegistryError channels ctx noteId payload

def redirectPayload (notes : List PinNote) (noteId : ElemId) (payload : PinPayload)
    (channels : List SvsCurveSpec := defaultCurveChannels) : Option PinPayload :=
  let ctx : CurveChannelContext := { notes := notes }
  match Generic.CurveChannel.findForPayload curveRegistryError channels payload with
  | .ok spec => spec.redirect ctx noteId payload
  | .error _ => none

def expressibleOrRedirect {Ph : Type} (notes : List PinNote) (notePhonemes : NotePhonemes Ph)
    (noteId : ElemId) (payload : PinPayload)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError (PinPayload × Bool) :=
  let ctx : CurveChannelContext :=
    { notes := notes
      phonemeLength := fun id => (notePhonemes id).map List.length }
  Generic.CurveChannel.expressibleOrRedirect curveRegistryError channels ctx noteId payload

-- ============================================================
-- 3. 帧投影与 lowering
-- ============================================================

def projectIntent {Ph : Type} (warp : Warp) (notes : List PinNote) (probe : NotePhonemes Ph)
    (startOf : SegmentRef → Option Coord) (noteId : ElemId) (payload : PinPayload)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except ProjectionFailure (List FrameIntent) := do
  let (effective, _) ←
    (expressibleOrRedirect notes probe noteId payload channels).mapError ProjectionFailure.invalid
  let ctx : CurveChannelContext :=
    { notes := notes
      phonemeLength := fun id => (probe id).map List.length
      warp := warp
      startOf := startOf }
  let spec ← (Generic.CurveChannel.findForPayload curveRegistryError channels effective).mapError
    ProjectionFailure.invalid
  spec.projectFrames ctx noteId effective

def outputPatch (track : SvsTrack) (slot : Output.SlotPatch) : Except Output.OutputEditorError SvsPatch := do
  let (noteId, pin) ← slot.toOutputPin
  let channel : PinChannel :=
    match Output.lookupStageSpec Output.defaultOutputStages pin.channel with
    | some spec => (spec.pinChannel.getD pin.channel)
    | none => pin.channel
  let mounted := EditPatch.mkSvs slot.id track.id noteId channel pin.baseDigest
    (.modelOutputV1 pin.channel pin.payload pin.feature) track.space.version
  return { mounted with anchorVersion := pin.anchorVersion }

def lowerIntent (notes : List PinNote) (_memberships : List Membership) (noteId : ElemId)
    (intent : PinPayload) (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError LoweredPayload :=
  if intent.isModelOutput then
    .error .outputExtractionRequired
  else
    let ctx : CurveChannelContext := { notes := notes }
    match Generic.CurveChannel.findForPayload curveRegistryError channels intent with
    | .ok spec => spec.lower ctx noteId intent
    | .error err => .error err

def lowerOne (notes : List PinNote) (_memberships : List Membership) (pin : ResolvedPin)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError LoweredPayload :=
  if pin.descriptor.payloadSchema ≠ pin.payload.schema then
    .error (.descriptorMismatch pin.descriptor.payloadSchema)
  else
    let ctx : CurveChannelContext :=
      { notes := notes
        patchId := pin.patchId
        baseDigest := pin.baseDigest
        anchorVersion := pin.anchorVersion }
    match Generic.CurveChannel.resolve curveRegistryError channels pin.channel with
    | .ok spec => spec.lower ctx pin.noteId pin.payload
    | .error err => .error err

def putChannelPin (acc : LoweredPins) (channel : PinChannel) (noteId : ElemId)
    (payload : LoweredPayload) (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError LoweredPins :=
  match Generic.CurveChannel.putChannelPin curveRegistryError channels acc.buckets
      channel noteId payload with
  | .ok buckets => .ok { buckets := LoweredPins.sortBuckets buckets }
  | .error err => .error err

def lowerAux (notes : List PinNote) (_memberships : List Membership) (acc : LoweredPins)
    (channels : List SvsCurveSpec := defaultCurveChannels) : List ResolvedPin →
    Except LifecycleError LoweredPins
  | [] => .ok acc
  | pin :: rest =>
      match lowerOne notes (membershipsOf notes) pin channels with
      | .error err => .error err
      | .ok lowered =>
          match putChannelPin acc pin.channel pin.noteId lowered channels with
          | .error err => .error err
          | .ok nextAcc => lowerAux notes (membershipsOf notes) nextAcc channels rest

/-- 非输出同通道 later-write-wins，任一方为模型输出则报 `ambiguousOutputPins`；桶按 channel 字符串索引。 -/
def lower (resolved : List ResolvedPin) (notes : List PinNote)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError LoweredPins :=
  lowerAux notes (membershipsOf notes) {} channels resolved

-- ============================================================
-- 4. `Identity.adjudicate` 与三阶段 `Editor.check`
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

def inspectSupport (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patch : SvsPatch)
    (channels : List SvsCurveSpec := defaultCurveChannels)
    (keyTable : List (BaseSchema × String) := baseSupportKeys)
    (extraInterpreters :
      List (Generic.Anchor.Interpreter SupportCapture SupportContext SupportOutcome) := []) :
    Except LifecycleError SupportEvidence := do
  let some channel := patch.pinChannel?
    | throw (.unknownChannel patch.channel)
  let descriptor ← describePayload channel patch.payload channels
  if descriptor.baseSchema == .modelOutputBaseV1 then throw .outputExtractionRequired
  let some key := lookupAssoc keyTable descriptor.baseSchema
    | throw (.unknownBaseSchema descriptor.baseSchema)
  let saved : Generic.Anchor.Description SupportCapture :=
    { interpreter := key
      version := patch.anchorVersion
      capture := { noteId := patch.noteId, expected := patch.baseDigest } }
  let closure ← (Generic.Anchor.bind (supportRegistry digest ++ extraInterpreters) saved).mapError
    LifecycleError.anchorFailed
  closure.run { trackId := trackId, notes := notes
                voicebankDigest := voicebankDigest, phonologyDigest := phonologyDigest }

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
  · have hbase' : deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId
        scorePitchDescriptor = .ok base := by
      rw [← deriveBase_congr trackId notes voicebankDigest phonologyDigest patch.noteId hs]
      exact hbase
    have hne : BaseSchema.scoreRegionV1 ≠ BaseSchema.modelOutputBaseV1 := by decide
    simp [inspectSupport, hver, hch, hdesc, hs, hne, baseSupportKeys,
      scoreRegionAnchorKey, phonemeCorrespondenceAnchorKey, supportRegistry,
      scoreRegionInterpreter, phonemeCorrespondenceInterpreter, Generic.Anchor.bind,
      Generic.Anchor.resolve, scorePitchDescriptor, bind, Except.bind, pure, Except.pure,
      Except.mapError, lookupAssoc]
    unfold scorePitchDescriptor at hbase'
    rw [hbase']
  · have hbase' : deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId
        phonemeDurationDescriptor = .ok base := by
      rw [← deriveBase_congr trackId notes voicebankDigest phonologyDigest patch.noteId hp]
      exact hbase
    have hne : BaseSchema.phonemeCorrespondenceV1 ≠ BaseSchema.modelOutputBaseV1 := by decide
    have hne12 : BaseSchema.scoreRegionV1 ≠ BaseSchema.phonemeCorrespondenceV1 := by decide
    simp [inspectSupport, hver, hch, hdesc, hp, hne, hne12, baseSupportKeys,
      scoreRegionAnchorKey, phonemeCorrespondenceAnchorKey, supportRegistry,
      scoreRegionInterpreter, phonemeCorrespondenceInterpreter, Generic.Anchor.bind,
      Generic.Anchor.resolve, phonemeDurationDescriptor, bind, Except.bind, pure, Except.pure,
      Except.mapError, lookupAssoc]
    unfold phonemeDurationDescriptor at hbase'
    rw [hbase']

def adjudicateOne (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patch : SvsPatch)
    (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) : Option CheckIssue :=
  let issue := fun (reason : LifecycleError) => some ({
    stage := .probe
    trackId := trackId
    patchId := some patch.pid
    noteId := some patch.noteId
    channel := patch.pinChannel?
    reason := reason } : CheckIssue)
  if patch.payload.isModelOutput then none
  else if !patch.semanticsImplemented extras then issue .missingPinSemantics
  else match inspectSupport digest trackId notes voicebankDigest phonologyDigest patch channels with
    | .error (.unknownNote _) => issue .identityUnavailable
    | .error reason => issue reason
    | .ok evidence =>
      match Generic.Intervention.onMatch evidence (fun original current => decide (current = original)) with
      | .ok true => none
      | _ => issue .baseChanged

def projectPatch {Ph : Type} (digest : PinBase → String) (track : SvsTrack)
    (voicebank phonology : Option String) (probe : NotePhonemes Ph) (warp : Warp)
    (startOf : SegmentRef → Option Coord) (patchId : PatchId)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except ProjectionFailure (List FrameIntent) := do
  let some patch := track.patches.find? (fun item => item.pid == patchId)
    | throw (.invalid (.patchNotAlive patchId))
  if !patch.alignedIn track.space then throw (.invalid .identityUnavailable)
  let notes := SvsTrack.notes track
  if let some issue := adjudicateOne digest track.id notes voicebank phonology patch track.extras channels then
    throw (.invalid issue.reason)
  projectIntent warp notes probe startOf patch.noteId patch.payload channels

def adjudicate (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (voicebankDigest phonologyDigest : Option String) (patches : List SvsPatch)
    (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) : List CheckIssue :=
  patches.filterMap (adjudicateOne digest trackId notes voicebankDigest phonologyDigest · extras channels)

def resolvePinsAux (trackId : TrackId) (extras : SvsExtras) (acc : List ResolvedPin)
    (channels : List SvsCurveSpec := defaultCurveChannels) (patches : List SvsPatch) :
    Except CheckIssue (List ResolvedPin) :=
  match patches with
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
                reason := .unknownChannel patch.channel }
        | some ch =>
            match describePayload ch patch.payload channels with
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
                resolvePinsAux trackId extras (resolved :: acc) channels rest

def resolvePins (trackId : TrackId) (patches : List SvsPatch) (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except CheckIssue (List ResolvedPin) :=
  resolvePinsAux trackId extras [] channels patches

structure ProbeInput where
  modelErrors : List String := []
  deriving Repr, DecidableEq

inductive CheckOutcome where
  | passed (pins : LoweredPins)
  | failed (issues : List CheckIssue)
  deriving Repr, DecidableEq

def checkedProbeStages (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) :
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
  resolve _ := resolvePins trackId patches extras channels
  lower resolved := lower resolved notes channels
  lowerIssue err := { stage := .pin, trackId := trackId, reason := err }
  identityIssues _ := adjudicate digest trackId notes voicebankDigest phonologyDigest patches extras channels
  modelIssues _ := probe.modelErrors.map fun msg =>
    { stage := .model, trackId := trackId, reason := .modelProbeFailed msg }

def checkedProbe (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) : CheckOutcome :=
  (Generic.runCheckPipeline
    (checkedProbeStages digest trackId notes voicebankDigest phonologyDigest
      patches probe space extras channels)).fold CheckOutcome.passed CheckOutcome.failed

def checkedProbeTrack (digest : PinBase → String)
    (track : SvsTrack) (voicebankDigest phonologyDigest : Option String)
    (probe : ProbeInput)
    (channels : List SvsCurveSpec := defaultCurveChannels) : CheckOutcome :=
  checkedProbe digest track.id track.notes voicebankDigest phonologyDigest
    track.patches probe track.space track.extras channels

-- ============================================================
-- 5. `planRepatch` / `runRepatch`、`replacePin` 与 History 衔接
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
    (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError (SvsPatch × Bool) :=
  if patch.trackId != trackId then
    .error (.wrongTrack trackId patch.trackId)
  else if !patch.semanticsImplemented extras then
    .error .missingPinSemantics
  else
    match patch.pinChannel? with
    | none => .error (.unknownChannel patch.channel)
    | some ch =>
        match describePayload ch patch.payload channels with
        | .error err => .error err
        | .ok desc =>
            match expressibleOrRedirect notes notePhonemes patch.noteId patch.payload channels with
            | .error err => .error err
            | .ok (effectivePayload, redirected) =>
                match deriveBase trackId notes voicebankDigest phonologyDigest patch.noteId desc with
                | .error err => .error err
                | .ok freshBase =>
                    .ok (signReplacement digest freshBase patch newPatchId effectivePayload, redirected)

def repatchPolicy {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Generic.RepatchPolicy (SvsPatch × String) (SvsPatch × Bool)
      String SvsPatch RepatchItemResult LifecycleError where
  attempt target := planRepatchOne digest trackId notes voicebankDigest phonologyDigest
    notePhonemes target.1 target.2 extras channels
  discard target := target.1.pid
  attachment candidate := candidate.1
  succeeded target candidate := ⟨target.1.pid, .repatched candidate.2⟩
  degraded target err := ⟨target.1.pid, .degraded err⟩

def planRepatch {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (targets : List (SvsPatch × String))
    (extras : SvsExtras := {})
    (channels : List SvsCurveSpec := defaultCurveChannels) : RepatchPlan :=
  let batch := Generic.planReplacements
    (repatchPolicy digest trackId notes voicebankDigest phonologyDigest notePhonemes extras channels) targets
  ⟨batch.discards, batch.attaches, batch.reports⟩

def prepareRepatch {Ph : Type} (digest : PinBase → String) (h : SvsHistory)
    (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (targets : List (PatchId × PatchId)) (pin : NodeId)
    (channels : List SvsCurveSpec := defaultCurveChannels) : Except LifecycleError RepatchPlan := do
  if pin != h.cursor then throw (.stalePin pin h.cursor)
  let track ← (Workspace.fetchTrack h.present trackId).mapError fun _ => .unknownTrack trackId
  let patches ← fetchAlivePatches track.patches (targets.map Prod.fst)
  return planRepatch digest trackId (SvsTrack.notes track) vb ph np
    (patches.zip (targets.map Prod.snd)) track.extras channels

def runRepatch {Ph : Type} (digest : PinBase → String) (h : SvsHistory)
    (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (targets : List (PatchId × PatchId)) (pin : NodeId)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except LifecycleError (SvsHistory × RepatchPlan) :=
  match prepareRepatch digest h trackId vb ph np targets pin channels with
  | .error err => .error err
  | .ok plan =>
    if plan.discards.isEmpty && plan.attaches.isEmpty then .ok (h, plan)
    else
      match History.run (Command.executeReplay defaultPatchIdMinter) h
          (.repatchPatches (plan.discards.map fun pid => (trackId, pid, "repatch")) plan.attaches "Repatch")
          (some pin) (some "repatch") with
      | .error err => .error (.commitFailed err)
      | .ok next => .ok (next, plan)

def replacePin {Ph : Type} (digest : PinBase → String) (h : SvsHistory)
    (trackId : TrackId)
    (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (patchId newPatchId : String)
    (newPayload : PinPayload) (pin : Option NodeId := none)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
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
            | none => .error (.unknownChannel oldPatch.channel)
            | some ch =>
                match describePayload ch oldPatch.payload channels,
                    describePayload ch newPayload channels with
                | .error err, _ => .error err
                | _, .error err => .error err
                | .ok oldDesc, .ok newDesc =>
                    if !canReplace oldDesc.payloadSchema newDesc.payloadSchema then
                      if newDesc.payloadSchema == .modelOutputV1 then
                        .error .outputExtractionRequired
                      else
                        .error (.outputBoundaryViolation oldDesc.payloadSchema newDesc.payloadSchema)
                    else
                      match expressible (SvsTrack.notes track) notePhonemes oldPatch.noteId newPayload channels with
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
                              | .ok next => .ok (next, newPatchId, newDesc.payloadSchema)

end PinLifecycle

end NeumeCore
