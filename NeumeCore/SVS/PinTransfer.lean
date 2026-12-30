import NeumeCore.SVS.PinLifecycle
import NeumeCore.Editing.Annotation
import NeumeCore.Editing.OperationArchive
import NeumeCore.Generic.DependencyGraph

set_option autoImplicit false

namespace NeumeCore.PinTransfer

open PinLifecycle

/-- 音高 pin 的点列；绝对音高与相对偏移已在 `PitchValue` 中分开量纲。 -/
abbrev Points := List (Int × PitchValue)

namespace PitchValue

/-- 在值自身坐标域内的数值：MIDI 为半音、ratio 为频率比、offset 为偏移量。
该值用于同域内的排序/容差比较，不把不同量纲混在一起。 -/
def measure : PitchValue → Coord
  | .absolute (.midi semitones) => semitones
  | .absolute (.ratio ratio) => ratio
  | .offset offset => offset

/-- 只有同一量纲（MIDI 半音、频率比或偏移）才可比较。 -/
def sameDomain : PitchValue → PitchValue → Bool
  | .absolute (.midi _), .absolute (.midi _) => true
  | .absolute (.ratio _), .absolute (.ratio _) => true
  | .offset _, .offset _ => true
  | _, _ => false

end PitchValue

private def collectAbsolute : Points → Option (List (Int × Pitch))
  | [] => some []
  | (offset, .absolute value) :: rest =>
      (collectAbsolute rest).map fun tail => (offset, value) :: tail
  | _ => none

private def collectOffsets : Points → Option (List (Int × Coord))
  | [] => some []
  | (offset, .offset value) :: rest =>
      (collectOffsets rest).map fun tail => (offset, value) :: tail
  | _ => none

/-- 点列移植的类型标签即通道字符串，与 `PinChannel` 一致。 -/
abbrev PointKind := PinChannel

namespace PointKind

def absolutePitch : PointKind := "pitch"
def pitchOffset : PointKind := "pitch_offset"
def channel (kind : PointKind) : PinChannel := kind

/-- 点列通道的载荷编解码器：新增可移植点列通道只需注册一个 `Codec`。 -/
structure Codec where
  channel : PinChannel
  decode : PinPayload → Option Points
  encode : Points → Option PinPayload

def absoluteCodec : Codec where
  channel := .pitch
  decode := fun p =>
    match p with
    | .scorePitchV2 pts => some (pts.map fun (o, v) => (o, .absolute v))
    | _ => none
  encode := fun points => (collectAbsolute points).map .scorePitchV2

def offsetCodec : Codec where
  channel := .pitchOffset
  decode := fun p =>
    match p with
    | .pitchOffsetV2 pts => some (pts.map fun (o, v) => (o, .offset v))
    | _ => none
  encode := fun points => (collectOffsets points).map .pitchOffsetV2

def defaultCodecs : List Codec := [absoluteCodec, offsetCodec]

def lookupCodec (codecs : List Codec) (channel : PinChannel) : Option Codec :=
  codecs.find? (fun c => c.channel == channel)

/-- 将带量纲的点列经注册 codec 编码回 payload；通道未注册或量纲不匹配返回 `none`。 -/
def encode? (kind : PointKind) (points : Points)
    (codecs : List Codec := defaultCodecs) : Option PinPayload :=
  match lookupCodec codecs kind with
  | some codec => codec.encode points
  | none => none

end PointKind

structure Slice where
  kind : PointKind
  points : Points
  deriving Repr, DecidableEq

structure Address where
  node : NodeId
  track : TrackId
  patch : PatchId
  deriving Repr, DecidableEq

structure Tag where
  name : String
  annotation : String
  source : Address
  snapshot : SvsWorkspace
  deriving Repr, DecidableEq

inductive Mode where
  | replace
  | merge (tolerance : Coord := 0)
  deriving Repr, DecidableEq

structure Request where
  tag : String
  cursor : NodeId
  track : TrackId
  note : ElemId
  fresh : PatchId
  mode : Mode := .merge 0
  deriving Repr, DecidableEq

structure Origin where
  source : Address
  target : Address
  previous : Option Address
  request : Request
  deriving Repr, DecidableEq

structure Fragment where
  track : TrackId
  notes : List ElemId
  channels : Option (List PinChannel) := none
  deriving Repr, DecidableEq

structure FragmentRef where
  node : NodeId
  fragment : Fragment
  deriving Repr, DecidableEq

structure Session where
  history : SvsHistory
  tags : List Tag := []
  origins : List Origin := []
  archive : Editing.OperationArchive SvsWorkspace SvsCommand := {}
  annotations : List (NodeId × Editing.Annotation NodeId) := []
  fragmentNotes : List (FragmentRef × Editing.Annotation FragmentRef) := []
  deriving Repr, DecidableEq

inductive Error where
  | duplicateTag (name : String)
  | unknownTag (name : String)
  | history (reason : HistoryError WorkspaceError)
  | workspace (reason : WorkspaceError)
  | pin (reason : LifecycleError)
  | unsupported (id : PatchId)
  | staleBase (id : PatchId)
  | ambiguousTarget
  | invalidPoints
  | invalidTolerance
  | conflict (offset : Int)
  | notAtTip
  | shortHistory
  | incompatibleGrid
  | correspondenceUnavailable (note : ElemId)
  | correspondenceMismatch (note : ElemId)
  | duplicateSegment (index : Nat)
  | noParent (node : NodeId)
  | missingObservation (node : NodeId)
  | incomparable
  | emptySelection
  deriving Repr, DecidableEq

def replay : SvsWorkspace → SvsCommand → Except WorkspaceError (SvsWorkspace × SvsCommand) :=
  Command.executeReplay defaultPatchIdMinter

def revisit (session : Session) (node : NodeId) : Except Error SvsWorkspace :=
  (session.archive.revisit replay session.history node).mapError Error.history

def referenceCandidates (session : Session) (recentFirst : List NodeId) : List NodeId :=
  Editing.referenceCandidates recentFirst fun node => (revisit session node).toOption.isSome

def annotationStatus (session : Session) (annotation : Editing.Annotation NodeId) : Editing.SourceStatus NodeId :=
  annotation.status fun node => (revisit session node).toOption.isSome

def annotationsAt (session : Session) (subject : NodeId) : List (Editing.Annotation NodeId) :=
  session.annotations.filterMap fun (node, annotation) => if node == subject then some annotation else none

def annotate (session : Session) (subject : NodeId) (annotation : Editing.Annotation NodeId) :
    Except Error Session := do
  let _ ← revisit session subject
  return { session with annotations := (subject, annotation) :: session.annotations }

def operationsNamed (session : Session) (label : String) : List NodeId :=
  session.archive.named label

def remember (session : Session) (source : Address) (name annotation : String) :
    Except Error Session := do
  if session.tags.any (·.name == name) then throw (.duplicateTag name)
  let snapshot ← revisit session source.node
  let track ← (Workspace.fetchTrack snapshot source.track).mapError Error.workspace
  if (findAlivePatch track.patches source.patch).isNone then throw (.pin (.patchNotAlive source.patch))
  return { session with tags := ⟨name, annotation, source, snapshot⟩ :: session.tags }

def locate (session : Session) (name : String) : Except Error Tag :=
  match session.tags.find? (·.name == name) with
  | some tag => .ok tag
  | none => .error (.unknownTag name)

def trace (session : Session) (target : Address) : Option Origin :=
  session.origins.find? (·.target == target)

def uses (session : Session) (source : Address) : List Origin :=
  session.origins.filter fun edge => edge.source == source || edge.previous == some source

private def advance (session : Session) (next : SvsHistory) (command : SvsCommand)
    (label : Option String) : Session :=
  { session with history := next, archive := session.archive.record session.history next command label }

def edit (session : Session) (command : SvsCommand) (pin : Option NodeId := none)
    (label : Option String := none) : Except Error Session := do
  let next ← (History.run replay session.history command pin label).mapError Error.history
  return advance session next command label

def lineage (session : Session) (observed : Address) : List Origin :=
  let rec follow (address : Address) : List Origin → List Origin
    | [] => []
    | edge :: rest =>
      if edge.target.track == address.track && edge.target.patch == address.patch &&
          session.archive.descendsFrom session.history edge.target.node address.node then
        edge :: follow edge.source rest
      else follow address rest
  follow observed session.origins

inductive Fact where
  | input (track : TrackId) (note : ElemId) (digest : String)
  | seed (stage : String) (value : Nat)
  | intervention (address : Address)
  | output (track : TrackId) (note : ElemId) (channel : PinChannel)
  deriving Repr, DecidableEq

structure Generation where
  graph : Generic.DependencyGraph
  fact : Fin graph.size → Fact

def Generation.inputs (run : Generation) (node : Fin run.graph.size) : List Fact :=
  (Generic.upstream run.graph node).map run.fact

def Generation.impact (run : Generation) (node : Fin run.graph.size) : List Fact :=
  (Generic.downstream run.graph node).map run.fact

structure FactReader where
  input : SvsWorkspace → TrackId → ElemId → Option String := fun _ _ _ => none
  seed : NodeId → String → Option Nat := fun _ _ => none

abbrev FactOrigin := Editing.OperationArchive.Origin

def factOrigin (session : Session) (reader : FactReader) (fact : Fact) : FactOrigin :=
  let cursor := session.history.cursor
  let resolve := fun (probe : NodeId → SvsWorkspace → Option Bool) =>
    session.archive.origin replay session.history probe cursor
  match fact with
  | .input track note digest => resolve fun _ workspace =>
      (reader.input workspace track note).map (· == digest)
  | .seed stage value => resolve fun node _ => (reader.seed node stage).map (· == value)
  | .output .. => .derived
  | .intervention address =>
    if !session.archive.descendsFrom session.history address.node cursor then .mismatch else
    let lookup := fun (workspace : SvsWorkspace) =>
      (Workspace.fetchTrack workspace address.track).toOption.bind fun track =>
        findAlivePatch track.patches address.patch
    match revisit session address.node with
    | .error _ => .unavailable
    | .ok observed => match lookup observed with
      | none => .mismatch
      | some patch => resolve fun _ workspace => some (lookup workspace == some patch)

def Generation.inputOrigins (run : Generation) (node : Fin run.graph.size)
    (session : Session) (reader : FactReader := {}) : List (Fact × FactOrigin) :=
  (run.inputs node).map fun fact => (fact, factOrigin session reader fact)

def Fragment.selects (fragment : Fragment) : Fact → Bool
  | .output track note channel => track == fragment.track && fragment.notes.contains note &&
      (fragment.channels.all fun channels => channels.contains channel)
  | _ => false

namespace Generation

def fragmentOutputs (run : Generation) (fragment : Fragment) : List (Fin run.graph.size) :=
  (List.finRange run.graph.size).filter fun node => fragment.selects (run.fact node)

def fragmentInputs (run : Generation) (fragment : Fragment) (session : Session)
    (reader : FactReader := {}) : List (Fin run.graph.size × Fact × FactOrigin) :=
  let outputs := run.fragmentOutputs fragment
  let closure := outputs.flatMap (Generic.upstream run.graph)
  ((List.finRange run.graph.size).filter closure.contains).map fun node =>
    (node, run.fact node, factOrigin session reader (run.fact node))

def operationImpact (run : Generation) (session : Session) (operation : NodeId)
    (reader : FactReader := {}) : List (Fin run.graph.size) :=
  let nodes := List.finRange run.graph.size
  let sources := nodes.filter fun node => factOrigin session reader (run.fact node) == .changedAt operation
  let closure := sources.flatMap (Generic.downstream run.graph)
  nodes.filter closure.contains

end Generation

def validate {Value : Type} (note : PinNote) (points : List (Int × Value)) : Except Error Unit := do
  let offsets := points.map Prod.fst
  if offsets.isEmpty || !decide (offsets.Pairwise (· < ·)) then throw .invalidPoints
  (checkPitchOffsets note.id ((note.endTick : Int) - note.startTick) offsets).mapError Error.pin

def extract (digest : PinBase → String) (track : SvsTrack) (patch : SvsPatch)
    (codecs : List PointKind.Codec := PointKind.defaultCodecs)
    (channels : List SvsCurveSpec := defaultCurveChannels) :
    Except Error Slice := do
  let some codec := PointKind.lookupCodec codecs patch.channel | throw (.unsupported patch.pid)
  let some points := codec.decode patch.payload | throw (.unsupported patch.pid)
  let segment : Slice := { kind := patch.channel, points := points }
  let .ordinal anchor := patch.anchor | throw (.unsupported patch.pid)
  if anchor.refs != [patch.noteId] || patch.trackId != track.id || patch.pinChannel? != some segment.kind.channel ||
      !patch.alignedIn track.space || !patch.semanticsImplemented track.extras then
    throw (.unsupported patch.pid)
  let some note := findNote track.notes patch.noteId | throw (.pin (.unknownNote patch.noteId))
  let support ← (inspectSupport digest track.id track.notes none none patch channels).mapError Error.pin
  if support.decision != .accepted then
    throw (.staleBase patch.pid)
  validate note segment.points
  return segment

def slice (digest : PinBase → String) (tag : Tag)
    (codecs : List PointKind.Codec := PointKind.defaultCodecs)
    (channels : List SvsCurveSpec := defaultCurveChannels) : Except Error Slice := do
  let track ← (Workspace.fetchTrack tag.snapshot tag.source.track).mapError Error.workspace
  let some patch := findAlivePatch track.patches tag.source.patch
    | throw (.pin (.patchNotAlive tag.source.patch))
  extract digest track patch codecs channels

def accepts (tolerance reference observed : Coord) : Bool :=
  decide (reference ≤ observed + tolerance ∧ observed ≤ reference + tolerance)

namespace PitchValue

/-- 在值自身的坐标域内比较容差；跨量纲（MIDI/ratio/offset）直接判否。 -/
def accepts (tolerance : Coord) (reference observed : PitchValue) : Bool :=
  if sameDomain reference observed then
    PinTransfer.accepts tolerance (measure reference) (measure observed)
  else false

def delta? (before after : PitchValue) : Option Coord :=
  if sameDomain before after then some (measure after - measure before) else none

end PitchValue

inductive Acceptance where
  | exact
  | within (tolerance : Coord)
  deriving Repr, DecidableEq

def matchesFeature (policy : Acceptance) (reference observed : Slice) : Except Error Bool := do
  let tolerance := match policy with
    | .exact => 0
    | .within value => value
  if tolerance < 0 then throw .invalidTolerance
  let offsets := reference.points.map Prod.fst
  if offsets.isEmpty || !decide (offsets.Pairwise (· < ·)) then throw .invalidPoints
  return reference.kind == observed.kind && offsets == observed.points.map Prod.fst &&
    (reference.points.zip observed.points).all fun (before, after) =>
      PitchValue.accepts tolerance before.2 after.2

def compose {Value : Type} (mode : Mode) (source target : List Value)
    (key : Value → Int) (measure : Value → Coord)
    (compatible : Value → Value → Bool := fun _ _ => true) : Except Error (List Value) := do
  match mode with
  | .replace => return source
  | .merge tolerance =>
    if tolerance < 0 then throw .invalidTolerance
    let existing := fun value => target.find? (fun item => key item == key value)
    let conflicts := fun value => (existing value).any fun old =>
      !compatible value old || !accepts tolerance (measure value) (measure old)
    if let some value := source.find? conflicts then throw (.conflict (key value))
    let additions := source.filter fun value => (existing value).isNone
    return (target ++ additions).mergeSort (fun left right => key left ≤ key right)

structure Prepared where
  replacement : SvsPatch
  source : Address
  previous : Option Address

structure Pronunciation where
  dictionary : String
  phonemes : List String

abbrev Probe := SvsWorkspace → TrackId → ElemId → Option Pronunciation

private def durationValues (digest : PinBase → String) (track : SvsTrack) (patch : SvsPatch)
    (facts : Pronunciation) : Except Error (List SegmentDuration) := do
  let .phonemeDurationV2 values := patch.payload | throw (.unsupported patch.pid)
  let .ordinal anchor := patch.anchor | throw (.unsupported patch.pid)
  if anchor.refs != [patch.noteId] || patch.trackId != track.id || patch.pinChannel? != some .duration ||
      !patch.alignedIn track.space || !patch.semanticsImplemented track.extras then throw (.unsupported patch.pid)
  let support ← (inspectSupport digest track.id track.notes none (some facts.dictionary) patch).mapError Error.pin
  if support.decision != .accepted then throw (.staleBase patch.pid)
  (expressible track.notes (fun _ => some facts.phonemes) patch.noteId patch.payload).mapError Error.pin
  if values.isEmpty then throw .invalidPoints
  let mut seen : List Nat := []
  for value in values do
    if seen.contains value.segment.index then throw (.duplicateSegment value.segment.index)
    seen := value.segment.index :: seen
  return values

private def readTarget {Value : Type} (track : SvsTrack) (request : Request) (channel : PinChannel)
    (readValues : SvsPatch → Except Error (List Value)) : Except Error (Option Address × List Value) := do
  match track.patches.filter (fun patch => patch.noteId == request.note && patch.pinChannel? == some channel) with
  | [] => return (none, [])
  | [old] => return (some (Address.mk request.cursor track.id old.pid), ← readValues old)
  | _ => throw .ambiguousTarget

private def prepareReplacement (digest : PinBase → String) (tag : Tag) (request : Request)
    (track : SvsTrack) (previous : Option Address) (dictionary : Option String)
    (channel : PinChannel) (payload : PinPayload) : Except Error Prepared := do
  let descriptor ← (describePayload channel payload).mapError Error.pin
  let base ← (deriveBase track.id track.notes none dictionary request.note descriptor).mapError Error.pin
  let replacement := EditPatch.mkSvs request.fresh track.id request.note channel
    (digest base) payload track.space.version
  if !replacement.semanticsImplemented track.extras then throw (.pin .missingPinSemantics)
  return ⟨replacement, tag.source, previous⟩

private def durationPlan (digest : PinBase → String) (probe : Probe) (tag : Tag) (source : SvsTrack)
    (patch : SvsPatch) (workspace : SvsWorkspace) (request : Request) : Except Error Prepared := do
  let some original := probe tag.snapshot source.id patch.noteId | throw (.correspondenceUnavailable patch.noteId)
  let values ← durationValues digest source patch original
  let track ← (Workspace.fetchTrack workspace request.track).mapError Error.workspace
  let notes := SvsTrack.notes track
  let some membership := findMembership (membershipsOf notes) request.note | throw (.pin (.unknownNote request.note))
  let some current := probe workspace track.id request.note | throw (.correspondenceUnavailable request.note)
  if original.phonemes != current.phonemes then throw (.correspondenceMismatch request.note)
  let (previous, prior) ← readTarget track request .duration fun old => durationValues digest track old current
  let moved := values.map fun value => { value with segment := segmentOf membership value.segment.index }
  let combined ← compose request.mode moved prior (fun value => Int.ofNat value.segment.index) (·.durationTick)
  let payload := PinPayload.phonemeDurationV2 (match request.mode with
    | .replace => combined.mergeSort fun left right => left.segment.index ≤ right.segment.index
    | .merge _ => combined)
  prepareReplacement digest tag request track previous (some current.dictionary) .duration payload

def prepare (digest : PinBase → String) (session : Session) (request : Request)
    (probe : Probe := fun _ _ _ => none)
    (codecs : List PointKind.Codec := PointKind.defaultCodecs) :
    Except Error Prepared := do
  let history := session.history
  if request.cursor != history.cursor then throw (.history (.stalePin request.cursor history.cursor))
  if history.cursor != history.seq then throw .notAtTip
  if history.maxEdges < 2 then throw .shortHistory
  let tag ← locate session request.tag
  if tag.snapshot.tpqn != history.present.tpqn then throw .incompatibleGrid
  let source ← (Workspace.fetchTrack tag.snapshot tag.source.track).mapError Error.workspace
  let some patch := findAlivePatch source.patches tag.source.patch | throw (.pin (.patchNotAlive tag.source.patch))
  if let .phonemeDurationV2 _ := patch.payload then
    return ← durationPlan digest probe tag source patch history.present request
  let segment ← extract digest source patch codecs
  let channel := segment.kind.channel
  let track ← (Workspace.fetchTrack history.present request.track).mapError Error.workspace
  let some note := findNote (SvsTrack.notes track) request.note | throw (.pin (.unknownNote request.note))
  let (previous, prior) ← readTarget track request channel fun old => do
    return (← extract digest track old codecs).points
  let merged ← compose request.mode segment.points prior Prod.fst
    (fun value => PitchValue.measure value.2)
    (fun left right => PitchValue.sameDomain left.2 right.2)
  validate note merged
  let some payload := segment.kind.encode? merged codecs | throw .invalidPoints
  prepareReplacement digest tag request track previous none channel payload

structure Comparison (Value : Type) where
  before : Value
  after : Value
  deriving Repr, DecidableEq

def compareStates {Value : Type} (session : Session) (left right : NodeId)
    (observe : SvsWorkspace → Value) : Except Error (Comparison Value) := do
  let before ← revisit session left
  let after ← revisit session right
  return ⟨observe before, observe after⟩

def compareOperation {Value : Type} (session : Session) (node : NodeId)
    (observe : SvsWorkspace → Value) : Except Error (Comparison Value) := do
  let _ ← revisit session node
  let some parent := session.archive.parentOf session.history node | throw (.noParent node)
  compareStates session parent node observe

def resolveFragment (session : Session) (ref : FragmentRef) : Except Error SvsWorkspace := do
  let workspace ← revisit session ref.node
  let fragment := ref.fragment
  if fragment.notes.isEmpty || fragment.channels == some [] then throw .emptySelection
  let track ← (Workspace.fetchTrack workspace fragment.track).mapError Error.workspace
  for note in fragment.notes do
    if (findNote (SvsTrack.notes track) note).isNone then throw (.pin (.unknownNote note))
  return workspace

def compareObservations (session : Session) (left right : FragmentRef)
    (observe : FragmentRef → SvsWorkspace → Option Slice) : Except Error (List (Int × Coord)) := do
  let first ← resolveFragment session left
  let second ← resolveFragment session right
  let some before := observe left first | throw (.missingObservation left.node)
  let some after := observe right second | throw (.missingObservation right.node)
  let offsets := before.points.map Prod.fst
  if before.kind != after.kind || offsets != after.points.map Prod.fst || offsets.isEmpty ||
      !decide (offsets.Pairwise (· < ·)) then throw .incomparable
  let deltas := before.points.zipWith (fun old new =>
    (old.1, PitchValue.delta? old.2 new.2)) after.points
  deltas.mapM fun (offset, delta) =>
    match delta with
    | some value => pure (offset, value)
    | none => throw .incomparable

def citeFragment (session : Session) (subject : FragmentRef) (note : Editing.Annotation FragmentRef) :
    Except Error Session := do
  let _ ← resolveFragment session subject
  return { session with fragmentNotes := (subject, note) :: session.fragmentNotes }

def citationsAt (session : Session) (subject : FragmentRef) :
    List (Editing.Annotation FragmentRef × Editing.SourceStatus FragmentRef) :=
  session.fragmentNotes.filterMap fun (ref, note) => if ref == subject then
    some (note, note.status fun source => (resolveFragment session source).toOption.isSome) else none

def prepareMany (digest : PinBase → String) (session : Session) (requests : List Request)
    (probe : Probe := fun _ _ _ => none) : Except Error (SvsCommand × List (Prepared × Request)) := do
  if requests.isEmpty then throw .emptySelection
  let mut slots := []
  let mut discards := []
  let mut patches := []
  let mut origins := []
  for request in requests do
    let plan ← prepare digest session request probe
    let patch := plan.replacement
    let slot := (request.track, request.note, patch.pinChannel?)
    if slots.contains slot then throw .ambiguousTarget
    slots := slot :: slots
    if let some old := plan.previous then
      discards := (old.track, old.patch, "pin_transfer") :: discards
    patches := patch :: patches
    origins := (plan, request) :: origins
  let command : SvsCommand := .repatchPatches discards.reverse patches.reverse "PinTransfer"
  return (command, origins.reverse)

def transplantMany (digest : PinBase → String) (session : Session) (requests : List Request)
    (probe : Probe := fun _ _ _ => none) : Except Error Session := do
  let (command, origins) ← prepareMany digest session requests probe
  let next ← edit session command (some session.history.cursor) (some "pin_transfer")
  let edges := origins.map fun (plan, request) =>
    Origin.mk plan.source ⟨next.history.cursor, request.track, request.fresh⟩ plan.previous request
  return { next with origins := edges ++ session.origins }

def transplant (digest : PinBase → String) (session : Session) (request : Request)
    (probe : Probe := fun _ _ _ => none) : Except Error Session :=
  transplantMany digest session [request] probe

end NeumeCore.PinTransfer
