import NeumeCore.SVS.PinLifecycle
import NeumeCore.Generic.DependencyGraph

set_option autoImplicit false

namespace NeumeCore.PinTransfer

open PinLifecycle

abbrev Points := List (Int × Coord)

inductive PointKind where
  | absolutePitch
  | pitchOffset
  deriving Repr, DecidableEq

def PointKind.channel : PointKind → PinChannel
  | .absolutePitch => .pitch
  | .pitchOffset => .pitchOffset

def PointKind.encode : PointKind → Points → PinPayload
  | .absolutePitch => .scorePitchV2
  | .pitchOffset => .pitchOffsetV2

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

structure Session where
  history : SvsHistory
  tags : List Tag := []
  origins : List Origin := []
  parents : List (NodeId × NodeId) := []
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
  deriving Repr, DecidableEq

def replay : SvsWorkspace → SvsCommand → Except WorkspaceError (SvsWorkspace × SvsCommand) :=
  Command.executeReplay defaultPatchIdMinter

def remember (session : Session) (source : Address) (name annotation : String) :
    Except Error Session := do
  if session.tags.any (·.name == name) then throw (.duplicateTag name)
  let snapshot ← (History.stateAt replay session.history source.node).mapError Error.history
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

private def advance (session : Session) (next : SvsHistory) : Session :=
  { session with history := next, parents := (next.cursor, session.history.cursor) :: session.parents }

def edit (session : Session) (command : SvsCommand) (pin : Option NodeId := none)
    (label : Option String := none) : Except Error Session := do
  let next ← (History.run replay session.history command pin label).mapError Error.history
  return advance session next

private def descendsFrom (session : Session) (ancestor node : NodeId) : Bool :=
  if node == ancestor then true else
  match session.parents.lookup node <|> ((History.lookupNode session.history.nodes node).bind (·.parent)) with
  | none => false
  | some parent => if _earlier : parent < node then descendsFrom session ancestor parent else false
termination_by node

def lineage (session : Session) (observed : Address) : List Origin :=
  let rec follow (address : Address) : List Origin → List Origin
    | [] => []
    | edge :: rest =>
      if edge.target.track == address.track && edge.target.patch == address.patch &&
          descendsFrom session edge.target.node address.node then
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

def validate (note : PinNote) (points : Points) : Except Error Unit := do
  let offsets := points.map Prod.fst
  if offsets.isEmpty || !decide (offsets.Pairwise (· < ·)) then throw .invalidPoints
  (checkPitchOffsets note.id ((note.endTick : Int) - note.startTick) offsets).mapError Error.pin

def extract (digest : PinBase → String) (track : SvsTrack) (patch : SvsPatch) :
    Except Error Slice := do
  let segment : Slice ← match patch.payload with
    | .scorePitchV2 points => pure ⟨.absolutePitch, points⟩
    | .pitchOffsetV2 points => pure ⟨.pitchOffset, points⟩
    | _ => throw (.unsupported patch.pid)
  let .ordinal anchor := patch.anchor | throw (.unsupported patch.pid)
  if anchor.refs != [patch.noteId] || patch.trackId != track.id || patch.pinChannel? != some segment.kind.channel ||
      !patch.alignedIn track.space || !patch.semanticsImplemented track.extras then
    throw (.unsupported patch.pid)
  let some note := findNote track.notes patch.noteId | throw (.pin (.unknownNote patch.noteId))
  let support ← (inspectSupport digest track.id track.notes none none patch).mapError Error.pin
  if support.decision != .accepted then
    throw (.staleBase patch.pid)
  validate note segment.points
  return segment

def slice (digest : PinBase → String) (tag : Tag) : Except Error Slice := do
  let track ← (Workspace.fetchTrack tag.snapshot tag.source.track).mapError Error.workspace
  let some patch := findAlivePatch track.patches tag.source.patch
    | throw (.pin (.patchNotAlive tag.source.patch))
  extract digest track patch

def accepts (tolerance reference observed : Coord) : Bool :=
  decide (reference ≤ observed + tolerance ∧ observed ≤ reference + tolerance)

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
    (reference.points.zip observed.points).all fun (before, after) => accepts tolerance before.2 after.2

private def compose (mode : Mode) (source target : Points) : Except Error Points := do
  match mode with
  | .replace => return source
  | .merge tolerance =>
    if tolerance < 0 then throw .invalidTolerance
    let mut merged := target
    for (offset, value) in source do
      match target.lookup offset with
      | some existing =>
        if !accepts tolerance value existing then throw (.conflict offset)
      | none => merged := (offset, value) :: merged
    return merged.mergeSort (fun left right => left.1 ≤ right.1)

structure Prepared where
  command : SvsCommand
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

private def durationPlan (digest : PinBase → String) (probe : Probe) (tag : Tag) (source : SvsTrack)
    (patch : SvsPatch) (workspace : SvsWorkspace) (request : Request) : Except Error Prepared := do
  let some original := probe tag.snapshot source.id patch.noteId | throw (.correspondenceUnavailable patch.noteId)
  let values ← durationValues digest source patch original
  let track ← (Workspace.fetchTrack workspace request.track).mapError Error.workspace
  let notes := SvsTrack.notes track
  let some membership := findMembership (membershipsOf notes) request.note | throw (.pin (.unknownNote request.note))
  let some current := probe workspace track.id request.note | throw (.correspondenceUnavailable request.note)
  if original.phonemes != current.phonemes then throw (.correspondenceMismatch request.note)
  let existing := track.patches.filter fun item => item.noteId == request.note && item.pinChannel? == some .duration
  let (previous, prior) ← match existing with
    | [] => pure (none, [])
    | [old] => do
      let prior ← durationValues digest track old current
      pure (some (Address.mk request.cursor track.id old.pid), prior)
    | _ => throw .ambiguousTarget
  let moved := values.map fun value => { value with segment := segmentOf membership value.segment.index }
  let mut combined := moved
  if let .merge tolerance := request.mode then
    if tolerance < 0 then throw .invalidTolerance
    combined := prior
    for value in moved do
      match prior.find? (fun item => item.segment.index == value.segment.index) with
      | none => combined := value :: combined
      | some old =>
        if !accepts tolerance old.durationTick value.durationTick then throw (.conflict value.segment.index)
  let payload := PinPayload.phonemeDurationV2 (combined.mergeSort fun left right => left.segment.index ≤ right.segment.index)
  let base ← (deriveBase track.id notes none (some current.dictionary) request.note (describe .phonemeDurationV2)).mapError Error.pin
  let replacement := EditPatch.mkSvs request.fresh track.id request.note .duration (digest base) payload track.space.version
  if !replacement.semanticsImplemented track.extras then throw (.pin .missingPinSemantics)
  let discards := previous.toList.map fun address => (address.track, address.patch, "pin_transfer")
  return ⟨.repatchPatches discards [replacement] "PinTransfer", tag.source, previous⟩

def prepare (digest : PinBase → String) (session : Session) (request : Request)
    (probe : Probe := fun _ _ _ => none) :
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
  let segment ← extract digest source patch
  let channel := segment.kind.channel
  let track ← (Workspace.fetchTrack history.present request.track).mapError Error.workspace
  let some note := findNote (SvsTrack.notes track) request.note | throw (.pin (.unknownNote request.note))
  let existing := track.patches.filter fun patch =>
    patch.noteId == request.note && patch.pinChannel? == some channel
  let (previous, prior) ← match existing with
    | [] => pure (none, [])
    | [old] => do
      let prior ← extract digest track old
      pure (some (Address.mk request.cursor request.track old.pid), prior.points)
    | _ => throw .ambiguousTarget
  let merged ← compose request.mode segment.points prior
  validate note merged
  let payload := segment.kind.encode merged
  let descriptor ← (describePayload channel payload).mapError Error.pin
  let base ← (deriveBase request.track (SvsTrack.notes track) none none note.id descriptor).mapError Error.pin
  let replacement := EditPatch.mkSvs request.fresh request.track note.id channel
    (digest base) payload track.space.version
  if !replacement.semanticsImplemented track.extras then throw (.pin .missingPinSemantics)
  let discards := previous.toList.map fun address => (address.track, address.patch, "pin_transfer")
  return ⟨.repatchPatches discards [replacement] "PinTransfer", tag.source, previous⟩

def transplant (digest : PinBase → String) (session : Session) (request : Request)
    (probe : Probe := fun _ _ _ => none) :
    Except Error Session := do
  let plan ← prepare digest session request probe
  let next ← (History.run replay session.history plan.command (some request.cursor)
    (some "pin_transfer")).mapError Error.history
  let edge : Origin := ⟨plan.source, ⟨next.cursor, request.track, request.fresh⟩, plan.previous, request⟩
  return { advance session next with origins := edge :: session.origins }

end NeumeCore.PinTransfer
