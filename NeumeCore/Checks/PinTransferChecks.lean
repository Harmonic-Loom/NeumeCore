import NeumeCore.SVS.PinTransferLaws
import NeumeCore.Generic.DependencyGraphLaws
import NeumeCore.Checks.Support

set_option autoImplicit false
-- 71 条长场景集中在同一个 `run` 里：LCNF 化简与个别 `isDefEq` 需要高于默认的递归深度/心跳预算。
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

namespace NeumeCore.PinTransferChecks

open PinTransfer PinLifecycle
open NeumeCore.CheckSupport

private def check (name : String) (passed : Bool) : IO Unit :=
  NeumeCore.CheckSupport.checkBool name passed

private def requireOk {Failure Value : Type} [Repr Failure] : Except Failure Value → IO Value
  | .ok value => pure value
  | .error reason => throw (IO.userError (reprStr reason))

private def failed {Value : Type} (result : Except Error Value) (expected : Error) : Bool :=
  match result with
  | .error reason => reason == expected
  | .ok _ => false

private def digest : PinBase → String
  | .scoreRegionV1 base => s!"{base.trackId}/{base.noteId}"
  | _ => "unsupported"

private def insert (name : String) (start stop : Nat) (after : Option ElemId) : TrackBatch PinNote PinPayload :=
  let note : PinNote := ⟨name, start, stop, .midi 60, none, none, false⟩
  ("lead", [.insert name after],
    { elements := [(name, .upsert (.content note))]
      spanSnapshot := [(name, .upsert ((start : Coord), (stop : Coord)))] })

private abbrev graph : Generic.DependencyGraph where
  size := 4
  parents node := if node.val = 2 then [0, 1] else []
  earlier node parent member := by
    split at member
    · simp at member
      rcases member with equal | equal <;> subst parent <;> simp_all
    · simp at member

private abbrev rendering : Generic.DependencyGraph where
  size := 6
  parents node := if node.val = 3 then [0, 1] else if node.val = 4 then [3, 2] else []
  earlier node parent member := by
    split at member
    · simp at member
      rcases member with equal | equal <;> subst parent <;> simp_all
    · split at member
      · simp at member
        rcases member with equal | equal <;> subst parent <;> simp_all <;> decide
      · simp at member

private def regenerate (run : Generation) (pin : Slice) (node : Fin run.graph.size) : Slice :=
  let shift := Generic.evaluate run.graph run.fact (fun _ fact (parents : List Coord) =>
    match fact with
    | .seed _ value => (value : Coord) / 2
    | .input _ _ _ => 0
    | .intervention _ => 0
    | .output _ _ _ => parents.sum) node
  let shiftValue : PitchValue → PitchValue
    | .absolute (.midi semitones) => .absolute (.midi (semitones + shift))
    | .absolute (.ratio ratio) => .absolute (.ratio (ratio + shift))
    | .offset offset => .offset (offset + shift)
  { pin with points := pin.points.map fun (offset, value) => (offset, shiftValue value) }

/-- 本套件只从绝对 pitch 的 slice 取回原始 payload 点列。 -/
private def rawPitchPoints (points : Points) : List (Int × Pitch) :=
  points.filterMap fun (offset, value) =>
    match value with
    | .absolute pitch => some (offset, pitch)
    | .offset _ => none

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）：
`digest`（及其变体）、`replay`、probe、观察器与 `FactReader` 都以名字登记。 -/
def fixtures : List String :=
  [ "digest", "digest:other", "digest:signature", "digest:wrong"
  , "defaultPatchIdMinter", "replay"
  , "probe:none", "probe:same", "probe:changedPhone"
  , "observe:compareNames", "observe:id"
  , "observe:pt63", "observe:none", "observe:pt64"
  , "reader:reader", "reader:empty", "reader:gap" ]

/-- 以名字选回 digest 回调（`signature` 即 `reprStr`，耗时测试用）。 -/
private def dg (name : String) : PinBase → String :=
  match name with
  | "digest" => digest
  | "other" => fun _ => "other"
  | "wrong" => fun _ => "wrong"
  | "signature" => fun base => reprStr base
  | _ => fun _ => "unsupported"

private def probeOf (name : String) : Probe :=
  match name with
  | "same" => fun _ _ _ => some ⟨"dict", ["k", "a"]⟩
  | "changedPhone" => fun _ _ note =>
      some ⟨"dict", [if note == "a" then "k" else "s", "a"]⟩
  | _ => fun _ _ _ => none

private def transplantStep (d p : String) (s : Session) (req : Request) :
    IO (Except Error Session) :=
  step "NeumeCore.PinTransfer.transplant" (d, p, s, req)
    (fun (d, p, s, req) => transplant (dg d) s req (probeOf p))

private def transplantManyStep (d p : String) (s : Session) (reqs : List Request) :
    IO (Except Error Session) :=
  step "NeumeCore.PinTransfer.transplantMany" (d, p, s, reqs)
    (fun (d, p, s, reqs) => transplantMany (dg d) s reqs (probeOf p))

private def rememberStep (s : Session) (a : Address) (name ann : String) :
    IO (Except Error Session) :=
  step "NeumeCore.PinTransfer.remember" (s, a, name, ann)
    (fun (s, a, name, ann) => remember s a name ann)

private def locateStep (s : Session) (name : String) : IO (Except Error Tag) :=
  step "NeumeCore.PinTransfer.locate" (s, name) (fun (s, name) => locate s name)

private def revisitStep (s : Session) (node : NodeId) : IO (Except Error SvsWorkspace) :=
  step "NeumeCore.PinTransfer.revisit" (s, node) (fun (s, node) => revisit s node)

private def traceStep (s : Session) (a : Address) : IO (Option Origin) :=
  step "NeumeCore.PinTransfer.trace" (s, a) (fun (s, a) => trace s a)

private def usesStep (s : Session) (a : Address) : IO (List Origin) :=
  step "NeumeCore.PinTransfer.uses" (s, a) (fun (s, a) => uses s a)

private def lineageStep (s : Session) (a : Address) : IO (List Origin) :=
  step "NeumeCore.PinTransfer.lineage" (s, a) (fun (s, a) => lineage s a)

private def sliceStep (d : String) (t : Tag) : IO (Except Error Slice) :=
  step "NeumeCore.PinTransfer.slice" (d, t) (fun (d, t) => slice (dg d) t)

private def annotateStep (s : Session) (subject : NodeId)
    (a : Editing.Annotation NodeId) : IO (Except Error Session) :=
  step "NeumeCore.PinTransfer.annotate" (s, subject, a)
    (fun (s, subject, a) => annotate s subject a)

private def annotationsAtStep (s : Session) (subject : NodeId) :
    IO (List (Editing.Annotation NodeId)) :=
  step "NeumeCore.PinTransfer.annotationsAt" (s, subject)
    (fun (s, subject) => annotationsAt s subject)

private def annotationStatusStep (s : Session) (a : Editing.Annotation NodeId) :
    IO (Editing.SourceStatus NodeId) :=
  step "NeumeCore.PinTransfer.annotationStatus" (s, a)
    (fun (s, a) => annotationStatus s a)

private def operationsNamedStep (s : Session) (label : String) : IO (List NodeId) :=
  step "NeumeCore.PinTransfer.operationsNamed" (s, label)
    (fun (s, label) => operationsNamed s label)

private def citeFragmentStep (s : Session) (subject : FragmentRef)
    (a : Editing.Annotation FragmentRef) : IO (Except Error Session) :=
  step "NeumeCore.PinTransfer.citeFragment" (s, subject, a)
    (fun (s, subject, a) => citeFragment s subject a)

private def citationsAtStep (s : Session) (subject : FragmentRef) :
    IO (List (Editing.Annotation FragmentRef × Editing.SourceStatus FragmentRef)) :=
  step "NeumeCore.PinTransfer.citationsAt" (s, subject)
    (fun (s, subject) => citationsAt s subject)

private def histRunStep (h : SvsHistory) (cmd : SvsCommand) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.run" (h, cmd) (fun (h, cmd) => History.run replay h cmd)

private def histUndoStep (h : SvsHistory) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.undo" h (fun h => History.undo replay h)

private def histRedoStep (h : SvsHistory) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.redo" h (fun h => History.redo replay h)

private def editStep (s : Session) (cmd : SvsCommand) (pin : Option NodeId)
    (label : Option String) : IO (Except Error Session) :=
  step "NeumeCore.PinTransfer.edit" (s, cmd, pin, label)
    (fun (s, cmd, pin, label) => edit s cmd pin label)

private def fetchTrackStep (ws : SvsWorkspace) (tid : TrackId) :
    IO (Except WorkspaceError SvsTrack) :=
  step "NeumeCore.Workspace.fetchTrack" (ws, tid)
    (fun (ws, tid) => Workspace.fetchTrack ws tid)

private def upstreamStep (g : String) (n : Nat) : IO (List Nat) :=
  step "NeumeCore.Generic.upstream" (g, n)
    (fun (g, n) =>
      match g with
      | "graph" => (Generic.upstream graph (Fin.ofNat graph.size n)).map Fin.val
      | "rendering" => (Generic.upstream rendering (Fin.ofNat rendering.size n)).map Fin.val
      | _ => [])

private def downstreamStep (g : String) (n : Nat) : IO (List Nat) :=
  step "NeumeCore.Generic.downstream" (g, n)
    (fun (g, n) =>
      match g with
      | "graph" => (Generic.downstream graph (Fin.ofNat graph.size n)).map Fin.val
      | "rendering" => (Generic.downstream rendering (Fin.ofNat rendering.size n)).map Fin.val
      | _ => [])

def run : IO Unit := do
  let base : SvsWorkspace := Workspace.empty "project" () {}
  let added ← requireOk (Workspace.addTrack base { id := "lead", kind := .vocal, metadata := (), extras := {} })
  let score ← requireOk (Workspace.applyBatches added added.editVersion
    [insert "a" 0 480 none, insert "b" 480 960 (some "a"), insert "short" 960 970 (some "b")])
  let track ← requireOk (Workspace.fetchTrack score "lead")
  let pitch := fun id note points => EditPatch.mkSvs id "lead" note .pitch s!"lead/{note}"
    (.scorePitchV2 points) track.space.version
  let source := pitch "src" "a" [(0, .midi 60), (10, .midi 62)]
  let prior := pitch "dst" "b" [(5, .midi 63), (10, .midi 63)]
  let first ← requireOk (← histRunStep (History.new score 10 2) (.attachPatches [source]))
  let address := Address.mk first.cursor "lead" "src"
  let saved ← requireOk (← rememberStep ({ history := first } : Session) address "take" "opening")
  let tag ← requireOk (← locateStep saved "take")
  check "PT01 annotation does not edit the workspace" (saved.history == first && tag.annotation == "opening")
  let dupOut ← rememberStep saved address "take" ""
  check "PT02 duplicate name cannot silently retarget" (failed dupOut (.duplicateTag "take"))
  let root ← requireOk (← histUndoStep first)
  let branch ← requireOk (← histRunStep root (.attachPatches [prior]))
  let current := { saved with history := branch }
  let request : Request := ⟨"take", branch.cursor, "lead", "b", "new", .merge 0⟩
  let t03 ← transplantStep "digest" "none" current request
  check "PT03 strict overlap conflict" (failed t03 (.conflict 10))
  let t04 ← transplantStep "digest" "none" current { request with mode := .merge (-1) }
  check "PT04 negative tolerance rejected" (failed t04 .invalidTolerance)
  let result ← requireOk (← transplantStep "digest" "none" current { request with mode := .merge 1 })
  let updated ← requireOk (← fetchTrackStep result.history.present "lead")
  let expected := pitch "new" "b" [(0, .midi 60), (5, .midi 63), (10, .midi 63)]
  check "PT05 inclusive tolerance preserves destination and re-signs" (updated.patches == [expected])
  let target := Address.mk result.history.cursor "lead" "new"
  let traceOut ← traceStep result target
  let some edge := traceOut | throw (IO.userError "missing origin")
  let usesOut ← usesStep result address
  check "PT06 source and previous destination are distinct" (edge.source == address &&
    edge.previous == some ⟨branch.cursor, "lead", "dst"⟩ && usesOut == [edge])
  let restored ← requireOk (← histUndoStep result.history)
  check "PT07 one edge undoes to destination, not source" (result.history.seq == branch.seq + 1 && restored.present == branch.present)
  let replayed ← requireOk (← histRedoStep restored)
  check "PT08 redo reproduces the transfer" (replayed.present == result.history.present)
  let archived ← requireOk (← locateStep result "take")
  let segment ← requireOk (← sliceStep "digest" archived)
  let points := segment.points
  check "PT09 tag survives source pruning without drift"
    (result.history.rootSeq > address.node &&
      points == [(0, .absolute (.midi 60)), (10, .absolute (.midi 62))])
  let t10 ← transplantStep "digest" "none" result request
  check "PT10 stale destination rejected" (failed t10 (.history (.stalePin branch.cursor result.history.cursor)))
  let t11 ← transplantStep "digest" "none" current { request with note := "short" }
  check "PT11 destination span is half-open" (failed t11
    (.pin (.pitchOffsetOutOfRange "short" 10 10)))
  let t12 ← transplantStep "digest" "none" current { request with fresh := "dst", mode := .replace }
  check "PT12 reused ID remains forbidden" (failed t12
    (.history (.execFailed (.trackInvalid "lead" (.duplicatePatchId "dst")))))
  let replaced ← requireOk (← transplantStep "digest" "none" current { request with mode := .replace })
  let replacedTrack ← requireOk (← fetchTrackStep replaced.history.present "lead")
  check "PT13 replace drops prior points explicitly"
    (replacedTrack.patches == [pitch "new" "b" (rawPitchPoints points)])
  let sliceOther ← sliceStep "other" archived
  check "PT14 historical digest mismatch not tolerated" (failed sliceOther (.staleBase "src"))
  let up15 ← upstreamStep "graph" 2
  check "PT15 graph upstream excludes independent component" (up15 == [0, 1, 2])
  let down16 ← downstreamStep "graph" 0
  check "PT16 graph impact excludes sibling input" (down16 == [0, 2])
  let imported ← requireOk (← transplantStep "digest" "none" result
    { request with cursor := result.history.cursor, note := "a", fresh := "again" })
  let after ← requireOk (← fetchTrackStep imported.history.present "lead")
  let uses17 ← usesStep imported address
  check "PT17 import from pruned branch into unoccupied note"
    (after.patches == [expected, pitch "again" "a" (rawPitchPoints points)] && uses17.length == 2)
  let t18 ← transplantStep "digest" "none" { result with history := restored } request
  check "PT18 non-tip commit would break single-step undo" (failed t18 .notAtTip)
  let offsets : List (Int × Coord) := [(0, -2), (10, 1 / 2)]
  let delta := EditPatch.mkSvs "delta" "lead" "a" .pitchOffset "lead/a"
    (.pitchOffsetV2 offsets) track.space.version
  let dual ← requireOk (← histRunStep branch (.attachPatches [delta]))
  let tagged ← requireOk (← rememberStep { current with history := dual } ⟨dual.cursor, "lead", "delta"⟩ "bend" "")
  let moved ← requireOk (← transplantStep "digest" "none" tagged { request with tag := "bend", cursor := dual.cursor })
  let lead ← requireOk (← fetchTrackStep moved.history.present "lead")
  check "PT19 offset transfer leaves absolute pitch untouched"
    (lead.patches == [prior, delta, EditPatch.mkSvs "new" "lead" "b" .pitchOffset "lead/b"
      (.pitchOffsetV2 offsets) track.space.version])
  let resolved ← requireOk (← step "NeumeCore.PinLifecycle.resolvePins" ("lead", lead.patches)
    (fun (tid, ps) => resolvePins tid ps))
  let lowered ← requireOk (← step "NeumeCore.PinLifecycle.lower" (resolved, SvsTrack.notes lead)
    (fun (resolved, notes) => lower resolved notes))
  check "PT20 lowering shifts time only and keeps both value domains"
    (lowered.pitchOffset.lookup "b" == some (.pitchOffsets [(480, -2), (490, 1 / 2)]) &&
     lowered.pitch.lookup "b" == some (.pitchPoints [(485, .midi 63), (490, .midi 63)]))
  let dp21a ← step "NeumeCore.PinLifecycle.describePayload" ((.pitch, delta.payload) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  let dp21b ← step "NeumeCore.PinLifecycle.describePayload" ((.pitchOffset, source.payload) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  check "PT21 rejects offset payload on absolute channel"
    (dp21a.toOption.isNone && dp21b.toOption.isNone)
  let back ← requireOk (← histUndoStep moved.history)
  check "PT22 offset transfer undoes in one step" (back.present == dual.present)
  let renamed ← requireOk (← editStep result (.renameTrack "lead" (some "take two")) none none)
  let observed := { target with node := renamed.history.cursor }
  let second ← requireOk (← rememberStep renamed observed "second" "after rename")
  let tr23 ← traceStep second observed
  let lin23 ← lineageStep second observed
  check "PT23 observation is not creation" (tr23 == none && lin23 == [edge])
  let revised ← requireOk (← editStep second (.renameTrack "lead" (some "revision")) none (some "rename"))
  let cmdFinal : SvsCommand := .renameTrack "lead" (some "final")
  let later ← requireOk (← editStep revised cmdFinal none none)
  let chained ← requireOk (← transplantStep "digest" "none" later
    { request with tag := "second", cursor := later.history.cursor, note := "a", fresh := "copy" })
  let copy := Address.mk chained.history.cursor "lead" "copy"
  let copiedOut ← traceStep chained copy
  let some copied := copiedOut | throw (IO.userError "missing second origin")
  let lin24 ← lineageStep chained copy
  check "PT24 source chain survives pruning of creation and observation"
    (chained.history.rootSeq > observed.node && copied.source == observed && lin24 == [copied, edge])
  let undone ← requireOk (← histUndoStep chained.history)
  let lin25 ← lineageStep { chained with history := undone } copy
  check "PT25 undo retains provenance but restores the destination"
    (undone.present == later.history.present && lin25 == [copied, edge])
  let sibling ← requireOk (← editStep { result with history := restored } (.attachPatches [expected]) none none)
  let twin := { target with node := sibling.history.cursor }
  let oldTake ← requireOk (← revisitStep chained target.node)
  check "PT38 archived transfer survives squash" (chained.history.rootSeq > target.node && oldTake == result.history.present)
  let oldName ← requireOk (← revisitStep chained revised.history.cursor)
  let ops39 ← operationsNamedStep chained "rename"
  check "PT39 ordinary edits have searchable labels" (ops39 == [revised.history.cursor] && oldName == revised.history.present)
  let late ← requireOk (← rememberStep chained target "retrospective" "after squash")
  let lateTag ← requireOk (← locateStep late "retrospective")
  check "PT40 retrospective tagging does not move the cursor" (lateTag.snapshot == oldTake && late.history == chained.history)
  let originalTake ← requireOk (← revisitStep sibling target.node)
  let missing := chained.history.seq + 1
  let candidates ← step "NeumeCore.PinTransfer.referenceCandidates"
    (chained, [target.node, missing, revised.history.cursor, target.node])
    (fun (s, recent) => referenceCandidates s recent)
  let ann43 ← annotationsAtStep chained copy.node
  check "PT43 browsing suggests distinct revisitable nodes without attribution"
    (candidates == [target.node, revised.history.cursor] && ann43.isEmpty)
  let vague : Editing.Annotation NodeId := { text := "源自某次实验，但我忘了是哪版" }
  let noted ← requireOk (← annotateStep chained copy.node vague)
  let ann44 ← annotationsAtStep noted copy.node
  let st44 ← annotationStatusStep noted vague
  check "PT44 a free note is valid without a source"
    (ann44 == [vague] && st44 == .unspecified)
  let linked := { vague with source := some target.node }
  let cited ← requireOk (← annotateStep noted copy.node linked)
  let ann45 ← annotationsAtStep cited copy.node
  let st45 ← annotationStatusStep cited linked
  check "PT45 explicit citation can reference a squashed take without rewriting the note"
    (ann45 == [linked, vague] && st45 == .available target.node)
  let dangling := { vague with source := some missing }
  let unresolved ← requireOk (← annotateStep cited copy.node dangling)
  let st46 ← annotationStatusStep unresolved dangling
  let ann46 ← annotationsAtStep unresolved copy.node
  check "PT46 unavailable citation keeps both the text and requested address"
    (st46 == .unavailable missing &&
      ann46 == [dangling, linked, vague])
  let lin47a ← lineageStep unresolved copy
  let lin47b ← lineageStep chained copy
  let ann47 ← annotationsAtStep unresolved target.node
  check "PT47 attribution is neither a command nor a transfer edge"
    (unresolved.history == chained.history && unresolved.archive == chained.archive &&
      lin47a == lin47b && ann47.isEmpty)
  let t48 ← annotateStep chained missing vague
  check "PT48 unknown annotation subject is rejected" (failed t48 (.history (.unknownNode missing)))
  let alternateTake ← requireOk (← revisitStep sibling twin.node)
  check "PT41 sibling replay follows the actual parent" (originalTake == result.history.present && alternateTake == sibling.history.present)
  let revisit42 ← revisitStep chained (chained.history.seq + 1)
  check "PT42 unknown operations cannot fall back to present" (match revisit42 with
    | .error (.history (.unknownNode _)) => true
    | _ => false)
  let lin26a ← lineageStep sibling twin
  let lin26b ← lineageStep sibling target
  check "PT26 identical sibling patch is not a descendant" (lin26a == [] && lin26b == [edge])
  let overwrite ← requireOk (← transplantStep "digest" "none" renamed
    { request with cursor := observed.node, fresh := "replacement", mode := .replace })
  let replacement := Address.mk overwrite.history.cursor "lead" "replacement"
  let overwrittenOut ← traceStep overwrite replacement
  let some overwritten := overwrittenOut | throw (IO.userError "missing replacement")
  let lin27a ← lineageStep overwrite replacement
  let lin27b ← lineageStep overwrite observed
  check "PT27 previous destination is not a source hop"
    (overwritten.previous == some observed && lin27a == [overwritten] &&
      lin27b == [edge])
  let finalSession ← requireOk (← rememberStep chained copy "final" "")
  let finalTag ← requireOk (← locateStep finalSession "final")
  let reference ← requireOk (← sliceStep "digest" finalTag)
  let input := Fact.input "lead" "a" "lead/a"
  let raw := Fact.output "lead" "a" .pitchOffset
  let output := Fact.output "lead" "a" reference.kind.channel
  let generation := fun (seed : Nat) => Generation.mk rendering fun node =>
    match node.val with
    | 0 => input
    | 1 => .seed "curve" seed
    | 2 => .intervention finalTag.source
    | 3 => raw
    | 4 => output
    | _ => .output "lead" "b" .pitch
  let gi28 : List Fact ← step "NeumeCore.PinTransfer.Generation.inputs" (1, 4)
    (fun (seed, node) => (generation seed).inputs (Fin.ofNat rendering.size node))
  let lin28 ← lineageStep finalSession finalTag.source
  check "PT28 output includes input, seed and actual transferred intervention"
    (gi28 == [input, .seed "curve" 1, .intervention copy, raw, output] &&
      lin28 == [copied, edge])
  let gim29a : List Fact ← step "NeumeCore.PinTransfer.Generation.impact" (1, 1)
    (fun (seed, node) => (generation seed).impact (Fin.ofNat rendering.size node))
  let gim29b : List Fact ← step "NeumeCore.PinTransfer.Generation.impact" (1, 2)
    (fun (seed, node) => (generation seed).impact (Fin.ofNat rendering.size node))
  check "PT29 seed affects both stages but not the independent note or pin"
    (gim29a == [.seed "curve" 1, raw, output] &&
      gim29b == [.intervention copy, output])
  let baseline := regenerate (generation 0) reference 4
  let reader : FactReader := {
    input := fun workspace trackId _ =>
      (Workspace.fetchTrack workspace trackId).toOption.map fun item => item.name.getD ""
    seed := fun node stage => if stage != "curve" then none else
      some (if node < revised.history.cursor then 0 else 1) }
  let gap : FactReader := { reader with seed := fun node stage =>
    if node == revised.history.cursor then none else reader.seed node stage }
  let readerByName : String → FactReader := fun name =>
    match name with
    | "reader" => reader
    | "gap" => gap
    | _ => {}
  let currentName := Fact.input "lead" "a" "final"
  let fo49a ← step "NeumeCore.PinTransfer.factOrigin" (chained, "reader", currentName)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  let fo49b ← step "NeumeCore.PinTransfer.factOrigin" (chained, "reader", Fact.input "lead" "a" "revision")
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  check "PT49 latest effective change wins over overwritten names and unrelated edits"
    (fo49a == .changedAt later.history.cursor && fo49b == .mismatch)
  let fo50a ← step "NeumeCore.PinTransfer.factOrigin" (revised, "reader", Fact.input "lead" "a" "revision")
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  let fo50b ← step "NeumeCore.PinTransfer.factOrigin" (revised, "reader", currentName)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  check "PT50 old cursor resolves its own effective value"
    (fo50a == .changedAt revised.history.cursor && fo50b == .mismatch)
  let fo51a ← step "NeumeCore.PinTransfer.factOrigin" (sibling, "reader", Fact.intervention target)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  let fo51b ← step "NeumeCore.PinTransfer.factOrigin" (sibling, "reader", Fact.intervention twin)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  check "PT51 same patch on a sibling branch is not the source"
    (fo51a == .mismatch && fo51b == .changedAt twin.node)
  let fo52 ← step "NeumeCore.PinTransfer.factOrigin" (unresolved, "reader", Fact.intervention observed)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  check "PT52 later observation traces to introduction, not annotation or rename"
    (fo52 == .changedAt target.node)
  let fo53a ← step "NeumeCore.PinTransfer.factOrigin" (chained, "empty", Fact.seed "curve" 1)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  let fo53b ← step "NeumeCore.PinTransfer.factOrigin" (result, "reader", Fact.seed "curve" 0)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  let fo53c ← step "NeumeCore.PinTransfer.factOrigin" (chained, "reader", Fact.seed "curve" 1)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  check "PT53 seed requires evidence and distinguishes initial state"
    (fo53a == .unavailable && fo53b == .baseline branch.cursor &&
      fo53c == .changedAt revised.history.cursor)
  let io54 : List (Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.inputOrigins" (1, 4, chained, "reader")
    (fun (seed, node, s, rn) =>
      (generation seed).inputOrigins (Fin.ofNat rendering.size node) s (readerByName rn))
  check "PT54 generation reports every upstream fact, not the transfer lineage"
    (io54 ==
      [(input, .mismatch), (.seed "curve" 1, .changedAt revised.history.cursor),
       (.intervention copy, .changedAt copy.node), (raw, .derived), (output, .derived)])
  let fo55 ← step "NeumeCore.PinTransfer.factOrigin" (chained, "gap", Fact.seed "curve" 1)
    (fun (s, rn, f) => factOrigin s (readerByName rn) f)
  check "PT55 missing evidence cannot be skipped to infer a change" (fo55 == .unavailable)
  let changed := regenerate (generation 1) reference 4
  let fragment : Fragment := { track := "lead", notes := ["a"] }
  let compareNamesFn := fun (workspace : SvsWorkspace) =>
    (Workspace.fetchTrack workspace "lead").toOption.bind (·.name)
  let names ← requireOk (← step "NeumeCore.PinTransfer.compareOperation"
    (chained, revised.history.cursor, "compareNames", ()) (fun (s, node, _sel, _u) =>
      compareOperation s node compareNamesFn))
  check "PT61 archived operation comparison follows its parent"
    (names.before == some "take two" && names.after == some "revision")
  let branchChange ← requireOk (← step "NeumeCore.PinTransfer.compareOperation"
    (sibling, twin.node, "id", ()) (fun (s, node, _sel, _u) =>
      compareOperation s node (id : SvsWorkspace → SvsWorkspace)))
  check "PT62 fork diff is not against the preceding sequence number"
    (branchChange.before == restored.present && branchChange.before != result.history.present &&
      branchChange.after == sibling.history.present)
  let oldRef : FragmentRef := ⟨target.node, { fragment with notes := ["b"] }⟩
  let newRef : FragmentRef := ⟨copy.node, fragment⟩
  let observeByName : String → FragmentRef → SvsWorkspace → Option Slice := fun name =>
    match name with
    | "pt63" => fun ref _ => some (if ref == oldRef then baseline else changed)
    | "pt64" => fun ref _ => some (if ref == oldRef then baseline else { changed with points := [] })
    | _ => fun _ _ => none
  let obs63Out : Except Error (List (Int × Coord)) ← step "NeumeCore.PinTransfer.compareObservations"
    (chained, oldRef, newRef, "pt63")
    (fun (s, l, r, sel) => compareObservations s l r (observeByName sel))
  let obs63 ← requireOk obs63Out
  check "PT63 aligned observations report exact signed deltas"
    (obs63 == baseline.points.map (fun point => (point.1, (1/2 : Coord))))
  let obs64a : Except Error (List (Int × Coord)) ← step "NeumeCore.PinTransfer.compareObservations"
    (chained, oldRef, newRef, "none")
    (fun (s, l, r, sel) => compareObservations s l r (observeByName sel))
  let obs64b : Except Error (List (Int × Coord)) ← step "NeumeCore.PinTransfer.compareObservations"
    (chained, oldRef, newRef, "pt64")
    (fun (s, l, r, sel) => compareObservations s l r (observeByName sel))
  check "PT64 missing and incompatible observations are distinct"
    (failed obs64a (.missingObservation oldRef.node) && failed obs64b .incomparable)
  let citation : Editing.Annotation FragmentRef := ⟨"源自旧片段，手动复现", some oldRef⟩
  let inspired ← requireOk (← citeFragmentStep chained newRef citation)
  let cit65 ← citationsAtStep inspired newRef
  let fi65a : List (Fin rendering.size × Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.fragmentInputs"
    (1, fragment, inspired, "reader")
    (fun (seed, frag, s, rn) =>
      (generation seed).fragmentInputs frag s (readerByName rn))
  let fi65b : List (Fin rendering.size × Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.fragmentInputs"
    (1, fragment, chained, "reader")
    (fun (seed, frag, s, rn) =>
      (generation seed).fragmentInputs frag s (readerByName rn))
  check "PT65 manual reference is not a transfer or generation edge"
    (cit65 == [(citation, .available oldRef)] && inspired.history == chained.history &&
      inspired.origins == chained.origins && fi65a == fi65b)
  let lostRef := { oldRef with fragment := { fragment with notes := ["absent"] } }
  let uncertain := { citation with source := some lostRef }
  let withLost ← requireOk (← citeFragmentStep inspired newRef uncertain)
  let cit66 ← citationsAtStep withLost newRef
  let t66 ← citeFragmentStep chained lostRef citation
  check "PT66 missing fragment does not erase free text or retarget"
    (cit66 == [(uncertain, .unavailable lostRef), (citation, .available oldRef)] &&
      failed t66 (.pin (.unknownNote "absent")))
  let absoluteReq := { request with cursor := dual.cursor, fresh := "abs", mode := .replace }
  let offsetReq := { absoluteReq with tag := "bend", fresh := "rel" }
  let single ← requireOk (← transplantStep "digest" "none" tagged absoluteReq)
  let singleton ← requireOk (← transplantManyStep "digest" "none" tagged [absoluteReq])
  check "PT71 single transfer agrees with a singleton batch on state and source"
    (single.history.present == singleton.history.present && single.history.seq == tagged.history.seq + 1 &&
      single.origins.map (·.request.tag) == singleton.origins.map (·.request.tag))
  let group ← requireOk (← transplantManyStep "digest" "none" tagged [absoluteReq, offsetReq])
  let groupTrack ← requireOk (← fetchTrackStep group.history.present "lead")
  check "PT67 two selected channels share one commit with separate sources"
    (group.history.seq == tagged.history.seq + 1 && group.origins.map (·.request.tag) == ["take", "bend"] &&
      groupTrack.patches.map (·.pid) == ["delta", "abs", "rel"])
  let beforeGroup ← requireOk (← histUndoStep group.history)
  let afterGroup ← requireOk (← histRedoStep beforeGroup)
  check "PT68 grouped transfer undoes and replays as a unit"
    (beforeGroup.present == dual.present && afterGroup.present == group.history.present)
  let tm69a ← transplantManyStep "digest" "none" tagged []
  let tm69b ← transplantManyStep "digest" "none" tagged
    [absoluteReq, { absoluteReq with fresh := "other" }]
  check "PT69 empty and colliding selections are rejected"
    (failed tm69a .emptySelection && failed tm69b .ambiguousTarget)
  let tm70 ← transplantManyStep "digest" "none" tagged
    [absoluteReq, { offsetReq with tag := "missing" }]
  let expected70 : Error := .unknownTag "missing"
  check "PT70 a later invalid selection cannot commit a prefix" (failed tm70 expected70)
  let report : List (Fin rendering.size × Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.fragmentInputs"
    (1, fragment, chained, "reader")
    (fun (seed, frag, s, rn) =>
      (generation seed).fragmentInputs frag s (readerByName rn))
  let io56 : List (Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.inputOrigins" (1, 4, chained, "reader")
    (fun (seed, node, s, rn) =>
      (generation seed).inputOrigins (Fin.ofNat rendering.size node) s (readerByName rn))
  check "PT56 shared inputs appear once by node, in graph order"
    (report.map (fun row => row.1.val) == [0, 1, 2, 3, 4] && report.map Prod.snd == io56)
  let fi57 : List (Fin rendering.size × Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.fragmentInputs"
    (1, { fragment with channels := some [.pitchOffset] }, chained, "reader")
    (fun (seed, frag, s, rn) =>
      (generation seed).fragmentInputs frag s (readerByName rn))
  check "PT57 channel selection cuts downstream intervention"
    ((fi57.map (fun row => row.1.val)) == [0, 1, 3])
  let oi58 : List (Fin rendering.size) ← step "NeumeCore.PinTransfer.Generation.operationImpact"
    (1, chained, revised.history.cursor, "reader")
    (fun (seed, s, op, rn) =>
      (generation seed).operationImpact s op (readerByName rn))
  check "PT58 archived seed change reaches both stages, not the sibling note"
    ((oi58.map Fin.val) == [1, 3, 4])
  let oi59a : List (Fin rendering.size) ← step "NeumeCore.PinTransfer.Generation.operationImpact"
    (1, unresolved, copy.node, "reader")
    (fun (seed, s, op, rn) =>
      (generation seed).operationImpact s op (readerByName rn))
  let oi59b : List (Fin rendering.size) ← step "NeumeCore.PinTransfer.Generation.operationImpact"
    (1, unresolved, target.node, "reader")
    (fun (seed, s, op, rn) =>
      (generation seed).operationImpact s op (readerByName rn))
  check "PT59 transfer source and annotation are not generation dependencies"
    ((oi59a.map Fin.val) == [2, 4] && oi59b.isEmpty)
  let fi60 : List (Fin rendering.size × Fact × FactOrigin) ← step "NeumeCore.PinTransfer.Generation.fragmentInputs"
    (1, { fragment with notes := [] }, chained, "reader")
    (fun (seed, frag, s, rn) =>
      (generation seed).fragmentInputs frag s (readerByName rn))
  let oi60 : List (Fin rendering.size) ← step "NeumeCore.PinTransfer.Generation.operationImpact"
    (1, chained, revised.history.cursor, "empty")
    (fun (seed, s, op, rn) =>
      (generation seed).operationImpact s op (readerByName rn))
  check "PT60 empty selection and absent seed evidence do not invent impact"
    (fi60.isEmpty && oi60.isEmpty)
  let m30 ← requireOk (← step "NeumeCore.PinTransfer.matchesFeature"
    ((.exact : Acceptance), reference, baseline)
    (fun (p, r, o) => matchesFeature p r o))
  check "PT30 regeneration with zero shift matches archived points exactly" m30
  let m31a ← requireOk (← step "NeumeCore.PinTransfer.matchesFeature"
    ((.exact : Acceptance), reference, changed)
    (fun (p, r, o) => matchesFeature p r o))
  let m31b ← requireOk (← step "NeumeCore.PinTransfer.matchesFeature"
    ((.within (1 / 2) : Acceptance), reference, changed)
    (fun (p, r, o) => matchesFeature p r o))
  let m31c ← requireOk (← step "NeumeCore.PinTransfer.matchesFeature"
    ((.within (1 / 3) : Acceptance), reference, changed)
    (fun (p, r, o) => matchesFeature p r o))
  check "PT31 seed drift fails exact but meets inclusive feature tolerance"
    (!m31a && m31b && !m31c)
  let m32a ← requireOk (← step "NeumeCore.PinTransfer.matchesFeature"
    ((.within 100 : Acceptance), reference, { changed with kind := .pitchOffset })
    (fun (p, r, o) => matchesFeature p r o))
  let m32b ← requireOk (← step "NeumeCore.PinTransfer.matchesFeature"
    ((.within 100 : Acceptance), reference, { changed with points := changed.points.drop 1 })
    (fun (p, r, o) => matchesFeature p r o))
  check "PT32 tolerance never converts channels or changes sampling positions"
    (!m32a && !m32b)
  let m33 ← step "NeumeCore.PinTransfer.matchesFeature"
    ((.within (-1) : Acceptance), reference, reference)
    (fun (p, r, o) => matchesFeature p r o)
  let s33 ← sliceStep "wrong" finalTag
  check "PT33 invalid tolerance and stale identity remain errors"
    (failed m33 .invalidTolerance && failed s33 (.staleBase "copy"))
  let signature := fun (base : PinBase) => reprStr base
  let duration := fun (name note : String) (ticks : Int) => do
    let base ← deriveBase "lead" (SvsTrack.notes track) none (some "dict") note (describe .phonemeDurationV2)
    return EditPatch.mkSvs name "lead" note .duration (signature base)
      (.phonemeDurationV2 [⟨⟨note, 0, 0⟩, ticks⟩]) track.space.version
  let original ← requireOk (duration "dur" "a" 96)
  let destination ← requireOk (duration "old" "b" 97)
  let initial ← requireOk (← editStep { history := History.new score 10 3 } (.attachPatches [original, destination]) none none)
  let taggedDuration ← requireOk (← rememberStep initial ⟨1, "lead", "dur"⟩ "duration" "")
  let move : Request := ⟨"duration", 1, "lead", "b", "newDur", .replace⟩
  let t34a ← transplantStep "signature" "none" taggedDuration move
  let t34b ← transplantStep "signature" "changedPhone" taggedDuration move
  check "PT34 duration requires correspondence even at equal length"
    (failed t34a (.correspondenceUnavailable "a") &&
      failed t34b (.correspondenceMismatch "b"))
  let replacedDuration ← requireOk (← transplantStep "signature" "same" taggedDuration move)
  let actual ← requireOk (← fetchTrackStep replacedDuration.history.present "lead")
  let expectedDuration ← requireOk (duration "newDur" "b" 96)
  check "PT35 duration rebinds and signs the target" (actual.patches == [original, expectedDuration])
  let reverted ← requireOk (← histUndoStep replacedDuration.history)
  let lin36 ← lineageStep replacedDuration ⟨2, "lead", "newDur"⟩
  check "PT36 duration provenance and atomic undo" (reverted.present == initial.history.present &&
    lin36.length == 1)
  let mergedDuration ← requireOk (← transplantStep "signature" "same" taggedDuration { move with mode := .merge 1 })
  let mergedTrack ← requireOk (← fetchTrackStep mergedDuration.history.present "lead")
  let retained ← requireOk (duration "newDur" "b" 97)
  let t37 ← transplantStep "signature" "same" taggedDuration { move with mode := .merge 0 }
  check "PT37 duration merge retains destination only within tolerance"
    (mergedTrack.patches == [original, retained] &&
      failed t37 (.conflict 0))
  IO.println s!"All {← NeumeCore.CheckSupport.suiteCount} NeumeCore PinTransfer checks passed."

end NeumeCore.PinTransferChecks
