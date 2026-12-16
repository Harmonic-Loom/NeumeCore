import NeumeCore.SVS.PinTransferLaws
import NeumeCore.Generic.DependencyGraphLaws
import NeumeCore.Checks.Support

set_option autoImplicit false

namespace NeumeCore.PinTransferChecks

open PinTransfer PinLifecycle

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
  let note : PinNote := ⟨name, start, stop, 60, none, none, false⟩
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
  { pin with points := pin.points.map fun (offset, value) => (offset, value + shift) }

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  let base : SvsWorkspace := Workspace.empty "project" () {}
  let added ← requireOk (Workspace.addTrack base { id := "lead", kind := .vocal, metadata := (), extras := {} })
  let score ← requireOk (Workspace.applyBatches added added.editVersion
    [insert "a" 0 480 none, insert "b" 480 960 (some "a"), insert "short" 960 970 (some "b")])
  let track ← requireOk (Workspace.fetchTrack score "lead")
  let pitch := fun id note points => EditPatch.mkSvs id "lead" note .pitch s!"lead/{note}"
    (.scorePitchV2 points) track.space.version
  let source := pitch "src" "a" [(0, 60), (10, 62)]
  let prior := pitch "dst" "b" [(5, 63), (10, 63)]
  let first ← requireOk (History.run replay (History.new score 10 2) (.attachPatches [source]))
  let address := Address.mk first.cursor "lead" "src"
  let saved ← requireOk (remember { history := first } address "take" "opening")
  let tag ← requireOk (locate saved "take")
  check "PT01 annotation does not edit the workspace" (saved.history == first && tag.annotation == "opening")
  check "PT02 duplicate name cannot silently retarget" (failed (remember saved address "take" "") (.duplicateTag "take"))
  let root ← requireOk (History.undo replay first)
  let branch ← requireOk (History.run replay root (.attachPatches [prior]))
  let current := { saved with history := branch }
  let request : Request := ⟨"take", branch.cursor, "lead", "b", "new", .merge 0⟩
  check "PT03 strict overlap conflict" (failed (transplant digest current request) (.conflict 10))
  check "PT04 negative tolerance rejected" (failed (transplant digest current { request with mode := .merge (-1) }) .invalidTolerance)
  let result ← requireOk (transplant digest current { request with mode := .merge 1 })
  let updated ← requireOk (Workspace.fetchTrack result.history.present "lead")
  let expected := pitch "new" "b" [(0, 60), (5, 63), (10, 63)]
  check "PT05 inclusive tolerance preserves destination and re-signs" (updated.patches == [expected])
  let target := Address.mk result.history.cursor "lead" "new"
  let some edge := trace result target | throw (IO.userError "missing origin")
  check "PT06 source and previous destination are distinct" (edge.source == address &&
    edge.previous == some ⟨branch.cursor, "lead", "dst"⟩ && uses result address == [edge])
  let restored ← requireOk (History.undo replay result.history)
  check "PT07 one edge undoes to destination, not source" (result.history.seq == branch.seq + 1 && restored.present == branch.present)
  let replayed ← requireOk (History.redo replay restored)
  check "PT08 redo reproduces the transfer" (replayed.present == result.history.present)
  let archived ← requireOk (locate result "take")
  let segment ← requireOk (slice digest archived)
  let points := segment.points
  check "PT09 tag survives source pruning without drift" (result.history.rootSeq > address.node && points == [(0, 60), (10, 62)])
  check "PT10 stale destination rejected" (failed (transplant digest result request) (.history (.stalePin branch.cursor result.history.cursor)))
  check "PT11 destination span is half-open" (failed (transplant digest current { request with note := "short" })
    (.pin (.pitchOffsetOutOfRange "short" 10 10)))
  check "PT12 reused ID remains forbidden" (failed (transplant digest current { request with fresh := "dst", mode := .replace })
    (.history (.execFailed (.trackInvalid "lead" (.duplicatePatchId "dst")))))
  let replaced ← requireOk (transplant digest current { request with mode := .replace })
  let replacedTrack ← requireOk (Workspace.fetchTrack replaced.history.present "lead")
  check "PT13 replace drops prior points explicitly" (replacedTrack.patches == [pitch "new" "b" points])
  check "PT14 historical digest mismatch not tolerated" (failed (slice (fun _ => "other") archived) (.staleBase "src"))
  check "PT15 graph upstream excludes independent component" (Generic.upstream graph 2 == [0, 1, 2])
  check "PT16 graph impact excludes sibling input" (Generic.downstream graph 0 == [0, 2])
  let imported ← requireOk (transplant digest result
    { request with cursor := result.history.cursor, note := "a", fresh := "again" })
  let after ← requireOk (Workspace.fetchTrack imported.history.present "lead")
  check "PT17 import from pruned branch into unoccupied note"
    (after.patches == [expected, pitch "again" "a" points] && (uses imported address).length == 2)
  check "PT18 non-tip commit would break single-step undo"
    (failed (transplant digest { result with history := restored } request) .notAtTip)
  let offsets : Points := [(0, -2), (10, 1 / 2)]
  let delta := EditPatch.mkSvs "delta" "lead" "a" .pitchOffset "lead/a"
    (.pitchOffsetV2 offsets) track.space.version
  let dual ← requireOk (History.run replay branch (.attachPatches [delta]))
  let tagged ← requireOk (remember { current with history := dual } ⟨dual.cursor, "lead", "delta"⟩ "bend" "")
  let moved ← requireOk (transplant digest tagged { request with tag := "bend", cursor := dual.cursor })
  let lead ← requireOk (Workspace.fetchTrack moved.history.present "lead")
  check "PT19 offset transfer leaves absolute pitch untouched"
    (lead.patches == [prior, delta, EditPatch.mkSvs "new" "lead" "b" .pitchOffset "lead/b"
      (.pitchOffsetV2 offsets) track.space.version])
  let resolved ← requireOk (resolvePins "lead" lead.patches)
  let lowered ← requireOk (lower resolved (SvsTrack.notes lead))
  check "PT20 lowering shifts time only and keeps both value domains"
    (lowered.pitchOffset.lookup "b" == some (.pitchOffsets [(480, -2), (490, 1 / 2)]) &&
     lowered.pitch.lookup "b" == some (.pitchPoints [(485, 63), (490, 63)]))
  check "PT21 rejects offset payload on absolute channel"
    ((describePayload .pitch delta.payload).toOption.isNone &&
      (describePayload .pitchOffset source.payload).toOption.isNone)
  let back ← requireOk (History.undo replay moved.history)
  check "PT22 offset transfer undoes in one step" (back.present == dual.present)
  let renamed ← requireOk (edit result (.renameTrack "lead" (some "take two")))
  let observed := { target with node := renamed.history.cursor }
  let second ← requireOk (remember renamed observed "second" "after rename")
  check "PT23 observation is not creation" (trace second observed == none && lineage second observed == [edge])
  let revised ← requireOk (edit second (.renameTrack "lead" (some "revision")) none (some "rename"))
  let later ← requireOk (edit revised (.renameTrack "lead" (some "final")))
  let chained ← requireOk (transplant digest later
    { request with tag := "second", cursor := later.history.cursor, note := "a", fresh := "copy" })
  let copy := Address.mk chained.history.cursor "lead" "copy"
  let some copied := trace chained copy | throw (IO.userError "missing second origin")
  check "PT24 source chain survives pruning of creation and observation"
    (chained.history.rootSeq > observed.node && copied.source == observed && lineage chained copy == [copied, edge])
  let undone ← requireOk (History.undo replay chained.history)
  check "PT25 undo retains provenance but restores the destination"
    (undone.present == later.history.present && lineage { chained with history := undone } copy == [copied, edge])
  let sibling ← requireOk (edit { result with history := restored } (.attachPatches [expected]))
  let twin := { target with node := sibling.history.cursor }
  let oldTake ← requireOk (revisit chained target.node)
  check "PT38 archived transfer survives squash" (chained.history.rootSeq > target.node && oldTake == result.history.present)
  let oldName ← requireOk (revisit chained revised.history.cursor)
  check "PT39 ordinary edits have searchable labels" (operationsNamed chained "rename" == [revised.history.cursor] && oldName == revised.history.present)
  let late ← requireOk (remember chained target "retrospective" "after squash")
  let lateTag ← requireOk (locate late "retrospective")
  check "PT40 retrospective tagging does not move the cursor" (lateTag.snapshot == oldTake && late.history == chained.history)
  let originalTake ← requireOk (revisit sibling target.node)
  let missing := chained.history.seq + 1
  let candidates := referenceCandidates chained [target.node, missing, revised.history.cursor, target.node]
  check "PT43 browsing suggests distinct revisitable nodes without attribution"
    (candidates == [target.node, revised.history.cursor] && (annotationsAt chained copy.node).isEmpty)
  let vague : Editing.Annotation NodeId := { text := "源自某次实验，但我忘了是哪版" }
  let noted ← requireOk (annotate chained copy.node vague)
  check "PT44 a free note is valid without a source"
    (annotationsAt noted copy.node == [vague] && annotationStatus noted vague == .unspecified)
  let linked := { vague with source := some target.node }
  let cited ← requireOk (annotate noted copy.node linked)
  check "PT45 explicit citation can reference a squashed take without rewriting the note"
    (annotationsAt cited copy.node == [linked, vague] && annotationStatus cited linked == .available target.node)
  let dangling := { vague with source := some missing }
  let unresolved ← requireOk (annotate cited copy.node dangling)
  check "PT46 unavailable citation keeps both the text and requested address"
    (annotationStatus unresolved dangling == .unavailable missing &&
      annotationsAt unresolved copy.node == [dangling, linked, vague])
  check "PT47 attribution is neither a command nor a transfer edge"
    (unresolved.history == chained.history && unresolved.archive == chained.archive &&
      lineage unresolved copy == lineage chained copy && (annotationsAt unresolved target.node).isEmpty)
  check "PT48 unknown annotation subject is rejected" (failed (annotate chained missing vague) (.history (.unknownNode missing)))
  let alternateTake ← requireOk (revisit sibling twin.node)
  check "PT41 sibling replay follows the actual parent" (originalTake == result.history.present && alternateTake == sibling.history.present)
  check "PT42 unknown operations cannot fall back to present" (match revisit chained (chained.history.seq + 1) with
    | .error (.history (.unknownNode _)) => true
    | _ => false)
  check "PT26 identical sibling patch is not a descendant" (lineage sibling twin == [] && lineage sibling target == [edge])
  let overwrite ← requireOk (transplant digest renamed
    { request with cursor := observed.node, fresh := "replacement", mode := .replace })
  let replacement := Address.mk overwrite.history.cursor "lead" "replacement"
  let some overwritten := trace overwrite replacement | throw (IO.userError "missing replacement")
  check "PT27 previous destination is not a source hop"
    (overwritten.previous == some observed && lineage overwrite replacement == [overwritten] &&
      lineage overwrite observed == [edge])
  let finalSession ← requireOk (remember chained copy "final" "")
  let finalTag ← requireOk (locate finalSession "final")
  let reference ← requireOk (slice digest finalTag)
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
  check "PT28 output includes input, seed and actual transferred intervention"
    ((generation 1).inputs 4 == [input, .seed "curve" 1, .intervention copy, raw, output] &&
      lineage finalSession finalTag.source == [copied, edge])
  check "PT29 seed affects both stages but not the independent note or pin"
    ((generation 1).impact 1 == [.seed "curve" 1, raw, output] &&
      (generation 1).impact 2 == [.intervention copy, output])
  let baseline := regenerate (generation 0) reference 4
  let reader : FactReader := {
    input := fun workspace trackId _ =>
      (Workspace.fetchTrack workspace trackId).toOption.map fun item => item.name.getD ""
    seed := fun node stage => if stage != "curve" then none else
      some (if node < revised.history.cursor then 0 else 1) }
  let currentName := Fact.input "lead" "a" "final"
  check "PT49 latest effective change wins over overwritten names and unrelated edits"
    (factOrigin chained reader currentName == .changedAt later.history.cursor &&
      factOrigin chained reader (.input "lead" "a" "revision") == .mismatch)
  check "PT50 old cursor resolves its own effective value"
    (factOrigin revised reader (.input "lead" "a" "revision") == .changedAt revised.history.cursor &&
      factOrigin revised reader currentName == .mismatch)
  check "PT51 same patch on a sibling branch is not the source"
    (factOrigin sibling reader (.intervention target) == .mismatch &&
      factOrigin sibling reader (.intervention twin) == .changedAt twin.node)
  check "PT52 later observation traces to introduction, not annotation or rename"
    (factOrigin unresolved reader (.intervention observed) == .changedAt target.node)
  check "PT53 seed requires evidence and distinguishes initial state"
    (factOrigin chained {} (.seed "curve" 1) == .unavailable &&
      factOrigin result reader (.seed "curve" 0) == .baseline branch.cursor &&
      factOrigin chained reader (.seed "curve" 1) == .changedAt revised.history.cursor)
  check "PT54 generation reports every upstream fact, not the transfer lineage"
    ((generation 1).inputOrigins 4 chained reader ==
      [(input, .mismatch), (.seed "curve" 1, .changedAt revised.history.cursor),
       (.intervention copy, .changedAt copy.node), (raw, .derived), (output, .derived)])
  let gap := { reader with seed := fun node stage =>
    if node == revised.history.cursor then none else reader.seed node stage }
  check "PT55 missing evidence cannot be skipped to infer a change"
    (factOrigin chained gap (.seed "curve" 1) == .unavailable)
  let changed := regenerate (generation 1) reference 4
  let fragment : Fragment := { track := "lead", notes := ["a"] }
  let runGraph := generation 1
  let compareNames := fun (workspace : SvsWorkspace) =>
    (Workspace.fetchTrack workspace "lead").toOption.bind (·.name)
  let names ← requireOk (compareOperation chained revised.history.cursor compareNames)
  check "PT61 archived operation comparison follows its parent"
    (names.before == some "take two" && names.after == some "revision")
  let branchChange ← requireOk (compareOperation sibling twin.node id)
  check "PT62 fork diff is not against the preceding sequence number"
    (branchChange.before == restored.present && branchChange.before != result.history.present &&
      branchChange.after == sibling.history.present)
  let oldRef : FragmentRef := ⟨target.node, { fragment with notes := ["b"] }⟩
  let newRef : FragmentRef := ⟨copy.node, fragment⟩
  let deltaPoints ← requireOk (compareObservations chained oldRef newRef fun ref _ =>
    some (if ref == oldRef then baseline else changed))
  check "PT63 aligned observations report exact signed deltas"
    (deltaPoints == baseline.points.map (fun point => (point.1, (1/2 : Coord))))
  check "PT64 missing and incompatible observations are distinct"
    (failed (compareObservations chained oldRef newRef fun _ _ => none) (.missingObservation oldRef.node) &&
      failed (compareObservations chained oldRef newRef fun ref _ =>
        some (if ref == oldRef then baseline else { changed with points := [] })) .incomparable)
  let citation : Editing.Annotation FragmentRef := ⟨"源自旧片段，手动复现", some oldRef⟩
  let inspired ← requireOk (citeFragment chained newRef citation)
  check "PT65 manual reference is not a transfer or generation edge"
    (citationsAt inspired newRef == [(citation, .available oldRef)] && inspired.history == chained.history &&
      inspired.origins == chained.origins && runGraph.fragmentInputs fragment inspired reader == runGraph.fragmentInputs fragment chained reader)
  let lostRef := { oldRef with fragment := { fragment with notes := ["absent"] } }
  let uncertain := { citation with source := some lostRef }
  let withLost ← requireOk (citeFragment inspired newRef uncertain)
  check "PT66 missing fragment does not erase free text or retarget"
    (citationsAt withLost newRef == [(uncertain, .unavailable lostRef), (citation, .available oldRef)] &&
      failed (citeFragment chained lostRef citation) (.pin (.unknownNote "absent")))
  let absoluteReq := { request with cursor := dual.cursor, fresh := "abs", mode := .replace }
  let offsetReq := { absoluteReq with tag := "bend", fresh := "rel" }
  let single ← requireOk (transplant digest tagged absoluteReq)
  let singleton ← requireOk (transplantMany digest tagged [absoluteReq])
  check "PT71 single transfer agrees with a singleton batch on state and source"
    (single.history.present == singleton.history.present && single.history.seq == tagged.history.seq + 1 &&
      single.origins.map (·.request.tag) == singleton.origins.map (·.request.tag))
  let group ← requireOk (transplantMany digest tagged [absoluteReq, offsetReq])
  let groupTrack ← requireOk (Workspace.fetchTrack group.history.present "lead")
  check "PT67 two selected channels share one commit with separate sources"
    (group.history.seq == tagged.history.seq + 1 && group.origins.map (·.request.tag) == ["take", "bend"] &&
      groupTrack.patches.map (·.pid) == ["delta", "abs", "rel"])
  let beforeGroup ← requireOk (History.undo replay group.history)
  let afterGroup ← requireOk (History.redo replay beforeGroup)
  check "PT68 grouped transfer undoes and replays as a unit"
    (beforeGroup.present == dual.present && afterGroup.present == group.history.present)
  check "PT69 empty and colliding selections are rejected"
    (failed (transplantMany digest tagged []) .emptySelection &&
      failed (transplantMany digest tagged [absoluteReq, { absoluteReq with fresh := "other" }]) .ambiguousTarget)
  check "PT70 a later invalid selection cannot commit a prefix"
    (failed (transplantMany digest tagged [absoluteReq, { offsetReq with tag := "missing" }]) (.unknownTag "missing"))
  let report := runGraph.fragmentInputs fragment chained reader
  check "PT56 shared inputs appear once by node, in graph order"
    (report.map (fun row => row.1.val) == [0, 1, 2, 3, 4] && report.map Prod.snd == runGraph.inputOrigins 4 chained reader)
  check "PT57 channel selection cuts downstream intervention"
    (((runGraph.fragmentInputs { fragment with channels := some [.pitchOffset] } chained reader).map
      (fun row => row.1.val)) == [0, 1, 3])
  check "PT58 archived seed change reaches both stages, not the sibling note"
    ((runGraph.operationImpact chained revised.history.cursor reader).map Fin.val == [1, 3, 4])
  check "PT59 transfer source and annotation are not generation dependencies"
    ((runGraph.operationImpact unresolved copy.node reader).map Fin.val == [2, 4] &&
      (runGraph.operationImpact unresolved target.node reader).isEmpty)
  check "PT60 empty selection and absent seed evidence do not invent impact"
    ((runGraph.fragmentInputs { fragment with notes := [] } chained reader).isEmpty &&
      (runGraph.operationImpact chained revised.history.cursor).isEmpty)
  check "PT30 regeneration with zero shift matches archived points exactly"
    (← requireOk (matchesFeature .exact reference baseline))
  check "PT31 seed drift fails exact but meets inclusive feature tolerance"
    (!(← requireOk (matchesFeature .exact reference changed)) &&
      (← requireOk (matchesFeature (.within (1/2)) reference changed)) &&
      !(← requireOk (matchesFeature (.within (1/3)) reference changed)))
  check "PT32 tolerance never converts channels or changes sampling positions"
    (!(← requireOk (matchesFeature (.within 100) reference { changed with kind := .pitchOffset })) &&
      !(← requireOk (matchesFeature (.within 100) reference { changed with points := changed.points.drop 1 })))
  check "PT33 invalid tolerance and stale identity remain errors"
    (failed (matchesFeature (.within (-1)) reference reference) .invalidTolerance &&
      failed (slice (fun _ => "wrong") finalTag) (.staleBase "copy"))
  let signature := fun (base : PinBase) => reprStr base
  let duration := fun (name note : String) (ticks : Int) => do
    let base ← deriveBase "lead" (SvsTrack.notes track) none (some "dict") note (describe .phonemeDurationV2)
    return EditPatch.mkSvs name "lead" note .duration (signature base)
      (.phonemeDurationV2 [⟨⟨note, 0, 0⟩, ticks⟩]) track.space.version
  let original ← requireOk (duration "dur" "a" 96)
  let destination ← requireOk (duration "old" "b" 97)
  let initial ← requireOk (edit { history := History.new score 10 3 } (.attachPatches [original, destination]))
  let taggedDuration ← requireOk (remember initial ⟨1, "lead", "dur"⟩ "duration" "")
  let move : Request := ⟨"duration", 1, "lead", "b", "newDur", .replace⟩
  let same : Probe := fun _ _ _ => some ⟨"dict", ["k", "a"]⟩
  let changedPhone : Probe := fun _ _ note => some ⟨"dict", [if note == "a" then "k" else "s", "a"]⟩
  check "PT34 duration requires correspondence even at equal length"
    (failed (transplant signature taggedDuration move) (.correspondenceUnavailable "a") &&
      failed (transplant signature taggedDuration move changedPhone) (.correspondenceMismatch "b"))
  let replacedDuration ← requireOk (transplant signature taggedDuration move same)
  let actual ← requireOk (Workspace.fetchTrack replacedDuration.history.present "lead")
  let expectedDuration ← requireOk (duration "newDur" "b" 96)
  check "PT35 duration rebinds and signs the target" (actual.patches == [original, expectedDuration])
  let reverted ← requireOk (History.undo replay replacedDuration.history)
  check "PT36 duration provenance and atomic undo" (reverted.present == initial.history.present &&
    (lineage replacedDuration ⟨2, "lead", "newDur"⟩).length == 1)
  let mergedDuration ← requireOk (transplant signature taggedDuration { move with mode := .merge 1 } same)
  let mergedTrack ← requireOk (Workspace.fetchTrack mergedDuration.history.present "lead")
  let retained ← requireOk (duration "newDur" "b" 97)
  check "PT37 duration merge retains destination only within tolerance"
    (mergedTrack.patches == [original, retained] &&
      failed (transplant signature taggedDuration { move with mode := .merge 0 } same) (.conflict 0))
  IO.println s!"All {← NeumeCore.CheckSupport.suiteCount} NeumeCore PinTransfer checks passed."

end NeumeCore.PinTransferChecks
