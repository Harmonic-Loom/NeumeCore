import NeumeCore.SVS.PinTransferLaws
import NeumeCore.Generic.DependencyGraphLaws

set_option autoImplicit false

namespace NeumeCore.PinTransferChecks

open PinTransfer PinLifecycle

private def check (name : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError name)
  IO.println s!"✓ {name}"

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
  let revised ← requireOk (edit second (.renameTrack "lead" (some "revision")))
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
  let changed := regenerate (generation 1) reference 4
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
  IO.println "All 37 NeumeCore PinTransfer checks passed."

end NeumeCore.PinTransferChecks
