import NeumeCore.Instances.BodyModelLaws
import NeumeCore.Instances.ScoreAdapterLaws
import NeumeCore.Generic.DependencyGraphLaws

set_option autoImplicit false

namespace NeumeCore.GenericChecks

open NeumeCore.Generic NeumeCore.Instances

private def assertEqual {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual: {repr actual}")

private def score : ScoreAdapter.State :=
  { track := "track"
    note :=
      { id := "note"
        startTick := 0
        endTick := 480
        pitch := 60
        lyric := some "la"
        explicitPhonemes := none
        melismaFlag := false } }

private def diamondParents (n : Fin 5) : List (Fin 5) :=
  if n.val = 1 then [0]
  else if n.val = 2 then [0]
  else if n.val = 3 then [1, 2]
  else []

/-- 0 → 1 → 3 和 0 → 2 → 3，加一个独立节点 4。 -/
private def diamond : DependencyGraph where
  size := 5
  parents := diamondParents
  earlier node parent h := by
    unfold diamondParents at h
    split at h
    · simp only [List.mem_singleton] at h
      subst parent
      simp_all
    · split at h
      · simp only [List.mem_singleton] at h
        subst parent
        simp_all
      · split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> simp_all
        · simp at h

private def flags (changed : Fin 5 → Bool) : List Bool :=
  (List.finRange 5).map (affected diamond changed)

private def totals (inputs : Fin 5 → Nat) : List Nat :=
  (List.finRange 5).map (evaluate diamond inputs (fun _ input parents => input + parents.sum))

def run : IO Unit := do
  let target : ScoreAdapter.Target := ("track", "note")
  let bound := bind ScoreAdapter.dependencies score target
  assertEqual "GA01 existing score identity accepted"
    (check ScoreAdapter.dependencies score bound) .accepted
  assertEqual "GA02 lyric/pitch/absolute time edits preserve score identity"
    (check ScoreAdapter.dependencies
      { score with note :=
        { score.note with
          lyric := some "lu"
          pitch := 72
          startTick := 960
          endTick := 1440 } } bound) .accepted
  assertEqual "GA03 track identity change conflicts"
    (check ScoreAdapter.dependencies { score with track := "other" } bound) .baseChanged
  assertEqual "GA04 note identity change conflicts"
    (check ScoreAdapter.dependencies { score with note := { score.note with id := "other" } }
      bound) .baseChanged
  assertEqual "GA05 rebinding does not validate a wrong target"
    (check ScoreAdapter.dependencies score
      (bind ScoreAdapter.dependencies score ("track", "missing"))) .inapplicable

  let explicit : BodyModel.ExplicitState := ⟨⟨10, 2⟩, "kept"⟩
  let allocated : BodyModel.AllocatedState := ⟨8, 2⟩
  assertEqual "GA06 explicit state fulfills request and preserves annotation"
    ((BodyModel.explicitStep explicit 7).toOption) (some ⟨⟨10, 7⟩, "kept"⟩)
  assertEqual "GA07 alternate representation preserves total capacity"
    ((BodyModel.allocatedStep allocated 7).toOption) (some ⟨3, 7⟩)
  assertEqual "GA08 both representations accept the exact resource boundary"
    (((BodyModel.explicitStep explicit 10).toOption.map BodyModel.ExplicitState.body),
      ((BodyModel.allocatedStep allocated 10).toOption.map BodyModel.decode))
    (some ⟨10, 10⟩, some ⟨10, 10⟩)
  assertEqual "GA09 both representations reject over-capacity requests"
    (((BodyModel.explicitStep explicit 11).toOption),
      ((BodyModel.allocatedStep allocated 11).toOption)) (none, none)
  assertEqual "GA10 alternate representation releases all allocated resource"
    ((BodyModel.allocatedStep allocated 0).toOption) (some ⟨10, 0⟩)
  assertEqual "GA11 sequential implementation follows intent order"
    ((executeAll BodyModel.allocatedImpl allocated [7, 3, 9]).toOption) (some ⟨1, 9⟩)
  assertEqual "GA12 failing sequence does not return a successful final state"
    ((executeAll BodyModel.allocatedImpl allocated [7, 11, 3]).toOption) none

  let bodyBound := bind BodyModel.dependencies explicit.body 7
  assertEqual "GA13 changed body output does not invalidate the same feasible intent"
    (check BodyModel.dependencies ⟨10, 9⟩ bodyBound,
      (BodyModel.explicitObserver.observe ⟨⟨10, 9⟩, ""⟩).toOption)
    (.accepted, some 9)
  assertEqual "GA14 capacity change requires new binding"
    (check BodyModel.dependencies ⟨6, 2⟩ bodyBound) .baseChanged
  assertEqual "GA15 rebinding cannot make an impossible intent feasible"
    (check BodyModel.dependencies ⟨6, 2⟩ (bind BodyModel.dependencies ⟨6, 2⟩ 7))
    .inapplicable

  assertEqual "GA16 diamond root change reaches both branches and their join"
    (flags (fun n => n.val == 0)) [true, true, true, true, false]
  assertEqual "GA17 leaf change does not propagate backwards"
    (flags (fun n => n.val == 3)) [false, false, false, true, false]
  assertEqual "GA18 independent component does not invalidate the diamond"
    (flags (fun n => n.val == 4)) [false, false, false, false, true]
  assertEqual "GA19 no changed inputs gives no invalidation"
    (flags (fun _ => false)) [false, false, false, false, false]
  assertEqual "GA20 graph evaluation retains an unaffected component"
    (totals (fun n => n.val + 1), totals (fun n => if n.val = 0 then 10 else n.val + 1))
    ([1, 3, 4, 11, 5], [10, 12, 13, 29, 5])
  IO.println "All 20 NeumeCore Generic checks passed."

end NeumeCore.GenericChecks
