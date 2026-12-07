import NeumeCore.Instances.BodyModelLaws
import NeumeCore.Instances.ScoreAdapterLaws
import NeumeCore.Generic.DependencyGraphLaws
import NeumeCore.Generic.CheckPipelineLaws
import NeumeCore.Generic.RepatchLaws
import NeumeCore.Generic.CascadeLaws
import NeumeCore.Generic.CascadeGraphLaws
import NeumeCore.Instances.ComputationExamples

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
  let stages : CheckPipeline Nat Nat String String :=
    { staticIssues := fun _ => []
      resolve := fun _ => .ok 3
      lower := fun n => .ok (n + 1)
      lowerIssue := fun err => "lower:" ++ err
      identityIssues := fun _ => []
      modelIssues := fun _ => [] }
  assertEqual "GA21 non-SVS check pipeline accepts clean stages"
    (runCheckPipeline stages) (.passed 4)
  assertEqual "GA22 static gate keeps every static issue and blocks later stages"
    (runCheckPipeline { stages with staticIssues := fun _ => ["s1", "s2"], resolve := fun _ => .error "resolve", identityIssues := fun _ => ["identity"] })
    (.failed ["s1", "s2"])
  assertEqual "GA23 resolution failure preserves existing stage precedence"
    (runCheckPipeline { stages with resolve := fun _ => .error "resolve", identityIssues := fun _ => ["identity"] }) (.failed ["resolve"])
  assertEqual "GA24 lowering failure still collects all identity issues"
    (runCheckPipeline { stages with lower := fun _ => .error "bad", identityIssues := fun _ => ["i1", "i2"], modelIssues := fun _ => ["model"] })
    (.failed ["lower:bad", "i1", "i2"] : PipelineOutcome Nat String)
  assertEqual "GA25 final report preserves model and identity order including duplicates"
    (runCheckPipeline { stages with modelIssues := fun _ => ["m", "m"], identityIssues := fun _ => ["i1", "i2"] }) (.failed ["m", "m", "i1", "i2"])
  let policy : RepatchPolicy Nat Nat Nat Nat (Nat × Bool) String :=
    { attempt := fun n => if n = 0 then .error "zero" else .ok (n + 10)
      discard := id
      attachment := id
      succeeded := fun n _ => (n, true)
      degraded := fun n _ => (n, false) }
  assertEqual "GA26 mixed replacement plans continue after a failed item"
    (planReplacements policy [2, 0, 3]) ⟨[2, 3], [12, 13], [(2, true), (0, false), (3, true)]⟩
  assertEqual "GA27 all degraded retains reports but produces no edits"
    (planReplacements policy [0, 0]) ⟨[], [], [(0, false), (0, false)]⟩
  assertEqual "GA28 batch replacement preserves survivor order"
    (replaceItems id [1, 2, 3, 2, 4] [2] [9, 8]) [1, 3, 4, 9, 8]
  let cascade : Cascade (Nat × List String) String :=
    { first := fun _ => .ok (2, [])
      prepare := fun p => (p.1 + 1, p.2)
      second := fun p => .ok (p.1 * 2, p.2)
      accept := fun _ result => result
      recover := fun p err => (p.1, p.2 ++ [err])
      finish := id }
  assertEqual "GA29 cascade second stage consumes prepared first result"
    (runCascade cascade).toOption (some (6, []))
  assertEqual "GA30 cascade downstream failure preserves prepared upstream work"
    (runCascade { cascade with second := fun _ => .error "failed" }).toOption
    (some (3, ["failed"]))
  assertEqual "GA31 cascade upstream failure does not manufacture a result"
    (runCascade { cascade with first := fun _ => .error "first" }).toOption none
  assertEqual "GA32 graph consumes prepared upstream result"
    (runCascadeGraph cascade).toOption (some (6, []))
  assertEqual "GA33 graph downstream failure preserves upstream work"
    (runCascadeGraph { cascade with second := fun _ => .error "failed" }).toOption
    (some (3, ["failed"]))
  assertEqual "GA34 graph upstream failure retains original error"
    (match runCascadeGraph { cascade with first := fun _ => .error "first" } with
      | .error err => err
      | .ok _ => "unexpected success") "first"
  assertEqual "GA35 graph upstream invalidation reaches both stages"
    ((List.finRange cascadeGraph.size).map (affected cascadeGraph (fun n => n.val == 0)))
    [true, true]
  assertEqual "GA36 graph downstream invalidation preserves upstream"
    ((List.finRange cascadeGraph.size).map (affected cascadeGraph (fun n => n.val == 1)))
    [false, true]
  let bodyNext : BodyModel.ExplicitState := { explicit with body := ⟨10, 9⟩ }
  let bodyFlags := fun before after => (List.finRange ComputationExamples.graph.size).map
    (affected ComputationExamples.graph (ComputationExamples.bodyView.changed before after))
  assertEqual "GA37 drive facts propagate while capacity computation stays valid"
    (bodyFlags explicit bodyNext) [true, true, false]
  assertEqual "GA38 computed result changes while bound intent remains accepted"
    (ComputationExamples.bodyView.run explicit ⟨1, by decide⟩,
      ComputationExamples.bodyView.run bodyNext ⟨1, by decide⟩,
      check BodyModel.dependencies bodyNext.body bodyBound) (2, 9, .accepted)
  assertEqual "GA39 annotation edit changes no computational facts"
    (bodyFlags explicit { explicit with annotation := "edited" }) [false, false, false]
  let lessCapacity : BodyModel.ExplicitState := { explicit with body := ⟨6, 2⟩ }
  assertEqual "GA40 binding conflicts without invalidating drive computation"
    (bodyFlags explicit lessCapacity, check BodyModel.dependencies lessCapacity.body bodyBound)
    ([false, false, true], .baseChanged)
  let scoreNext : ScoreAdapter.State := { score with note := { score.note with pitch := 72 } }
  assertEqual "GA41 score pitch computation changes without invalidating score identity"
    ((List.finRange ComputationExamples.graph.size).map
      (affected ComputationExamples.graph (ComputationExamples.scoreView.changed score scoreNext)),
      check ScoreAdapter.dependencies scoreNext bound) ([true, true, false], .accepted)
  let moved : ScoreAdapter.State := { score with track := "other" }
  assertEqual "GA42 identity conflict does not invalidate unrelated computations"
    ((List.finRange ComputationExamples.graph.size).map
      (affected ComputationExamples.graph (ComputationExamples.scoreView.changed score moved)),
      check ScoreAdapter.dependencies moved bound) ([false, false, false], .baseChanged)
  assertEqual "GA43 host computation reads the declared facts and parent results"
    ((List.finRange ComputationExamples.graph.size).map
      (evaluate ComputationExamples.graph (fun _ => bodyNext) ComputationExamples.bodyHost))
    [9, 9, 10]
  IO.println "All 43 NeumeCore Generic checks passed."

end NeumeCore.GenericChecks
