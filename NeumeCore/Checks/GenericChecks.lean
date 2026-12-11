import NeumeCore.Instances.BodyModelLaws
import NeumeCore.Instances.ScoreAdapterLaws
import NeumeCore.Generic.DependencyGraphLaws
import NeumeCore.Generic.CheckPipelineLaws
import NeumeCore.Generic.RepatchLaws
import NeumeCore.Generic.CascadeLaws
import NeumeCore.Generic.CascadeGraphLaws
import NeumeCore.Generic.StageGraphLaws
import NeumeCore.Generic.ContentCacheLaws
import NeumeCore.Instances.ComputationExamples

set_option autoImplicit false

namespace NeumeCore.GenericChecks

open NeumeCore.Generic NeumeCore.Instances

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok left, .ok right =>
      if heq : left = right then
        isTrue (by subst heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .error left, .error right =>
      if heq : left = right then
        isTrue (by subst heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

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

private structure PipeContext where
  base : Nat
  factor : Nat
  offset : Nat
  strict : Bool
  deriving Repr, DecidableEq

private inductive PipeFacts where
  | base (n : Nat)
  | factor (n : Nat)
  | output (offset : Nat) (strict : Bool)
  deriving Repr, DecidableEq

/-- 非领域链式算例：0 计算 `2 * base`，1 计算 `prev * factor`，
2（Result 节点）计算 `prev + offset` 并按 `strict` 标记过大候选；门禁另拒绝 `> 100`。 -/
private def pipeSpec : StageSpec 2 PipeContext PipeFacts Nat String where
  project ctx node :=
    if node.val = 0 then .base ctx.base
    else if node.val = 1 then .factor ctx.factor
    else .output ctx.offset ctx.strict
  produce node fact parents :=
    if node.val = 0 then
      match fact with
      | .base n => ⟨n * 2, []⟩
      | _ => ⟨0, ["badFacts"]⟩
    else
      match parents, fact with
      | [.ok prev], .factor f => ⟨prev.value * f, []⟩
      | [.ok prev], .output offset strict =>
          ⟨prev.value + offset, if strict && prev.value + offset > 20 then ["tooLarge"] else []⟩
      | [.error errs], _ => ⟨0, errs⟩
      | _, _ => ⟨0, ["badParent"]⟩
  check node value :=
    if node.val = 2 && value > 100 then ["overflow"] else []

private def pipeFlags (before after : PipeContext) : List Bool :=
  (List.finRange (stageChain 2).size).map
    (affected (stageChain 2) (pipeSpec.view.changed before after))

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

  assertEqual "GA44 clean candidate promotes to verified"
    (Candidate.promote ⟨7, []⟩ : Except (List String) (Verified Nat)) (.ok ⟨7⟩)
  assertEqual "GA45 conflicted candidate is never promoted to verified"
    (Candidate.promote ⟨7, ["conflict"]⟩ : Except (List String) (Verified Nat))
    (.error ["conflict"])
  assertEqual "GA46 gate check can reject an otherwise clean candidate"
    (Candidate.verify (fun n => if n > 10 then ["tooBig"] else []) ⟨12, []⟩)
    (.error ["tooBig"] : Except (List String) (Verified Nat))
  let ctx0 : PipeContext := ⟨3, 4, 2, false⟩
  assertEqual "GA47 three-node stage chain computes final Result through verified parents"
    (pipeSpec.result ctx0) (.ok ⟨26⟩)
  assertEqual "GA48 sequential reference and DAG view agree on every node"
    ((List.finRange (stageChain 2).size).map (pipeSpec.run ctx0),
      (List.finRange (stageChain 2).size).map (pipeSpec.view.run ctx0))
    ([.ok ⟨6⟩, .ok ⟨24⟩, .ok ⟨26⟩], [.ok ⟨6⟩, .ok ⟨24⟩, .ok ⟨26⟩])
  let ctxOffset := { ctx0 with offset := 5 }
  assertEqual "GA49 result-only fact edit invalidates only the Result node"
    (pipeFlags ctx0 ctxOffset, pipeSpec.result ctx0, pipeSpec.result ctxOffset)
    ([false, false, true], .ok ⟨26⟩, .ok ⟨29⟩)
  assertEqual "GA50 upstream verified artifacts are reused when only Result facts change"
    (decide (pipeSpec.run ctx0 ⟨1, by decide⟩ = pipeSpec.run ctxOffset ⟨1, by decide⟩),
      decide (pipeSpec.run ctx0 ⟨0, by decide⟩ = pipeSpec.run ctxOffset ⟨0, by decide⟩))
    (true, true)
  let ctxFactor := { ctx0 with factor := 5 }
  assertEqual "GA51 middle-stage fact edit preserves stage zero and recomputes downstream"
    (pipeFlags ctx0 ctxFactor, pipeSpec.run ctxFactor ⟨0, by decide⟩, pipeSpec.result ctxFactor)
    ([false, true, true], .ok ⟨6⟩, .ok ⟨32⟩)
  assertEqual "GA52 strict Result candidate is rejected without invalidating verified upstream"
    (pipeFlags ctx0 { ctx0 with strict := true },
      pipeSpec.run { ctx0 with strict := true } ⟨1, by decide⟩,
      pipeSpec.result { ctx0 with strict := true })
    ([false, false, true], .ok ⟨24⟩, .error ["tooLarge"])
  assertEqual "GA53 overflow candidate is rejected by the result verification gate"
    (pipeSpec.result { ctx0 with base := 20 }) (.error ["overflow"] : StageOutcome Nat String)
  let diamondInputs : Fin 5 → Nat := fun n => if n.val = 0 then 10 else n.val + 1
  assertEqual "GA54 single-pass topological evaluation agrees with recursive evaluate on diamond"
    ((evaluateAll diamond diamondInputs (fun _ input parents => input + parents.sum)).toList,
      totals diamondInputs)
    ([10, 12, 13, 29, 5], [10, 12, 13, 29, 5])
  assertEqual "GA55 single-pass topological evaluation agrees with stage view on chain"
    (evaluateAll (stageChain 2) (fun _ => ctx0) pipeSpec.host).toList
    [.ok ⟨6⟩, .ok ⟨24⟩, .ok ⟨26⟩]

  let pipeFactsDigest : PipeFacts → Nat
    | .base n => 3 * n
    | .factor n => 3 * n + 1
    | .output offset strict => 1000 + 3 * offset + (if strict then 2 else 0)
  let pipePolicy : CachePolicy 2 PipeContext PipeFacts Nat String Nat Nat :=
    { implId := fun n => s!"v1:stage{n.val}"
      digestFacts := pipeFactsDigest
      digestValue := id
      digestIssues := fun errs => 100 + errs.length
      projectOpts := fun ctx n => if n.val = 1 then ctx.factor else 0
      digestOpts := id }
  let emptyCache : CacheState Nat Nat String := { storeId := "s1" }
  let firstRun := cachedRun pipeSpec pipePolicy ctx0 ⟨2, by decide⟩ emptyCache
  assertEqual "GA56 first cached run matches fresh result and reports a miss"
    (firstRun.1, firstRun.2.2) (.ok ⟨26⟩, false)
  let secondRun := cachedRun pipeSpec pipePolicy ctx0 ⟨2, by decide⟩ firstRun.2.1
  assertEqual "GA57 second cached run on identical context hits the cache"
    (secondRun.1, secondRun.2.2) (.ok ⟨26⟩, true)
  assertEqual "GA58 result-only fact edit reuses verified upstream via cache hit"
    (cachedRun pipeSpec pipePolicy ctxOffset ⟨1, by decide⟩ firstRun.2.1 |>.2.2,
      cachedRun pipeSpec pipePolicy ctxOffset ⟨2, by decide⟩ firstRun.2.1 |>.1)
    (true, .ok ⟨29⟩)
  assertEqual "GA59 middle-stage fact edit keeps stage zero cached but recomputes result"
    (cachedRun pipeSpec pipePolicy ctxFactor ⟨0, by decide⟩ firstRun.2.1 |>.2.2,
      cachedRun pipeSpec pipePolicy ctxFactor ⟨2, by decide⟩ firstRun.2.1 |>.1)
    (true, .ok ⟨32⟩)
  let evicted : CacheState Nat Nat String :=
    { firstRun.2.1 with blobs := { entries := firstRun.2.1.blobs.entries.filter (fun e => e.1 != 24) } }
  assertEqual "GA60 evicted upstream blob forces loud miss and recomputes from intact inputs"
    (cachedRun pipeSpec pipePolicy ctx0 ⟨1, by decide⟩ evicted |>.2.2,
      cachedRun pipeSpec pipePolicy ctx0 ⟨1, by decide⟩ evicted |>.1)
    (false, .ok ⟨24⟩)
  let v2Policy := { pipePolicy with implId := fun n => s!"v2:stage{n.val}" }
  assertEqual "GA61 model implementation version change bypasses stale cache"
    (cachedRun pipeSpec v2Policy ctx0 ⟨2, by decide⟩ firstRun.2.1 |>.2.2) false
  IO.println "All 61 NeumeCore Generic checks passed."

end NeumeCore.GenericChecks
