import NeumeCore.Checks.Support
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

open NeumeCore.CheckSupport renaming check → assertEqual
open NeumeCore.CheckSupport
open scoped NeumeCore.CheckSupport

open NeumeCore.Generic NeumeCore.Instances

private def score : ScoreAdapter.State :=
  { track := "track"
    note :=
      { id := "note"
        startTick := 0
        endTick := 480
        pitch := .midi 60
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

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String :=
  [ "score", "body", "bodyView", "scoreView", "bodyHost", "diamond", "pipeSpec",
    "pipeSpec.view", "cascade", "candidateCheck" ]

private def scoreBindStep (state : ScoreAdapter.State) (target : ScoreAdapter.Target) :
    IO (BoundIntent ScoreAdapter.Target ScoreRegionV1) :=
  step "NeumeCore.Generic.bind" ("score", state, target)
    (fun (_, state, target) => bind ScoreAdapter.dependencies state target)

private def scoreCheckStep (state : ScoreAdapter.State)
    (bound : BoundIntent ScoreAdapter.Target ScoreRegionV1) : IO CheckResult :=
  step "NeumeCore.Generic.check" ("score", state, bound)
    (fun (_, state, bound) => check ScoreAdapter.dependencies state bound)

private def bodyBindStep (state : BodyModel.Body) (intent : Nat) :
    IO (BoundIntent Nat Nat) :=
  step "NeumeCore.Generic.bind" ("body", state, intent)
    (fun (_, state, intent) => bind BodyModel.dependencies state intent)

private def bodyCheckStep (state : BodyModel.Body) (bound : BoundIntent Nat Nat) :
    IO CheckResult :=
  step "NeumeCore.Generic.check" ("body", state, bound)
    (fun (_, state, bound) => check BodyModel.dependencies state bound)

private def explicitStepStep (state : BodyModel.ExplicitState) (request : Nat) :
    IO (Except BodyModel.Failure BodyModel.ExplicitState) :=
  step "NeumeCore.Instances.BodyModel.explicitStep" (state, request)
    (fun (state, request) => BodyModel.explicitStep state request)

private def allocatedStepStep (state : BodyModel.AllocatedState) (request : Nat) :
    IO (Except BodyModel.Failure BodyModel.AllocatedState) :=
  step "NeumeCore.Instances.BodyModel.allocatedStep" (state, request)
    (fun (state, request) => BodyModel.allocatedStep state request)

private def executeAllAllocatedStep (state : BodyModel.AllocatedState) (actions : List Nat) :
    IO (Except BodyModel.Failure BodyModel.AllocatedState) :=
  step "NeumeCore.Generic.executeAll" ("allocatedImpl", state, actions)
    (fun (_, state, actions) => executeAll BodyModel.allocatedImpl state actions)

private def explicitObserveStep (state : BodyModel.ExplicitState) :
    IO (Except BodyModel.Failure Nat) :=
  step "NeumeCore.Instances.BodyModel.explicitObserver.observe" state
    (fun state => BodyModel.explicitObserver.observe state)

private def diamondInputsOf (name : String) : Fin 5 → Nat :=
  match name with
  | "plus1" => fun n => n.val + 1
  | _ => fun n => if n.val = 0 then 10 else n.val + 1

private def flagsOf (name : String) : List Bool :=
  let changed : Fin 5 → Bool :=
    match name with
    | "root" => fun n => n.val == 0
    | "leaf" => fun n => n.val == 3
    | "indep" => fun n => n.val == 4
    | _ => fun _ => false
  (List.finRange 5).map (affected diamond changed)

private def flagsStep (name : String) : IO (List Bool) :=
  step "NeumeCore.Generic.affected" ("diamond", name) (fun (_, name) => flagsOf name)

private def totalsOf (name : String) : List Nat :=
  (List.finRange 5).map
    (evaluate diamond (diamondInputsOf name) (fun _ input parents => input + parents.sum))

private def totalsStep (name : String) : IO (List Nat) :=
  step "NeumeCore.Generic.evaluate" ("diamond", name) (fun (_, name) => totalsOf name)

private def diamondEvaluateAllStep (inputName : String) : IO (List Nat) :=
  step "NeumeCore.Generic.evaluateAll" ("diamond", inputName)
    (fun (_, inputName) =>
      (evaluateAll diamond (diamondInputsOf inputName)
        (fun _ input parents => input + parents.sum)).toList)

private def basePipeline : CheckPipeline Nat Nat String String :=
  { staticIssues := fun _ => []
    resolve := fun _ => .ok 3
    lower := fun n => .ok (n + 1)
    lowerIssue := fun err => "lower:" ++ err
    identityIssues := fun _ => []
    modelIssues := fun _ => [] }

private def pipelineOf (name : String) : CheckPipeline Nat Nat String String :=
  match name with
  | "static" =>
      { basePipeline with
        staticIssues := fun _ => ["s1", "s2"]
        resolve := fun _ => .error "resolve"
        identityIssues := fun _ => ["identity"] }
  | "resolve" =>
      { basePipeline with
        resolve := fun _ => .error "resolve"
        identityIssues := fun _ => ["identity"] }
  | "lower" =>
      { basePipeline with
        lower := fun _ => .error "bad"
        identityIssues := fun _ => ["i1", "i2"]
        modelIssues := fun _ => ["model"] }
  | "model" =>
      { basePipeline with
        modelIssues := fun _ => ["m", "m"]
        identityIssues := fun _ => ["i1", "i2"] }
  | _ => basePipeline

private def pipelineStep (name : String) : IO (PipelineOutcome Nat String) :=
  step "NeumeCore.Generic.runCheckPipeline" name
    (fun name => runCheckPipeline (pipelineOf name))

private def replacePolicy : RepatchPolicy Nat Nat Nat Nat (Nat × Bool) String :=
  { attempt := fun n => if n = 0 then .error "zero" else .ok (n + 10)
    discard := id
    attachment := id
    succeeded := fun n _ => (n, true)
    degraded := fun n _ => (n, false) }

private def planStep (inputs : List Nat) : IO (RepatchBatch Nat Nat (Nat × Bool)) :=
  step "NeumeCore.Generic.planReplacements" inputs
    (fun inputs => planReplacements replacePolicy inputs)

private def replaceItemsStep (items discards attaches : List Nat) : IO (List Nat) :=
  step "NeumeCore.Generic.replaceItems" (items, discards, attaches)
    (fun (items, discards, attaches) => replaceItems id items discards attaches)

private def cascadeOf (name : String) : Cascade (Nat × List String) String :=
  let base : Cascade (Nat × List String) String :=
    { first := fun _ => .ok (2, [])
      prepare := fun p => (p.1 + 1, p.2)
      second := fun p => .ok (p.1 * 2, p.2)
      accept := fun _ result => result
      recover := fun p err => (p.1, p.2 ++ [err])
      finish := id }
  match name with
  | "secondFail" => { base with second := fun _ => .error "failed" }
  | "firstFail" => { base with first := fun _ => .error "first" }
  | _ => base

private def cascadeStep (name : String) : IO (Except String (Nat × List String)) :=
  step "NeumeCore.Generic.runCascade" name (fun name => runCascade (cascadeOf name))

private def cascadeGraphStep (name : String) : IO (Except String (Nat × List String)) :=
  step "NeumeCore.Generic.runCascadeGraph" name (fun name => runCascadeGraph (cascadeOf name))

private def cascadeFlagsStep (name : String) : IO (List Bool) :=
  step "NeumeCore.Generic.affected" ("cascade", name)
    (fun (_, name) =>
      let changed : Fin cascadeGraph.size → Bool :=
        match name with
        | "root" => fun n => n.val == 0
        | _ => fun n => n.val == 1
      (List.finRange cascadeGraph.size).map (affected cascadeGraph changed))

private def bodyFlagsOf (before after : BodyModel.ExplicitState) : List Bool :=
  (List.finRange ComputationExamples.graph.size).map
    (affected ComputationExamples.graph
      (ComputationExamples.bodyView.changed before after))

private def bodyFlagsStep (before after : BodyModel.ExplicitState) : IO (List Bool) :=
  step "NeumeCore.Generic.affected" ("bodyView", before, after)
    (fun (_, before, after) => bodyFlagsOf before after)

private def scoreFlagsStep (before after : ScoreAdapter.State) : IO (List Bool) :=
  step "NeumeCore.Generic.affected" ("scoreView", before, after)
    (fun (_, before, after) =>
      (List.finRange ComputationExamples.graph.size).map
        (affected ComputationExamples.graph
          (ComputationExamples.scoreView.changed before after)))

private def bodyViewRunStep (state : BodyModel.ExplicitState)
    (node : Fin ComputationExamples.graph.size) : IO Nat :=
  step "NeumeCore.Generic.ComputationView.run" ("bodyView", state, node)
    (fun (_, state, node) => ComputationExamples.bodyView.run state node)

private def bodyHostEvalStep (state : BodyModel.ExplicitState) : IO (List Nat) :=
  step "NeumeCore.Generic.evaluate" ("bodyHost", state)
    (fun (_, state) =>
      (List.finRange ComputationExamples.graph.size).map
        (evaluate ComputationExamples.graph (fun _ => state) ComputationExamples.bodyHost))

private def candidateCheckOf (name : String) : Nat → List String :=
  match name with
  | "tooBig" => fun n => if n > 10 then ["tooBig"] else []
  | _ => fun _ => []

private def promoteStep (c : Candidate Nat String) :
    IO (Except (List String) (Verified Nat)) :=
  step "NeumeCore.Generic.Candidate.promote" c (fun c => Candidate.promote c)

private def candidateVerifyStep (name : String) (c : Candidate Nat String) :
    IO (Except (List String) (Verified Nat)) :=
  step "NeumeCore.Generic.Candidate.verify" (name, c)
    (fun (name, c) => Candidate.verify (candidateCheckOf name) c)

private def pipeResultStep (ctx : PipeContext) : IO (StageOutcome Nat String) :=
  step "NeumeCore.Generic.StageSpec.result" ctx (fun ctx => pipeSpec.result ctx)

private def pipeRunStep (ctx : PipeContext) (node : Fin (stageChain 2).size) :
    IO (StageOutcome Nat String) :=
  step "NeumeCore.Generic.StageSpec.run" (ctx, node)
    (fun (ctx, node) => pipeSpec.run ctx node)

private def pipeViewRunStep (ctx : PipeContext) (node : Fin (stageChain 2).size) :
    IO (StageOutcome Nat String) :=
  step "NeumeCore.Generic.ComputationView.run" ("pipeSpec.view", ctx, node)
    (fun (_, ctx, node) => pipeSpec.view.run ctx node)

private def pipeFlagsStep (before after : PipeContext) : IO (List Bool) :=
  step "NeumeCore.Generic.affected" ("pipeSpec", before, after)
    (fun (_, before, after) => pipeFlags before after)

private def pipeEvaluateAllStep (ctx : PipeContext) :
    IO (List (StageOutcome Nat String)) :=
  step "NeumeCore.Generic.evaluateAll" ("pipeSpec", ctx)
    (fun (_, ctx) =>
      (evaluateAll (stageChain 2) (fun _ => ctx) pipeSpec.host).toList)

private def pipeFactsDigest : PipeFacts → Nat
  | .base n => 3 * n
  | .factor n => 3 * n + 1
  | .output offset strict => 1000 + 3 * offset + (if strict then 2 else 0)

private def pipePolicy : CachePolicy 2 PipeContext PipeFacts Nat String Nat Nat :=
  { implId := fun n => s!"v1:stage{n.val}"
    digestFacts := pipeFactsDigest
    digestValue := id
    digestIssues := fun errs => 100 + errs.length
    projectOpts := fun ctx n => if n.val = 1 then ctx.factor else 0
    digestOpts := id }

private def cachePolicyOf (name : String) :
    CachePolicy 2 PipeContext PipeFacts Nat String Nat Nat :=
  match name with
  | "v2" => { pipePolicy with implId := fun n => s!"v2:stage{n.val}" }
  | _ => pipePolicy

private def cachedRunStep (policyName : String) (ctx : PipeContext)
    (node : Fin (stageChain 2).size) (cache : CacheState Nat Nat String) :
    IO (StageOutcome Nat String × CacheState Nat Nat String × Bool) :=
  step "NeumeCore.Generic.cachedRun" (policyName, ctx, node, cache)
    (fun (policyName, ctx, node, cache) =>
      cachedRun pipeSpec (cachePolicyOf policyName) ctx node cache)

def run : IO Unit := do
  let target : ScoreAdapter.Target := ("track", "note")
  let bound ← scoreBindStep score target
  let ga01 ← scoreCheckStep score bound
  assertEqual "GA01 existing score identity accepted"
    ga01 .accepted
  let scoreEdited : ScoreAdapter.State :=
    { score with note :=
      { score.note with
        lyric := some "lu"
        pitch := .midi 72
        startTick := 960
        endTick := 1440 } }
  let ga02 ← scoreCheckStep scoreEdited bound
  assertEqual "GA02 lyric/pitch/absolute time edits preserve score identity"
    ga02 .accepted
  let ga03 ← scoreCheckStep { score with track := "other" } bound
  assertEqual "GA03 track identity change conflicts"
    ga03 .baseChanged
  let ga04 ← scoreCheckStep
    { score with note := { score.note with id := "other" } } bound
  assertEqual "GA04 note identity change conflicts"
    ga04 .baseChanged
  let wrongBound ← scoreBindStep score ("track", "missing")
  let ga05 ← scoreCheckStep score wrongBound
  assertEqual "GA05 rebinding does not validate a wrong target"
    ga05 .inapplicable

  let explicit : BodyModel.ExplicitState := ⟨⟨10, 2⟩, "kept"⟩
  let allocated : BodyModel.AllocatedState := ⟨8, 2⟩
  let ga06 ← explicitStepStep explicit 7
  assertEqual "GA06 explicit state fulfills request and preserves annotation"
    (ga06.toOption) (some ⟨⟨10, 7⟩, "kept"⟩)
  let ga07 ← allocatedStepStep allocated 7
  assertEqual "GA07 alternate representation preserves total capacity"
    (ga07.toOption) (some ⟨3, 7⟩)
  let ga08a ← explicitStepStep explicit 10
  let ga08b ← allocatedStepStep allocated 10
  assertEqual "GA08 both representations accept the exact resource boundary"
    ((ga08a.toOption.map BodyModel.ExplicitState.body),
      (ga08b.toOption.map BodyModel.decode))
    (some ⟨10, 10⟩, some ⟨10, 10⟩)
  let ga09a ← explicitStepStep explicit 11
  let ga09b ← allocatedStepStep allocated 11
  assertEqual "GA09 both representations reject over-capacity requests"
    ((ga09a.toOption), (ga09b.toOption)) (none, none)
  let ga10 ← allocatedStepStep allocated 0
  assertEqual "GA10 alternate representation releases all allocated resource"
    (ga10.toOption) (some ⟨10, 0⟩)
  let ga11 ← executeAllAllocatedStep allocated [7, 3, 9]
  assertEqual "GA11 sequential implementation follows intent order"
    (ga11.toOption) (some ⟨1, 9⟩)
  let ga12 ← executeAllAllocatedStep allocated [7, 11, 3]
  assertEqual "GA12 failing sequence does not return a successful final state"
    (ga12.toOption) none

  let bodyBound ← bodyBindStep explicit.body 7
  let ga13Check ← bodyCheckStep ⟨10, 9⟩ bodyBound
  let ga13Observe ← explicitObserveStep ⟨⟨10, 9⟩, ""⟩
  assertEqual "GA13 changed body output does not invalidate the same feasible intent"
    (ga13Check, ga13Observe.toOption)
    (.accepted, some 9)
  let ga14 ← bodyCheckStep ⟨6, 2⟩ bodyBound
  assertEqual "GA14 capacity change requires new binding"
    ga14 .baseChanged
  let rebind15 ← bodyBindStep ⟨6, 2⟩ 7
  let ga15 ← bodyCheckStep ⟨6, 2⟩ rebind15
  assertEqual "GA15 rebinding cannot make an impossible intent feasible"
    ga15 .inapplicable

  let ga16 ← flagsStep "root"
  assertEqual "GA16 diamond root change reaches both branches and their join"
    ga16 [true, true, true, true, false]
  let ga17 ← flagsStep "leaf"
  assertEqual "GA17 leaf change does not propagate backwards"
    ga17 [false, false, false, true, false]
  let ga18 ← flagsStep "indep"
  assertEqual "GA18 independent component does not invalidate the diamond"
    ga18 [false, false, false, false, true]
  let ga19 ← flagsStep "none"
  assertEqual "GA19 no changed inputs gives no invalidation"
    ga19 [false, false, false, false, false]
  let ga20a ← totalsStep "plus1"
  let ga20b ← totalsStep "root10"
  assertEqual "GA20 graph evaluation retains an unaffected component"
    (ga20a, ga20b)
    ([1, 3, 4, 11, 5], [10, 12, 13, 29, 5])
  let ga21 ← pipelineStep "base"
  assertEqual "GA21 non-SVS check pipeline accepts clean stages"
    ga21 (.passed 4)
  let ga22 ← pipelineStep "static"
  assertEqual "GA22 static gate keeps every static issue and blocks later stages"
    ga22 (.failed ["s1", "s2"])
  let ga23 ← pipelineStep "resolve"
  assertEqual "GA23 resolution failure preserves existing stage precedence"
    ga23 (.failed ["resolve"])
  let ga24 ← pipelineStep "lower"
  assertEqual "GA24 lowering failure still collects all identity issues"
    ga24 (.failed ["lower:bad", "i1", "i2"] : PipelineOutcome Nat String)
  let ga25 ← pipelineStep "model"
  assertEqual "GA25 final report preserves model and identity order including duplicates"
    ga25 (.failed ["m", "m", "i1", "i2"])
  let ga26 ← planStep [2, 0, 3]
  assertEqual "GA26 mixed replacement plans continue after a failed item"
    ga26 ⟨[2, 3], [12, 13], [(2, true), (0, false), (3, true)]⟩
  let ga27 ← planStep [0, 0]
  assertEqual "GA27 all degraded retains reports but produces no edits"
    ga27 ⟨[], [], [(0, false), (0, false)]⟩
  let ga28 ← replaceItemsStep [1, 2, 3, 2, 4] [2] [9, 8]
  assertEqual "GA28 batch replacement preserves survivor order"
    ga28 [1, 3, 4, 9, 8]
  let ga29 ← cascadeStep "base"
  assertEqual "GA29 cascade second stage consumes prepared first result"
    ga29.toOption (some (6, []))
  let ga30 ← cascadeStep "secondFail"
  assertEqual "GA30 cascade downstream failure preserves prepared upstream work"
    ga30.toOption (some (3, ["failed"]))
  let ga31 ← cascadeStep "firstFail"
  assertEqual "GA31 cascade upstream failure does not manufacture a result"
    ga31.toOption none
  let ga32 ← cascadeGraphStep "base"
  assertEqual "GA32 graph consumes prepared upstream result"
    ga32.toOption (some (6, []))
  let ga33 ← cascadeGraphStep "secondFail"
  assertEqual "GA33 graph downstream failure preserves upstream work"
    ga33.toOption (some (3, ["failed"]))
  let ga34 ← cascadeGraphStep "firstFail"
  assertEqual "GA34 graph upstream failure retains original error"
    (match ga34 with
      | .error err => err
      | .ok _ => "unexpected success") "first"
  let ga35 ← cascadeFlagsStep "root"
  assertEqual "GA35 graph upstream invalidation reaches both stages"
    ga35 [true, true]
  let ga36 ← cascadeFlagsStep "leaf"
  assertEqual "GA36 graph downstream invalidation preserves upstream"
    ga36 [false, true]
  let bodyNext : BodyModel.ExplicitState := { explicit with body := ⟨10, 9⟩ }
  let ga37 ← bodyFlagsStep explicit bodyNext
  assertEqual "GA37 drive facts propagate while capacity computation stays valid"
    ga37 [true, true, false]
  let ga38a ← bodyViewRunStep explicit ⟨1, by decide⟩
  let ga38b ← bodyViewRunStep bodyNext ⟨1, by decide⟩
  let ga38c ← bodyCheckStep bodyNext.body bodyBound
  assertEqual "GA38 computed result changes while bound intent remains accepted"
    (ga38a, ga38b, ga38c) (2, 9, .accepted)
  let ga39 ← bodyFlagsStep explicit { explicit with annotation := "edited" }
  assertEqual "GA39 annotation edit changes no computational facts"
    ga39 [false, false, false]
  let lessCapacity : BodyModel.ExplicitState := { explicit with body := ⟨6, 2⟩ }
  let ga40a ← bodyFlagsStep explicit lessCapacity
  let ga40b ← bodyCheckStep lessCapacity.body bodyBound
  assertEqual "GA40 binding conflicts without invalidating drive computation"
    (ga40a, ga40b)
    ([false, false, true], .baseChanged)
  let scoreNext : ScoreAdapter.State := { score with note := { score.note with pitch := .midi 72 } }
  let ga41a ← scoreFlagsStep score scoreNext
  let ga41b ← scoreCheckStep scoreNext bound
  assertEqual "GA41 score pitch computation changes without invalidating score identity"
    (ga41a, ga41b) ([true, true, false], .accepted)
  let moved : ScoreAdapter.State := { score with track := "other" }
  let ga42a ← scoreFlagsStep score moved
  let ga42b ← scoreCheckStep moved bound
  assertEqual "GA42 identity conflict does not invalidate unrelated computations"
    (ga42a, ga42b) ([false, false, false], .baseChanged)
  let ga43 ← bodyHostEvalStep bodyNext
  assertEqual "GA43 host computation reads the declared facts and parent results"
    ga43 [9, 9, 10]

  let ga44 ← promoteStep ⟨7, []⟩
  assertEqual "GA44 clean candidate promotes to verified"
    ga44 (.ok ⟨7⟩)
  let ga45 ← promoteStep ⟨7, ["conflict"]⟩
  assertEqual "GA45 conflicted candidate is never promoted to verified"
    ga45 (.error ["conflict"])
  let ga46 ← candidateVerifyStep "tooBig" ⟨12, []⟩
  assertEqual "GA46 gate check can reject an otherwise clean candidate"
    ga46 (.error ["tooBig"])
  let ctx0 : PipeContext := ⟨3, 4, 2, false⟩
  let ga47 ← pipeResultStep ctx0
  assertEqual "GA47 three-node stage chain computes final Result through verified parents"
    ga47 (.ok ⟨26⟩)
  let ga48a ← pipeRunStep ctx0 ⟨0, by decide⟩
  let ga48b ← pipeRunStep ctx0 ⟨1, by decide⟩
  let ga48c ← pipeRunStep ctx0 ⟨2, by decide⟩
  let ga48v0 ← pipeViewRunStep ctx0 ⟨0, by decide⟩
  let ga48v1 ← pipeViewRunStep ctx0 ⟨1, by decide⟩
  let ga48v2 ← pipeViewRunStep ctx0 ⟨2, by decide⟩
  assertEqual "GA48 sequential reference and DAG view agree on every node"
    ([ga48a, ga48b, ga48c], [ga48v0, ga48v1, ga48v2])
    ([.ok ⟨6⟩, .ok ⟨24⟩, .ok ⟨26⟩], [.ok ⟨6⟩, .ok ⟨24⟩, .ok ⟨26⟩])
  let ctxOffset := { ctx0 with offset := 5 }
  let ga49a ← pipeFlagsStep ctx0 ctxOffset
  let ga49b ← pipeResultStep ctx0
  let ga49c ← pipeResultStep ctxOffset
  assertEqual "GA49 result-only fact edit invalidates only the Result node"
    (ga49a, ga49b, ga49c)
    ([false, false, true], .ok ⟨26⟩, .ok ⟨29⟩)
  let ga50a ← pipeRunStep ctx0 ⟨1, by decide⟩
  let ga50b ← pipeRunStep ctxOffset ⟨1, by decide⟩
  let ga50c ← pipeRunStep ctx0 ⟨0, by decide⟩
  let ga50d ← pipeRunStep ctxOffset ⟨0, by decide⟩
  assertEqual "GA50 upstream verified artifacts are reused when only Result facts change"
    (decide (ga50a = ga50b), decide (ga50c = ga50d))
    (true, true)
  let ctxFactor := { ctx0 with factor := 5 }
  let ga51a ← pipeFlagsStep ctx0 ctxFactor
  let ga51b ← pipeRunStep ctxFactor ⟨0, by decide⟩
  let ga51c ← pipeResultStep ctxFactor
  assertEqual "GA51 middle-stage fact edit preserves stage zero and recomputes downstream"
    (ga51a, ga51b, ga51c)
    ([false, true, true], .ok ⟨6⟩, .ok ⟨32⟩)
  let ctxStrict := { ctx0 with strict := true }
  let ga52a ← pipeFlagsStep ctx0 ctxStrict
  let ga52b ← pipeRunStep ctxStrict ⟨1, by decide⟩
  let ga52c ← pipeResultStep ctxStrict
  assertEqual "GA52 strict Result candidate is rejected without invalidating verified upstream"
    (ga52a, ga52b, ga52c)
    ([false, false, true], .ok ⟨24⟩, .error ["tooLarge"])
  let ga53 ← pipeResultStep { ctx0 with base := 20 }
  assertEqual "GA53 overflow candidate is rejected by the result verification gate"
    ga53 (.error ["overflow"] : StageOutcome Nat String)
  let ga54a ← diamondEvaluateAllStep "root10"
  let ga54b ← totalsStep "root10"
  assertEqual "GA54 single-pass topological evaluation agrees with recursive evaluate on diamond"
    (ga54a, ga54b)
    ([10, 12, 13, 29, 5], [10, 12, 13, 29, 5])
  let ga55 ← pipeEvaluateAllStep ctx0
  assertEqual "GA55 single-pass topological evaluation agrees with stage view on chain"
    ga55
    [.ok ⟨6⟩, .ok ⟨24⟩, .ok ⟨26⟩]

  let emptyCache : CacheState Nat Nat String := { storeId := "s1" }
  let firstRun ← cachedRunStep "v1" ctx0 ⟨2, by decide⟩ emptyCache
  assertEqual "GA56 first cached run matches fresh result and reports a miss"
    (firstRun.1, firstRun.2.2) (.ok ⟨26⟩, false)
  let secondRun ← cachedRunStep "v1" ctx0 ⟨2, by decide⟩ firstRun.2.1
  assertEqual "GA57 second cached run on identical context hits the cache"
    (secondRun.1, secondRun.2.2) (.ok ⟨26⟩, true)
  let ga58a ← cachedRunStep "v1" ctxOffset ⟨1, by decide⟩ firstRun.2.1
  let ga58b ← cachedRunStep "v1" ctxOffset ⟨2, by decide⟩ firstRun.2.1
  assertEqual "GA58 result-only fact edit reuses verified upstream via cache hit"
    (ga58a.2.2, ga58b.1)
    (true, .ok ⟨29⟩)
  let ga59a ← cachedRunStep "v1" ctxFactor ⟨0, by decide⟩ firstRun.2.1
  let ga59b ← cachedRunStep "v1" ctxFactor ⟨2, by decide⟩ firstRun.2.1
  assertEqual "GA59 middle-stage fact edit keeps stage zero cached but recomputes result"
    (ga59a.2.2, ga59b.1)
    (true, .ok ⟨32⟩)
  let evicted : CacheState Nat Nat String :=
    { firstRun.2.1 with blobs := { entries := firstRun.2.1.blobs.entries.filter (fun e => e.1 != 24) } }
  let ga60a ← cachedRunStep "v1" ctx0 ⟨1, by decide⟩ evicted
  let ga60b ← cachedRunStep "v1" ctx0 ⟨1, by decide⟩ evicted
  assertEqual "GA60 evicted upstream blob forces loud miss and recomputes from intact inputs"
    (ga60a.2.2, ga60b.1)
    (false, .ok ⟨24⟩)
  let ga61 ← cachedRunStep "v2" ctx0 ⟨2, by decide⟩ firstRun.2.1
  assertEqual "GA61 model implementation version change bypasses stale cache"
    ga61.2.2 false
  IO.println s!"All {← NeumeCore.CheckSupport.suiteCount} NeumeCore Generic checks passed."

end NeumeCore.GenericChecks
