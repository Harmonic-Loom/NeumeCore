import NeumeCore.Generic.StageGraph
import NeumeCore.Generic.ComputationViewLaws

set_option autoImplicit false

namespace NeumeCore.Generic

@[simp] theorem stageChain_size (stages : Nat) : (stageChain stages).size = stages + 1 := rfl

@[simp] theorem stageChain_parents_zero (stages : Nat) (h : 0 < stages + 1) :
    (stageChain stages).parents ⟨0, h⟩ = [] := by
  simp [stageChain]

@[simp] theorem stageChain_parents_succ (stages k : Nat) (hk : k + 1 < stages + 1) :
    (stageChain stages).parents ⟨k + 1, hk⟩ = [⟨k, by show k < stages + 1; omega⟩] := by
  simp [stageChain]

@[simp] theorem stageChain_attached_parents_zero {stages : Nat} {α : Type}
    (f : Fin (stages + 1) → α) (h : 0 < stages + 1) :
    ((stageChain stages).parents ⟨0, h⟩).attach.map (fun p => f p.val) = [] := by
  rw [stageChain_parents_zero]
  rfl

@[simp] theorem stageChain_attached_parents_succ {stages : Nat} {α : Type}
    (f : Fin (stages + 1) → α) (k : Nat) (hk : k + 1 < stages + 1) :
    ((stageChain stages).parents ⟨k + 1, hk⟩).attach.map (fun p => f p.val) =
      [f ⟨k, by show k < stages + 1; omega⟩] := by
  rw [stageChain_parents_succ]
  rfl

namespace StageSpec

variable {stages : Nat} {Context Facts Value Issue : Type}

/-- 宿主节点函数按定义满足投影分解契约。 -/
theorem host_realizes (spec : StageSpec stages Context Facts Value Issue) [DecidableEq Facts] :
    spec.view.Realizes spec.host := fun _ _ _ => rfl

/-- 计算视图在 DAG 上的求值与直接沿链递归的顺序参考语义一致。 -/
theorem view_run_eq_run (spec : StageSpec stages Context Facts Value Issue) [DecidableEq Facts]
    (ctx : Context) (node : Fin (stageChain stages).size) :
    spec.view.run ctx node = spec.run ctx node := by
  cases node with
  | mk val hval =>
      cases val with
      | zero =>
          rw [ComputationView.run, evaluate.eq_def, run]
          simp [view, stageChain]
          rfl
      | succ k =>
          rw [ComputationView.run, evaluate.eq_def, run]
          simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, ↓reduceDIte]
          change Candidate.verify (spec.check _) (spec.produce _ _
            [evaluate (stageChain stages) (spec.view.project ctx) spec.view.compute ⟨k, by omega⟩]) = _
          rw [← ComputationView.run, view_run_eq_run spec ctx ⟨k, by omega⟩]
          rfl
termination_by node.val
decreasing_by simp_all [stageChain]

/-- 宿主节点函数经 DAG 求值同样等于顺序参考语义。 -/
theorem evaluate_host_eq_run (spec : StageSpec stages Context Facts Value Issue) [DecidableEq Facts]
    (ctx : Context) (node : Fin (stageChain stages).size) :
    evaluate (stageChain stages) (fun _ => ctx) spec.host node = spec.run ctx node := by
  rw [ComputationView.evaluate_realizes spec.view spec.host spec.host_realizes]
  exact spec.view_run_eq_run ctx node

/-- 未被事实变化传播标记的节点，其顺序执行结果保持。 -/
theorem run_unaffected (spec : StageSpec stages Context Facts Value Issue) [DecidableEq Facts]
    (before after : Context) (node : Fin (stageChain stages).size)
    (h : affected (stageChain stages) (spec.view.changed before after) node = false) :
    spec.run before node = spec.run after node := by
  rw [← spec.view_run_eq_run, ← spec.view_run_eq_run]
  exact ComputationView.run_unaffected spec.view before after node h

/-- 若截至当前节点的全部事实投影均未改变，则该节点的候选与已验证结果保持。 -/
theorem run_eq_of_project_eq (spec : StageSpec stages Context Facts Value Issue)
    (before after : Context) (node : Fin (stageChain stages).size)
    (h : ∀ i, i.val ≤ node.val → spec.project before i = spec.project after i) :
    spec.run before node = spec.run after node := by
  rw [run, run]
  have hself := h node (Nat.le_refl _)
  split
  · next hpos =>
      have ih := spec.run_eq_of_project_eq before after ⟨node.val - 1, by omega⟩
        (fun i hi => h i (Nat.le_trans hi (Nat.sub_le _ _)))
      rw [hself, ih]
  · next => rw [hself]
termination_by node.val
decreasing_by omega

/-- 最终 `Result` 节点与顺序语义一致。 -/
theorem result_eq_run (spec : StageSpec stages Context Facts Value Issue) [DecidableEq Facts]
    (ctx : Context) :
    spec.result ctx = spec.run ctx ⟨stages, by show stages < stages + 1; omega⟩ :=
  spec.evaluate_host_eq_run ctx _

end StageSpec
end NeumeCore.Generic
