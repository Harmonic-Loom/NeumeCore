import NeumeCore.Generic.ComputationView
import NeumeCore.Generic.DependencyGraphLaws

set_option autoImplicit false
namespace NeumeCore.Generic.ComputationView

theorem changed_false_iff {g : DependencyGraph} {C F V : Type} [DecidableEq F]
    (view : ComputationView g C F V) (before after : C) (node : Fin g.size) :
    view.changed before after node = false ↔ view.project before node = view.project after node := by
  simp [changed]

/-- 由事实差异生成变化集合，无需维护编辑种类到阶段的影响矩阵。 -/
theorem run_unaffected {g : DependencyGraph} {C F V : Type} [DecidableEq F]
    (view : ComputationView g C F V) (before after : C) (node : Fin g.size)
    (h : affected g (view.changed before after) node = false) :
    view.run before node = view.run after node :=
  evaluate_unaffected g _ _ view.compute _
    (fun n hn => (changed_false_iff view before after n).mp hn) node h

/-- 宿主逐节点符合投影契约，则整个图的求值符合公共计算视图。 -/
theorem evaluate_realizes {g : DependencyGraph} {C F V : Type}
    (view : ComputationView g C F V) (host : Fin g.size → C → List V → V)
    (realizes : view.Realizes host) (context : C) (node : Fin g.size) :
    evaluate g (fun _ => context) host node = view.run context node := by
  unfold run
  rw [evaluate, evaluate, realizes]
  congr 1
  apply List.map_congr_left
  intro parent _
  exact evaluate_realizes view host realizes context parent.val
termination_by node.val
decreasing_by exact g.earlier node parent.val parent.property

theorem host_unaffected {g : DependencyGraph} {C F V : Type} [DecidableEq F]
    (view : ComputationView g C F V) (host : Fin g.size → C → List V → V)
    (realizes : view.Realizes host) (before after : C) (node : Fin g.size)
    (h : affected g (view.changed before after) node = false) :
    evaluate g (fun _ => before) host node = evaluate g (fun _ => after) host node := by
  rw [evaluate_realizes view host realizes, evaluate_realizes view host realizes]
  exact run_unaffected view before after node h

end NeumeCore.Generic.ComputationView
