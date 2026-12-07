import NeumeCore.Generic.DependencyGraph

/-! 上下文到计算事实的投影。不规定编辑种类、模型阶段或意图适用性。 -/
set_option autoImplicit false
namespace NeumeCore.Generic

/-- compute 只能读取投影事实和父节点成果；版本与随机性若影响结果，也须显式提供。 -/
structure ComputationView (g : DependencyGraph) (Context Facts Value : Type) where
  project : Context → Fin g.size → Facts
  compute : Fin g.size → Facts → List Value → Value

namespace ComputationView

def changed {g : DependencyGraph} {C F V : Type} [DecidableEq F]
    (view : ComputationView g C F V) (before after : C) (node : Fin g.size) : Bool :=
  decide (view.project before node ≠ view.project after node)

def run {g : DependencyGraph} {C F V : Type}
    (view : ComputationView g C F V) (context : C) (node : Fin g.size) : V :=
  evaluate g (view.project context) view.compute node

/-- 可读取完整上下文的宿主计算，必须证明它经过声明的投影分解。
这是实现方的证明义务，不是根据依赖声明自动成立的假设。 -/
def Realizes {g : DependencyGraph} {C F V : Type}
    (view : ComputationView g C F V) (host : Fin g.size → C → List V → V) : Prop :=
  ∀ node context parents,
    host node context parents = view.compute node (view.project context node) parents

end ComputationView
end NeumeCore.Generic
