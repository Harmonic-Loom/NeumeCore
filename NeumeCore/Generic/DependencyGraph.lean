/-!
# 计算依赖图

节点以拓扑序编号，输入边只指向较早节点；因此可以按节点编号良基递归。
这是计算缓存失效的保守传播，不把可达性等同于用户意图失效。
-/

set_option autoImplicit false

namespace NeumeCore.Generic

/-- 有限 DAG；图在一次失效计算期间固定。 -/
structure DependencyGraph where
  size : Nat
  parents : Fin size → List (Fin size)
  earlier : ∀ node parent, parent ∈ parents node → parent.val < node.val

/-- 声明式失效关系：直接改变的节点及沿依赖边到达的节点。 -/
inductive Affected (g : DependencyGraph) (changed : Fin g.size → Bool) :
    Fin g.size → Prop where
  | direct (node : Fin g.size) : changed node = true → Affected g changed node
  | downstream (node parent : Fin g.size) :
      parent ∈ g.parents node → Affected g changed parent → Affected g changed node

/-- 无人为 fuel 的可执行传播；孤立节点只受自身变化影响。 -/
def affected (g : DependencyGraph) (changed : Fin g.size → Bool)
    (node : Fin g.size) : Bool :=
  changed node || (g.parents node).attach.any (fun parent => affected g changed parent.val)
termination_by node.val
decreasing_by exact g.earlier node parent.val parent.property

/-- 纯计算参考语义。每个节点只读取自己的外部输入和声明的父节点结果。
实际运行时可用拓扑遍历和缓存优化；这里不声称此递归实现具有线性复杂度。 -/
def evaluate {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value) (node : Fin g.size) : Value :=
  compute node (inputs node)
    ((g.parents node).attach.map (fun parent => evaluate g inputs compute parent.val))
termination_by node.val
decreasing_by exact g.earlier node parent.val parent.property

end NeumeCore.Generic
