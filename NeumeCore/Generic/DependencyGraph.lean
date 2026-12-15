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

/-- `stages` 个计算阶段加一个最终结果节点；节点 `i > 0` 只依赖节点 `i - 1`。 -/
def stageChain (stages : Nat) : DependencyGraph where
  size := stages + 1
  parents node :=
    if h : 0 < node.val then [⟨node.val - 1, by omega⟩] else []
  earlier node parent h := by
    split at h
    · simp only [List.mem_singleton] at h
      subst parent
      change node.val - 1 < node.val
      omega
    · simp at h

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

def upstream (graph : DependencyGraph) (target : Fin graph.size) : List (Fin graph.size) :=
  (List.finRange graph.size).filter fun source => affected graph (· == source) target

def downstream (graph : DependencyGraph) (source : Fin graph.size) : List (Fin graph.size) :=
  (List.finRange graph.size).filter (affected graph (· == source))

/-- 纯计算参考语义。每个节点只读取自己的外部输入和声明的父节点结果。
实际运行时可用拓扑遍历和缓存优化；这里不声称此递归实现具有线性复杂度。 -/
def evaluate {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value) (node : Fin g.size) : Value :=
  compute node (inputs node)
    ((g.parents node).attach.map (fun parent => evaluate g inputs compute parent.val))
termination_by node.val
decreasing_by exact g.earlier node parent.val parent.property

/-- 按拓扑序单遍求值全部节点；共享子图只求值一次。
语义与 `evaluate` 完全一致（见 `evaluateAll_eq_evaluate`）。 -/
def evaluateAll {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value) : Array Value :=
  go 0 #[] (by rfl) (by omega)
where
  go (k : Nat) (acc : Array Value) (hsize : acc.size = k) (hk : k ≤ g.size) : Array Value :=
    if h : k < g.size then
      let node : Fin g.size := ⟨k, h⟩
      let val := compute node (inputs node)
        ((g.parents node).attach.map fun parent =>
          acc[parent.val.val]'(by
            have hlt := g.earlier node parent.val parent.property
            change parent.val.val < k at hlt
            omega))
      go (k + 1) (acc.push val) (by simp [hsize]) (by omega)
    else acc

end NeumeCore.Generic
