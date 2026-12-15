import NeumeCore.Generic.Cascade
import NeumeCore.Generic.DependencyGraph

/-! 两阶段级联的固定 DAG 实例。节点 0 产生准备后的成果，节点 1 消费它并恢复或完成。
领域负载与恢复策略仍由 Cascade 提供；此图不规定任何 SVS 通道。 -/
set_option autoImplicit false
namespace NeumeCore.Generic

def cascadeGraph : DependencyGraph := stageChain 1

/-- 策略是显式节点输入。非单父节点分支只使函数全定义；该图的节点 1 不会进入它。 -/
def cascadeCompute {P E : Type} (node : Fin cascadeGraph.size) (c : Cascade P E)
    (parents : List (Except E P)) : Except E P :=
  if node.val = 0 then
    (c.first ()).map c.prepare
  else
    match parents with
    | [upstream] => c.complete upstream
    | _ => c.first ()

def runCascadeGraph {P E : Type} (c : Cascade P E) : Except E P :=
  evaluate cascadeGraph (fun _ => c) cascadeCompute ⟨1, by decide⟩

end NeumeCore.Generic
