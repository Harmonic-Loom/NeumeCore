import NeumeCore.Generic.Artifact
import NeumeCore.Generic.ComputationView

/-!
# 多阶段计算链

将任意固定数量的计算阶段与最终结果节点组成 `0 → 1 → … → stages` 的 DAG。
每个阶段独立投影事实、产生候选并执行验证门禁；最终结果也是图中的显式节点。
本模块不规定任何领域阶段、负载类型或恢复策略。
-/
set_option autoImplicit false

namespace NeumeCore.Generic

/-- 节点在 DAG 中的输出：要么是通过门禁的已验证产物，要么是被拒绝的问题列表。 -/
abbrev StageOutcome (Value Issue : Type) := Except (List Issue) (Verified Value)

/-- 多阶段计算规约：每个节点独立声明事实投影、候选生成与验证门禁。 -/
structure StageSpec (stages : Nat) (Context Facts Value Issue : Type) where
  project : Context → Fin (stageChain stages).size → Facts
  produce : Fin (stageChain stages).size → Facts →
    List (StageOutcome Value Issue) → Candidate Value Issue
  check : Fin (stageChain stages).size → Value → List Issue

namespace StageSpec

variable {stages : Nat} {Context Facts Value Issue : Type}

def step (spec : StageSpec stages Context Facts Value Issue)
    (node : Fin (stageChain stages).size) (facts : Facts)
    (parents : List (StageOutcome Value Issue)) : StageOutcome Value Issue :=
  Candidate.verify (spec.check node) (spec.produce node facts parents)

/-- 将阶段规约直接视为计算视图；事实变化即可驱动保守失效传播。 -/
def view [DecidableEq Facts] (spec : StageSpec stages Context Facts Value Issue) :
    ComputationView (stageChain stages) Context Facts (StageOutcome Value Issue) where
  project := spec.project
  compute := spec.step

/-- 读取完整上下文的宿主节点函数。 -/
def host (spec : StageSpec stages Context Facts Value Issue)
    (node : Fin (stageChain stages).size) (ctx : Context)
    (parents : List (StageOutcome Value Issue)) : StageOutcome Value Issue :=
  spec.step node (spec.project ctx node) parents

/-- 顺序参考语义：不经过图求值器，直接沿链递归。 -/
def run (spec : StageSpec stages Context Facts Value Issue) (ctx : Context)
    (node : Fin (stageChain stages).size) : StageOutcome Value Issue :=
  if h : 0 < node.val then
    let prev := spec.run ctx ⟨node.val - 1, by omega⟩
    spec.host node ctx [prev]
  else
    spec.host node ctx []
termination_by node.val
decreasing_by omega

/-- 查询最终 `Result` 节点。 -/
def result (spec : StageSpec stages Context Facts Value Issue) (ctx : Context) :
    StageOutcome Value Issue :=
  evaluate (stageChain stages) (fun _ => ctx) spec.host ⟨stages, by show stages < stages + 1; omega⟩

end StageSpec
end NeumeCore.Generic
