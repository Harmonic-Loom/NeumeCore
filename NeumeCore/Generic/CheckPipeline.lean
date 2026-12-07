/-!
# 分阶段检查策略

此策略在静态门禁、解析、降低、现场检查之间规定控制流，不规定领域对象或格式。
每个回调为纯函数；Unit 参数明确将后续计算留在其对应分支内。
这不是“所有检查永不短路”的协议：静态失败和解析失败阻断后续阶段，
降低失败仍收集身份问题，降低成功才合并现场问题和身份问题。
-/

set_option autoImplicit false

namespace NeumeCore.Generic

inductive PipelineOutcome (Value Issue : Type) where
  | passed (value : Value)
  | failed (issues : List Issue)
  deriving Repr, DecidableEq

def PipelineOutcome.fold {Value Issue Result : Type}
    (passed : Value → Result) (failed : List Issue → Result) :
    PipelineOutcome Value Issue → Result
  | .passed value => passed value
  | .failed issues => failed issues

structure CheckPipeline (Resolved Value Issue LowerError : Type) where
  staticIssues : Unit → List Issue
  resolve : Unit → Except Issue Resolved
  lower : Resolved → Except LowerError Value
  lowerIssue : LowerError → Issue
  identityIssues : Unit → List Issue
  modelIssues : Value → List Issue

def runCheckPipeline {Resolved Value Issue LowerError : Type}
    (p : CheckPipeline Resolved Value Issue LowerError) : PipelineOutcome Value Issue :=
  let issues := p.staticIssues ()
  if !issues.isEmpty then .failed issues
  else
    match p.resolve () with
    | .error issue => .failed [issue]
    | .ok resolved =>
        match p.lower resolved with
        | .error err => .failed (p.lowerIssue err :: p.identityIssues ())
        | .ok value =>
            let issues := p.modelIssues value ++ p.identityIssues ()
            if issues.isEmpty then .passed value else .failed issues

end NeumeCore.Generic
