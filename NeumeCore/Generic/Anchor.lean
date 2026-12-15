import NeumeCore.Generic.PinBinding

/-!
# 与通道无关的锚点闭包

第五轮把「用户意图在什么条件下还能成立」从通道实现里拆出来。本模块只描述：

* `Description`：可保存的纯数据（解释器身份、语义版本、不可变捕获、策略参数）；
* `Interpreter` / `resolve`：实例边界把身份和版本解析成运行时求值器；
* `Closure` / `bind` / `evaluate`：绑定捕获后在显式上下文中求值；
* `Condition` / `Guarded`：有序保留子条件的合取、析取与强制门禁。

本模块不导入 SVS、Instances 或历史层，也不执行任何领域判定。
-/

set_option autoImplicit false

namespace NeumeCore.Generic.Anchor

open NeumeCore.Generic.PinBinding

-- ============================================================
-- 1. 保存的描述、解释器与运行时闭包
-- ============================================================

/-- 持久化描述：只有数据，没有函数地址、会话或临时坐标变换。 -/
structure Description (Capture : Type) where
  interpreter : String
  version : Nat
  capture : Capture
  deriving Repr, DecidableEq

/-- 已绑定捕获的运行时闭包；它只等待本次求值上下文。 -/
structure Closure (Context Outcome : Type) where
  run : Context → Outcome

/-- 一个已解析的求值器。`validate` 只检查捕获本身是否可解释。 -/
structure Interpreter (Capture Context Outcome : Type) where
  key : String
  version : Nat
  validate : Capture → Except String Unit
  evaluate : Capture → Context → Outcome

/-- 解析失败与领域证据严格分离，不能被解释成一次特征变化。 -/
inductive Error where
  | missingInterpreter (key : String)
  | duplicateInterpreter (key : String) (version : Nat)
  | unsupportedVersion (key : String) (version : Nat)
  | invalidCapture (key : String) (version : Nat) (detail : String)
  deriving Repr, DecidableEq

variable {Capture Context Outcome : Type}

/-- 精确按 `(key, version)` 查找；同 key 的其他版本不会回退使用。 -/
def resolve (registry : List (Interpreter Capture Context Outcome))
    (key : String) (version : Nat) :
    Except Error (Interpreter Capture Context Outcome) :=
  match registry.find? (fun item => item.key == key) with
  | none => .error (.missingInterpreter key)
  | some _ =>
      match registry.filter (fun item => item.key == key && item.version == version) with
      | [interpreter] => .ok interpreter
      | [] => .error (.unsupportedVersion key version)
      | _ => .error (.duplicateInterpreter key version)

/-- 唯一的绑定入口：解析解释器、校验捕获、固定捕获数据，产出闭包。 -/
def bind (registry : List (Interpreter Capture Context Outcome))
    (saved : Description Capture) :
    Except Error (Closure Context Outcome) := do
  let interpreter ← resolve registry saved.interpreter saved.version
  match interpreter.validate saved.capture with
  | .error detail => throw (.invalidCapture saved.interpreter saved.version detail)
  | .ok () => return { run := fun context => interpreter.evaluate saved.capture context }

/-- 求值 = 绑定后立即在该上下文运行；解析失败不产生任何领域证据。 -/
def evaluate (registry : List (Interpreter Capture Context Outcome))
    (saved : Description Capture) (context : Context) :
    Except Error Outcome := do
  let closure ← bind registry saved
  return closure.run context

theorem evaluate_eq_bind (registry : List (Interpreter Capture Context Outcome))
    (saved : Description Capture) (context : Context) :
    evaluate registry saved context =
      (bind registry saved).map (fun closure => closure.run context) := rfl

theorem evaluate_of_bind (registry : List (Interpreter Capture Context Outcome))
    (saved : Description Capture) (context : Context) (closure : Closure Context Outcome)
    (bound : bind registry saved = .ok closure) :
    evaluate registry saved context = .ok (closure.run context) := by
  rw [evaluate, bound]
  rfl

theorem bind_run_of_resolve (registry : List (Interpreter Capture Context Outcome))
    (saved : Description Capture) (interpreter : Interpreter Capture Context Outcome)
    (resolved : resolve registry saved.interpreter saved.version = .ok interpreter)
    (valid : interpreter.validate saved.capture = .ok ()) :
    bind registry saved =
      .ok { run := fun context => interpreter.evaluate saved.capture context } := by
  unfold bind
  rw [resolved]
  change (match interpreter.validate saved.capture with
    | Except.error detail =>
        (Except.error (.invalidCapture saved.interpreter saved.version detail) :
          Except Error (Closure Context Outcome))
    | Except.ok () =>
        Except.ok ({ run := fun context => interpreter.evaluate saved.capture context } :
          Closure Context Outcome)) = _
  rw [valid]

-- ============================================================
-- 2. 有序证据组合、门禁与优先级
-- ============================================================

/-- 由基础证据导出的可组合裁决；保留成功时的原位置与当前位置。 -/
inductive Verdict (Position : Type) where
  | missing (position : Position)
  | ambiguous (first second : Position) (rest : List Position)
  | needsRebind (position : Position)
  | inapplicable (position : Position)
  | matched (original position : Position)
  deriving Repr, DecidableEq

variable {Position Support Failure : Type}

def verdictOf : Evidence Position Support Failure → Verdict Position
  | .missing position => .missing position
  | .ambiguous first second rest => .ambiguous first second rest
  | .changed position _ _ => .needsRebind position
  | .rejected position _ => .inapplicable position
  | .matched original position _ _ => .matched original position

/-- 非空条件树。构造器要求至少一个子项，空组合在类型上不可表达。 -/
inductive Condition (Position Support Failure : Type) where
  | leaf (evidence : Evidence Position Support Failure)
  | allOf (first : Condition Position Support Failure)
      (rest : List (Condition Position Support Failure))
  | anyOf (first : Condition Position Support Failure)
      (rest : List (Condition Position Support Failure))
  deriving Repr

namespace Condition

/-- 先序保留全部叶子证据；无论成功失败都不在第一个子条件处停止收集。 -/
def evidence : Condition Position Support Failure → List (Evidence Position Support Failure)
  | .leaf item => [item]
  | .allOf first rest => first.evidence ++ rest.flatMap evidence
  | .anyOf first rest => first.evidence ++ rest.flatMap evidence

def children : Condition Position Support Failure →
    List (Condition Position Support Failure)
  | .leaf _ => []
  | .allOf first rest => first :: rest
  | .anyOf first rest => first :: rest

private def successes [DecidableEq Position] : List (Verdict Position) → List (Position × Position)
  | [] => []
  | .matched original position :: rest => (original, position) :: successes rest
  | _ :: rest => successes rest

private def distinctPositions [DecidableEq Position] (positions : List Position) : List Position :=
  positions.foldl (fun kept position => if kept.contains position then kept else kept ++ [position]) []

private def firstAmbiguous : List (Verdict Position) → Option (Verdict Position)
  | [] => none
  | .ambiguous first second rest :: _ => some (.ambiguous first second rest)
  | _ :: rest => firstAmbiguous rest

private def firstWith {α : Type} (pick : Verdict Position → Option α) :
    List (Verdict Position) → Option α
  | [] => none
  | verdict :: rest =>
      match pick verdict with
      | some value => some value
      | none => firstWith pick rest

/-- 失败优先级（各组合统一）：歧义 > 缺失 > 拒绝 > 需重绑。 -/
private def blockedBy : List (Verdict Position) → Option (Verdict Position) :=
  let priority : List (Verdict Position → Option (Verdict Position)) :=
    [fun
      | .ambiguous first second rest => some (.ambiguous first second rest)
      | _ => none,
     fun
      | .missing position => some (.missing position)
      | _ => none,
     fun
      | .inapplicable position => some (.inapplicable position)
      | _ => none,
     fun
      | .needsRebind position => some (.needsRebind position)
      | _ => none]
  fun verdicts => priority.findSome? (fun pick => firstWith pick verdicts)

private def successVerdict [DecidableEq Position] (verdicts : List (Verdict Position)) :
    Option (Verdict Position) :=
  let pairs := successes verdicts
  let positions := distinctPositions (pairs.map Prod.snd)
  match positions with
  | [] => none
  | [position] =>
      let firstOriginal := (pairs.head?.getD (position, position)).1
      let original := if pairs.all (fun pair => pair.1 == position) then position else firstOriginal
      some (.matched original position)
  | first :: second :: rest => some (.ambiguous first second rest)

/-- 组合摘要；叶子证据本身始终可由 `evidence` 完整读取。 -/
def summary [DecidableEq Position] : Condition Position Support Failure → Verdict Position
  | .leaf item => verdictOf item
  | .allOf first rest =>
      let verdicts := first.summary :: rest.map summary
      match blockedBy verdicts with
      | some blocked => blocked
      | none =>
      match successVerdict verdicts with
      | some success => success
      | none => first.summary
  | .anyOf first rest =>
      let verdicts := first.summary :: rest.map summary
      match firstAmbiguous verdicts with
      | some ambiguous => ambiguous
      | none =>
          match successVerdict verdicts with
          | some success => success
          | none => (blockedBy verdicts).getD first.summary

end Condition

namespace Verdict

/-- 位置投影只用于块摘要；完整证据仍由 `Condition.evidence` 保留。 -/
def position? : Verdict Position → Option Position
  | .matched _ position => some position
  | .missing position => some position
  | .ambiguous first .. => some first
  | .needsRebind position => some position
  | .inapplicable position => some position

end Verdict

/-- 强制门禁只允许叶子与合取；可绕过的 `AnyOf` 在类型上不能成为门禁。 -/
inductive Gate (Position Support Failure : Type) where
  | leaf (evidence : Evidence Position Support Failure)
  | allOf (first : Gate Position Support Failure)
      (rest : List (Gate Position Support Failure))
  deriving Repr

namespace Gate

def toCondition : Gate Position Support Failure → Condition Position Support Failure
  | .leaf evidence => .leaf evidence
  | .allOf first rest => .allOf first.toCondition (rest.map toCondition)

def evidence (gate : Gate Position Support Failure) :
    List (Evidence Position Support Failure) :=
  gate.toCondition.evidence

def summary [DecidableEq Position] (gate : Gate Position Support Failure) :
    Verdict Position :=
  gate.toCondition.summary

end Gate

/-- 强制门禁与可替代条件分开：门禁失败时，即使选择枝成功也不执行意图。 -/
structure Guarded (Position Support Failure : Type) where
  gate : Gate Position Support Failure
  choice : Option (Condition Position Support Failure) := none
  deriving Repr

namespace Guarded

/-- 门禁和选择枝的证据都保留，门禁失败也不会跳过对选择枝证据的收集。 -/
def evidence (guarded : Guarded Position Support Failure) :
    List (Evidence Position Support Failure) :=
  guarded.gate.evidence ++ (guarded.choice.map Condition.evidence).getD []

/-- 门禁结果优先；只有门禁成功时才看选择枝。选择枝不能绕过任何强制门禁。 -/
def summary [DecidableEq Position] (guarded : Guarded Position Support Failure) :
    Verdict Position :=
  match guarded.gate.summary with
  | .matched _ _ =>
      match guarded.choice with
      | none => guarded.gate.summary
      | some choice => choice.summary
  | blocked => blocked

/-- 是否可以执行该意图；组合摘要不以列表顺序挑中一个候选位置。 -/
def executes [DecidableEq Position] (guarded : Guarded Position Support Failure) : Bool :=
  match guarded.summary with
  | .matched .. => true
  | _ => false

end Guarded

end NeumeCore.Generic.Anchor
