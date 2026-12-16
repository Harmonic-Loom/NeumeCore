import NeumeCore.Checks.Conformance.Recorder

/-
# NeumeCore.Checks.Support

检查套件共用的断言与解包工具。断言与调用记录委托给
`NeumeCore.Checks.Conformance.Recorder`：导出关闭时行为与原先完全一致，
导出开启时每条断言与它经过的内核调用会被记录成 conformance vector。
-/
set_option autoImplicit false

namespace NeumeCore.CheckSupport

scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok left, .ok right =>
      if heq : left = right then
        isTrue (by cases heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .error left, .error right =>
      if heq : left = right then
        isTrue (by cases heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- 断言 `actual = expected`；失败时报告期望值与实际值。 -/
def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit :=
  NeumeCore.Conformance.check name actual expected

/-- 布尔断言：用于无法写成等式的场景。 -/
def checkBool (name : String) (passed : Bool) : IO Unit :=
  NeumeCore.Conformance.checkBool name passed

/-- 记录一次内核调用 `f args`（`args` 为纯数据），返回调用结果。 -/
def step {α β : Type} [Repr α] [Repr β] (op : String) (args : α) (f : α → β) : IO β :=
  NeumeCore.Conformance.step op args f

/-- 单次内核调用的向量：`f args` 必须等于 `expected`。 -/
def vec {α β : Type} [Repr α] [Repr β] [DecidableEq β]
    (name : String) (op : String) (args : α) (f : α → β) (expected : β) : IO Unit :=
  NeumeCore.Conformance.vec name op args f expected

/-- 当前套件已通过的断言数（由记录器计数，不再手写）。 -/
def suiteCount : IO Nat := NeumeCore.Conformance.suiteCount

def unwrapOk {ε α : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok a => pure a
  | .error e => throw (IO.Error.userError s!"{label}: unexpected error {repr e}")

end NeumeCore.CheckSupport
