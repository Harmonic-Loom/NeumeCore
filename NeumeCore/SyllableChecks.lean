import NeumeCore.SyllableLaws

/-!
# NeumeCore.SyllableChecks

D1 可执行场景矩阵：与 `Neume.Syllable` 的 Elixir 测试逐类对照，并补上
连续序号、删头迁移和嵌套拆分的完整列表等式。
-/

set_option autoImplicit false

namespace NeumeCore.SyllableChecks

open NeumeCore

private def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def note (id : ElemId) (startTick endTick : Nat) (flagged : Bool := false) : SyllableItem :=
  { id := id, startTick := startTick, endTick := endTick, flagged := flagged }

private def member (id headId : ElemId) (memberIndex : Nat)
    (isContinuation : Bool := false) : Membership :=
  { id := id, headId := headId, memberIndex := memberIndex, isContinuation := isContinuation }

def run : IO Unit := do
  check "D01a empty input" (deriveGroups []) []

  check "D01b unflagged notes are independent heads"
    (deriveGroups [note "a" 0 480, note "b" 480 960])
    [member "a" "a" 0, member "b" "b" 0]

  check "D01c first-note flag is ignored"
    (deriveGroups [note "b" 480 960 true, note "c" 960 1440 true])
    [member "b" "b" 0, member "c" "b" 1 true]

  check "D01d three-note contiguous melisma"
    (deriveGroups [note "a" 0 480, note "b" 480 960 true, note "c" 960 1440 true])
    [member "a" "a" 0, member "b" "a" 1 true, member "c" "a" 2 true]

  check "D01e continuation follows the current group head"
    (deriveGroups
      [note "a" 0 480, note "b" 480 720 true,
        note "x" 720 960, note "c" 960 1200 true])
    [member "a" "a" 0, member "b" "a" 1 true,
      member "x" "x" 0, member "c" "x" 1 true]

  check "D01f deleting a head promotes and renumbers its run"
    (deriveGroups [note "b" 480 960 true, note "c" 960 1440 true, note "d" 1440 1920 true])
    [member "b" "b" 0, member "c" "b" 1 true, member "d" "b" 2 true]

  check "D01g a gap silently breaks the continuation flag"
    (deriveGroups [note "a" 0 480, note "b" 960 1440 true])
    [member "a" "a" 0, member "b" "b" 0]

  check "D01h continuation after an ordinary middle note joins that head"
    (deriveGroups [note "a" 0 480, note "x" 480 720, note "b" 720 960 true])
    [member "a" "a" 0, member "x" "x" 0, member "b" "x" 1 true]

  check "D01i split right child joins the left child's existing group"
    (deriveGroups [note "a" 0 240, note "left" 240 480 true, note "right" 480 720 true])
    [member "a" "a" 0, member "left" "a" 1 true, member "right" "a" 2 true]

  check "D01j nested splits produce a three-member group"
    (deriveGroups
      [note "x" 0 120, note "a" 240 480,
        note "b" 480 600 true, note "c" 600 720 true])
    [member "x" "x" 0, member "a" "a" 0,
      member "b" "a" 1 true, member "c" "a" 2 true]

  IO.println "All 10 NeumeCore Syllable checks passed."

end NeumeCore.SyllableChecks
