import NeumeCore.Checks.Support
import NeumeCore.SVS.SyllableLaws

/-!
# NeumeCore.SyllableChecks

D1 可执行场景矩阵：与上游实现的音节测试逐类对照，并补上
连续序号、删头迁移和嵌套拆分的完整列表等式。
-/

set_option autoImplicit false

namespace NeumeCore.SyllableChecks

open NeumeCore.CheckSupport

open NeumeCore

private def note (id : ElemId) (startTick endTick : Nat) (flagged : Bool := false) : SyllableItem :=
  { id := id, startTick := startTick, endTick := endTick, flagged := flagged }

private def member (id headId : ElemId) (memberIndex : Nat)
    (isContinuation : Bool := false) : Membership :=
  { id := id, headId := headId, memberIndex := memberIndex, isContinuation := isContinuation }

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  vec "D01a empty input" "NeumeCore.deriveGroups" [] deriveGroups []

  vec "D01b unflagged notes are independent heads" "NeumeCore.deriveGroups"
    [note "a" 0 480, note "b" 480 960] deriveGroups
    [member "a" "a" 0, member "b" "b" 0]

  vec "D01c first-note flag is ignored" "NeumeCore.deriveGroups"
    [note "b" 480 960 true, note "c" 960 1440 true] deriveGroups
    [member "b" "b" 0, member "c" "b" 1 true]

  vec "D01d three-note contiguous melisma" "NeumeCore.deriveGroups"
    [note "a" 0 480, note "b" 480 960 true, note "c" 960 1440 true] deriveGroups
    [member "a" "a" 0, member "b" "a" 1 true, member "c" "a" 2 true]

  vec "D01e continuation follows the current group head" "NeumeCore.deriveGroups"
    [note "a" 0 480, note "b" 480 720 true,
      note "x" 720 960, note "c" 960 1200 true] deriveGroups
    [member "a" "a" 0, member "b" "a" 1 true,
      member "x" "x" 0, member "c" "x" 1 true]

  vec "D01f deleting a head promotes and renumbers its run" "NeumeCore.deriveGroups"
    [note "b" 480 960 true, note "c" 960 1440 true, note "d" 1440 1920 true] deriveGroups
    [member "b" "b" 0, member "c" "b" 1 true, member "d" "b" 2 true]

  vec "D01g a gap silently breaks the continuation flag" "NeumeCore.deriveGroups"
    [note "a" 0 480, note "b" 960 1440 true] deriveGroups
    [member "a" "a" 0, member "b" "b" 0]

  vec "D01h continuation after an ordinary middle note joins that head" "NeumeCore.deriveGroups"
    [note "a" 0 480, note "x" 480 720, note "b" 720 960 true] deriveGroups
    [member "a" "a" 0, member "x" "x" 0, member "b" "x" 1 true]

  vec "D01i split right child joins the left child's existing group" "NeumeCore.deriveGroups"
    [note "a" 0 240, note "left" 240 480 true, note "right" 480 720 true] deriveGroups
    [member "a" "a" 0, member "left" "a" 1 true, member "right" "a" 2 true]

  vec "D01j nested splits produce a three-member group" "NeumeCore.deriveGroups"
    [note "x" 0 120, note "a" 240 480,
      note "b" 480 600 true, note "c" 600 720 true] deriveGroups
    [member "x" "x" 0, member "a" "a" 0,
      member "b" "a" 1 true, member "c" "a" 2 true]

  IO.println s!"All {← suiteCount} NeumeCore Syllable checks passed."

end NeumeCore.SyllableChecks
