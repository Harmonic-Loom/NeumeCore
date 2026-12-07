import NeumeCore.SVS.PhonologyRefLaws

/-!
# NeumeCore.PhonologyRefChecks

D3 可执行矩阵：stable unit/segment ref、四级解析失败、删头与出缝后的机械
重定向，以及 anchor 缺失和音素缩短时的确定性失败。
-/

set_option autoImplicit false

namespace NeumeCore.PhonologyRefChecks

open NeumeCore

local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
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

private def ref (unit : UnitRef) (member index : Nat) : SegmentRef :=
  { unit := unit, member := member, index := index }

private def notes : List SyllableItem :=
  [note "a" 0 480, note "b" 480 960 true, note "c" 960 1440 true, note "d" 1920 2400]

private def deletedNotes : List SyllableItem :=
  [note "b" 480 960 true, note "c" 960 1440 true, note "d" 1920 2400]

private def movedNotes : List SyllableItem :=
  [note "a" 0 480, note "b" 480 960 true, note "c" 1500 1980 true, note "d" 1920 2400]

private def oracle : NotePhonemes String
  | "a" => some ["l", "a"]
  | "b" => some ["a"]
  | "c" => some ["a"]
  | "d" => some ["m", "i"]
  | _ => none

private def missingD : NotePhonemes String
  | "d" => none
  | noteId => oracle noteId

private def shortenedC : NotePhonemes String
  | "c" => some []
  | noteId => oracle noteId

private def units := unitsFromGroups (deriveGroups notes)
private def deletedUnits := unitsFromGroups (deriveGroups deletedNotes)
private def movedUnits := unitsFromGroups (deriveGroups movedNotes)

def run : IO Unit := do
  check "D03a units collect members in member-index order" units
    [("a", ["a", "b", "c"]), ("d", ["d"])]

  check "D03b segmentOf projects unit/member/index"
    (segmentOf (member "c" "a" 2 true) 0) (ref "a" 2 0)

  check "D03c resolve a head phoneme" (resolve (ref "a" 0 0) units oracle) (.ok "l")
  check "D03d resolve a continuation phoneme" (resolve (ref "a" 2 0) units oracle) (.ok "a")
  check "D03e resolve an independent unit" (resolve (ref "d" 0 1) units oracle) (.ok "i")

  check "D03f unknown unit is a tagged failure"
    (resolve (ref "zzz" 0 0) units oracle) (.error (ref "zzz" 0 0))
  check "D03g member overflow is a tagged failure"
    (resolve (ref "a" 3 0) units oracle) (.error (ref "a" 3 0))
  check "D03h missing note phonemes are a tagged failure"
    (resolve (ref "d" 0 0) units missingD) (.error (ref "d" 0 0))
  check "D03i phoneme index overflow is a tagged failure"
    (resolve (ref "a" 1 1) units oracle) (.error (ref "a" 1 1))

  let deletedMemberships := deriveGroups deletedNotes
  let oldRef := ref "a" 2 0
  let deletedRedirect := redirect "c" deletedMemberships oldRef
  let deletedResolution :=
    match deletedRedirect with
    | some newRef => resolve newRef deletedUnits oracle
    | none => .error oldRef
  check "D03j deleting a head invalidates old ref and redirect preserves target"
    (resolve oldRef deletedUnits oracle, deletedRedirect, deletedResolution)
    (.error oldRef, some (ref "b" 1 0), .ok "a")

  let movedMemberships := deriveGroups movedNotes
  let movedRedirect := redirect "c" movedMemberships oldRef
  let movedResolution :=
    match movedRedirect with
    | some newRef => resolve newRef movedUnits oracle
    | none => .error oldRef
  check "D03k gap promotion redirects unit/member and preserves index"
    (movedRedirect, movedResolution) (some (ref "c" 0 0), .ok "a")

  check "D03l missing redirect anchor returns none"
    (redirect "missing" deletedMemberships oldRef) none

  let shortenedResolution :=
    match deletedRedirect with
    | some newRef => resolve newRef deletedUnits shortenedC
    | none => .error oldRef
  check "D03m shortened phonemes fail after redirect instead of guessing"
    (deletedRedirect, shortenedResolution)
    (some (ref "b" 1 0), .error (ref "b" 1 0))

  IO.println "All 13 NeumeCore PhonologyRef checks passed."

end NeumeCore.PhonologyRefChecks
