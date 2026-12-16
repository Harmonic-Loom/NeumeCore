import NeumeCore.Checks.Support
import NeumeCore.SVS.PhonologyRefLaws

/-!
# NeumeCore.PhonologyRefChecks

D3 可执行矩阵：stable unit/segment ref、四级解析失败、删头与出缝后的机械
重定向，以及 anchor 缺失和音素缩短时的确定性失败。
-/

set_option autoImplicit false

namespace NeumeCore.PhonologyRefChecks

open NeumeCore.CheckSupport

open NeumeCore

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

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["oracle", "missingD", "shortenedC"]

def run : IO Unit := do
  -- 派生表在 run 内以 step 记录，保证每次内核调用都进入 conformance vector。
  let groups ← step "NeumeCore.deriveGroups" notes deriveGroups
  let units ← step "NeumeCore.unitsFromGroups" groups unitsFromGroups
  let deletedGroups ← step "NeumeCore.deriveGroups" deletedNotes deriveGroups
  let deletedUnits ← step "NeumeCore.unitsFromGroups" deletedGroups unitsFromGroups
  let movedGroups ← step "NeumeCore.deriveGroups" movedNotes deriveGroups
  let movedUnits ← step "NeumeCore.unitsFromGroups" movedGroups unitsFromGroups

  check "D03a units collect members in member-index order" units
    [("a", ["a", "b", "c"]), ("d", ["d"])]

  vec "D03b segmentOf projects unit/member/index" "NeumeCore.segmentOf"
    (member "c" "a" 2 true, 0) (fun (membership, index) => segmentOf membership index)
    (ref "a" 2 0)

  vec "D03c resolve a head phoneme" "NeumeCore.resolve" (ref "a" 0 0, units)
    (fun (r, u) => resolve r u oracle) (.ok "l")
  vec "D03d resolve a continuation phoneme" "NeumeCore.resolve" (ref "a" 2 0, units)
    (fun (r, u) => resolve r u oracle) (.ok "a")
  vec "D03e resolve an independent unit" "NeumeCore.resolve" (ref "d" 0 1, units)
    (fun (r, u) => resolve r u oracle) (.ok "i")

  vec "D03f unknown unit is a tagged failure" "NeumeCore.resolve" (ref "zzz" 0 0, units)
    (fun (r, u) => resolve r u oracle) (.error (ref "zzz" 0 0))
  vec "D03g member overflow is a tagged failure" "NeumeCore.resolve" (ref "a" 3 0, units)
    (fun (r, u) => resolve r u oracle) (.error (ref "a" 3 0))
  vec "D03h missing note phonemes are a tagged failure" "NeumeCore.resolve"
    (ref "d" 0 0, units) (fun (r, u) => resolve r u missingD) (.error (ref "d" 0 0))
  vec "D03i phoneme index overflow is a tagged failure" "NeumeCore.resolve"
    (ref "a" 1 1, units) (fun (r, u) => resolve r u oracle) (.error (ref "a" 1 1))

  let deletedMemberships ← step "NeumeCore.deriveGroups" deletedNotes deriveGroups
  let oldRef := ref "a" 2 0
  let deletedRedirect ← step "NeumeCore.redirect" ("c", deletedMemberships, oldRef)
    (fun (anchor, memberships, r) => redirect anchor memberships r)
  let deletedResolution ←
    match deletedRedirect with
    | some newRef =>
        step "NeumeCore.resolve" (newRef, deletedUnits) (fun (r, u) => resolve r u oracle)
    | none => pure (.error oldRef)
  let oldResolution ← step "NeumeCore.resolve" (oldRef, deletedUnits)
    (fun (r, u) => resolve r u oracle)
  check "D03j deleting a head invalidates old ref and redirect preserves target"
    (oldResolution, deletedRedirect, deletedResolution)
    (.error oldRef, some (ref "b" 1 0), .ok "a")

  let movedMemberships ← step "NeumeCore.deriveGroups" movedNotes deriveGroups
  let movedRedirect ← step "NeumeCore.redirect" ("c", movedMemberships, oldRef)
    (fun (anchor, memberships, r) => redirect anchor memberships r)
  let movedResolution ←
    match movedRedirect with
    | some newRef =>
        step "NeumeCore.resolve" (newRef, movedUnits) (fun (r, u) => resolve r u oracle)
    | none => pure (.error oldRef)
  check "D03k gap promotion redirects unit/member and preserves index"
    (movedRedirect, movedResolution) (some (ref "c" 0 0), .ok "a")

  vec "D03l missing redirect anchor returns none" "NeumeCore.redirect"
    ("missing", deletedMemberships, oldRef)
    (fun (anchor, memberships, r) => redirect anchor memberships r) none

  let shortenedResolution ←
    match deletedRedirect with
    | some newRef =>
        step "NeumeCore.resolve" (newRef, deletedUnits) (fun (r, u) => resolve r u shortenedC)
    | none => pure (.error oldRef)
  check "D03m shortened phonemes fail after redirect instead of guessing"
    (deletedRedirect, shortenedResolution)
    (some (ref "b" 1 0), .error (ref "b" 1 0))

  IO.println s!"All {← suiteCount} NeumeCore PhonologyRef checks passed."

end NeumeCore.PhonologyRefChecks
