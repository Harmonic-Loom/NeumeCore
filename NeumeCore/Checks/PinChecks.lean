import NeumeCore.SVS.PinLaws

/-!
# NeumeCore.PinChecks

D4 可执行生存矩阵：carrier 分派、三类底料爆炸半径、世代/probe/fallback、
note_tick lowering 与 Coconut Resolve 的 probe 放行。
-/

set_option autoImplicit false

namespace NeumeCore.PinChecks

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

private def note (id : ElemId) (lyric : String) : PinNote :=
  { id := id
    startTick := 0
    endTick := 480
    pitch := 60
    lyric := some lyric
    explicitPhonemes := none
    melismaFlag := false }

private def membership (id headId : ElemId) (memberIndex : Nat)
    (isContinuation : Bool := false) : Membership :=
  { id := id, headId := headId, memberIndex := memberIndex, isContinuation := isContinuation }

private def noteA := note "a" "la"
private def noteB : PinNote :=
  { note "b" "ignored" with startTick := 480, endTick := 960, melismaFlag := true }
private def memberA := membership "a" "a" 0
private def memberB := membership "b" "a" 1 true
private def groupMembers := [noteA, noteB]
private def coBase := derivePhonemeCorrespondenceV1 "track" noteB memberB groupMembers (some "ph/1")

private abbrev TestWS := Workspace String String String String
private abbrev TestPatch := EditPatch String

private def testWs : TestWS := Workspace.empty "ws" "" ""

private def testPatch : TestPatch :=
  { id := some "p1"
    trackId := "track"
    anchor := .ordinal { refs := ["a"], atVersion := 0 }
    channel := "pitch"
    baseDigest := "stale"
    payload := "points" }

private def testProjection : TestWS → TestPatch → Except String String :=
  fun _ _ => .error "projection must not run"

private def testTarget : TestPatch → String → List (Resolve.PortRef String String × String) :=
  fun _ payload => [({ node := "a", port := "pitch" }, payload)]

private def testSpec := pinChannelSpec testProjection testTarget

def run : IO Unit := do
  check "D04a legacy pitch descriptor" (describe .pitchPointsV1)
    ⟨.pitchPointsV1, .pinInputV1, .score⟩
  check "D04b score pitch v2 descriptor" (describe .scorePitchV2)
    ⟨.scorePitchV2, .scoreRegionV1, .score⟩
  check "D04c phoneme duration v2 descriptor" (describe .phonemeDurationV2)
    ⟨.phonemeDurationV2, .phonemeCorrespondenceV1, .correspondence⟩
  check "D04d model output descriptor carries no runtime identity" (describe .modelOutputV1)
    ⟨.modelOutputV1, .modelOutputBaseV1, .modelOutput⟩

  let scoreBase := deriveScoreRegionV1 "track" noteA
  check "D04e score base ignores lyric and explicit phonemes"
    (deriveScoreRegionV1 "track"
      { noteA with lyric := some "mi", explicitPhonemes := some [("zh", "m"), ("zh", "i")] })
    scoreBase
  check "D04f score base ignores pitch and absolute drag"
    (deriveScoreRegionV1 "track"
      { noteA with pitch := 72, startTick := 960, endTick := 1440 })
    scoreBase
  check "D04g score base detects track and note origin changes"
    (deriveScoreRegionV1 "other" noteA != scoreBase,
      deriveScoreRegionV1 "track" { noteA with id := "absorbed" } != scoreBase)
    (true, true)

  check "D04h correspondence ignores pitch and drag for every member"
    (derivePhonemeCorrespondenceV1 "track"
      { noteB with pitch := 72, startTick := 1200, endTick := 1680 } memberB
      (groupMembers.map fun member =>
        { member with pitch := 72, startTick := member.startTick + 720, endTick := member.endTick + 720 })
      (some "ph/1"))
    coBase
  check "D04i correspondence is unchanged when group facts are unchanged"
    (derivePhonemeCorrespondenceV1 "track" noteB memberB groupMembers (some "ph/1"))
    (derivePhonemeCorrespondenceV1 "track" noteB memberB groupMembers (some "ph/1"))

  let lyricChanged := derivePhonemeCorrespondenceV1 "track" noteB memberB
    [noteA, { noteB with lyric := some "mi" }] (some "ph/1")
  check "D04j group lyric edit changes correspondence" (lyricChanged != coBase) true
  let phonemesChanged := derivePhonemeCorrespondenceV1 "track" noteB memberB
    [noteA, { noteB with explicitPhonemes := some [("zh", "a")] }] (some "ph/1")
  check "D04k group explicit phonemes edit changes correspondence" (phonemesChanged != coBase) true
  check "D04l phonology digest edit changes correspondence"
    (derivePhonemeCorrespondenceV1 "track" noteB memberB groupMembers (some "ph/2") != coBase) true
  check "D04m unit head migration changes correspondence"
    (derivePhonemeCorrespondenceV1 "track" noteB (membership "b" "b" 0)
      groupMembers (some "ph/1") != coBase) true

  let legacyBase := derivePinInputV1 (some "vb") noteB memberB noteA
  check "D04n legacy continuation ignores its own lyric and phonemes"
    (derivePinInputV1 (some "vb")
      { noteB with lyric := some "own", explicitPhonemes := some [("zh", "o")] } memberB noteA)
    legacyBase

  check "D04o replacement generations reject downgrade and allow upgrade"
    (canReplace .scorePitchV2 .pitchPointsV1,
      canReplace .pitchPointsV1 .scorePitchV2,
      canReplace .pitchCurveV2 .pitchCurveV2,
      canReplace .modelOutputV1 .scorePitchV2)
    (false, true, true, false)
  check "D04t replace_pin isolates modelOutputV1 in both directions"
    (canReplace .pitchPointsV1 .modelOutputV1,
      canReplace .scorePitchV2 .modelOutputV1,
      canReplace .modelOutputV1 .modelOutputV1,
      canReplace .modelOutputV1 .pitchPointsV1)
    (false, false, false, false)
  check "D04p pure score v2 avoids probe while duration requires it"
    (batchRequiresProbe [.scorePitchV2, .pitchCurveV2],
      batchRequiresProbe [.phonemeDurationV2],
      batchRequiresProbe [.scorePitchV2, .phonemeDurationV2])
    (false, true, true)
  check "D04q legacy fallback rejects any v2"
    (fallbackAllowed [.pitchPointsV1, .pitchCurveV1],
      legacyFallback [.pitchPointsV1, .pitchCurveV1],
      fallbackAllowed [.pitchPointsV1, .phonemeDurationV2],
      legacyFallback [.pitchPointsV1, .phonemeDurationV2])
    (true, .ok (), false, .error (.unsupportedPinSchema .phonemeDurationV2))

  check "D04r pitch lowering shifts offsets and preserves MIDI values"
    (lowerPitchV2 480 [(0, 60), (120, 62)]) [(480, 60), (600, 62)]
  check "D04s Resolve probe ignores stale digest and failing projection"
    (Resolve.resolveOne (fun _ => "fresh") testWs testPatch testSpec) (.ok "points")

  IO.println "All 20 NeumeCore Pin checks passed."

end NeumeCore.PinChecks
