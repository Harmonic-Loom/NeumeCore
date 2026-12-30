import NeumeCore.Checks.Support
import NeumeCore.SVS.PinLaws

/-!
# NeumeCore.PinChecks

D4 可执行生存矩阵：carrier 分派、身份底料爆炸半径、输出隔离与 probe、
note_tick lowering 与 Coconut Resolve 的 probe 放行。
-/

set_option autoImplicit false

namespace NeumeCore.PinChecks

open NeumeCore.CheckSupport

open NeumeCore

private def note (id : ElemId) (lyric : String) : PinNote :=
  { id := id
    startTick := 0
    endTick := 480
    pitch := .midi 60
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

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["freshDigest", "testProjection", "testTarget"]

def run : IO Unit := do
  vec "D04a offset descriptor" "NeumeCore.describe" ((.pitchOffsetV2) : PayloadSchema) describe
    (some ⟨.pitchOffsetV2, .scoreRegionV1, .score⟩)
  vec "D04b score pitch v2 descriptor" "NeumeCore.describe" ((.scorePitchV2) : PayloadSchema) describe
    (some ⟨.scorePitchV2, .scoreRegionV1, .score⟩)
  vec "D04c phoneme duration v2 descriptor" "NeumeCore.describe" ((.phonemeDurationV2) : PayloadSchema) describe
    (some ⟨.phonemeDurationV2, .phonemeCorrespondenceV1, .correspondence⟩)
  vec "D04d model output descriptor carries no runtime identity" "NeumeCore.describe"
    ((.modelOutputV1) : PayloadSchema) describe
    (some ⟨.modelOutputV1, .modelOutputBaseV1, .modelOutput⟩)

  let scoreBase := deriveScoreRegionV1 "track" noteA
  vec "D04e score base ignores lyric and explicit phonemes" "NeumeCore.deriveScoreRegionV1"
    ("track",
      { noteA with lyric := some "mi", explicitPhonemes := some [("zh", "m"), ("zh", "i")] })
    (fun (trackId, note) => deriveScoreRegionV1 trackId note)
    scoreBase
  vec "D04f score base ignores pitch and absolute drag" "NeumeCore.deriveScoreRegionV1"
    ("track",
      { noteA with pitch := .midi 72, startTick := 960, endTick := 1440 })
    (fun (trackId, note) => deriveScoreRegionV1 trackId note)
    scoreBase
  let otherRegion ← step "NeumeCore.deriveScoreRegionV1" ("other", noteA)
    (fun (trackId, note) => deriveScoreRegionV1 trackId note)
  let renamedRegion ← step "NeumeCore.deriveScoreRegionV1" ("track", { noteA with id := "absorbed" })
    (fun (trackId, note) => deriveScoreRegionV1 trackId note)
  check "D04g score base detects track and note origin changes"
    (otherRegion != scoreBase, renamedRegion != scoreBase)
    (true, true)

  let draggedBase ← step "NeumeCore.derivePhonemeCorrespondenceV1"
    ("track", { noteB with pitch := .midi 72, startTick := 1200, endTick := 1680 }, memberB,
      (groupMembers.map fun member =>
        { member with pitch := .midi 72, startTick := member.startTick + 720, endTick := member.endTick + 720 }),
      some "ph/1")
    (fun (trackId, note, m, members, digest) =>
      derivePhonemeCorrespondenceV1 trackId note m members digest)
  check "D04h correspondence ignores pitch and drag for every member"
    draggedBase
    coBase
  let coAgain ← step "NeumeCore.derivePhonemeCorrespondenceV1"
    ("track", noteB, memberB, groupMembers, some "ph/1")
    (fun (trackId, note, m, members, digest) =>
      derivePhonemeCorrespondenceV1 trackId note m members digest)
  check "D04i correspondence is unchanged when group facts are unchanged"
    coAgain coBase

  let lyricChanged ← step "NeumeCore.derivePhonemeCorrespondenceV1"
    ("track", noteB, memberB, [noteA, { noteB with lyric := some "mi" }], some "ph/1")
    (fun (trackId, note, m, members, digest) =>
      derivePhonemeCorrespondenceV1 trackId note m members digest)
  check "D04j group lyric edit changes correspondence" (lyricChanged != coBase) true
  let phonemesChanged ← step "NeumeCore.derivePhonemeCorrespondenceV1"
    ("track", noteB, memberB, [noteA, { noteB with explicitPhonemes := some [("zh", "a")] }], some "ph/1")
    (fun (trackId, note, m, members, digest) =>
      derivePhonemeCorrespondenceV1 trackId note m members digest)
  check "D04k group explicit phonemes edit changes correspondence" (phonemesChanged != coBase) true
  let digestChanged ← step "NeumeCore.derivePhonemeCorrespondenceV1"
    ("track", noteB, memberB, groupMembers, some "ph/2")
    (fun (trackId, note, m, members, digest) =>
      derivePhonemeCorrespondenceV1 trackId note m members digest)
  check "D04l phonology digest edit changes correspondence"
    (digestChanged != coBase) true
  let headMigrated ← step "NeumeCore.derivePhonemeCorrespondenceV1"
    ("track", noteB, membership "b" "b" 0, groupMembers, some "ph/1")
    (fun (trackId, note, m, members, digest) =>
      derivePhonemeCorrespondenceV1 trackId note m members digest)
  check "D04m unit head migration changes correspondence"
    (headMigrated != coBase) true

  vec "D04o ordinary domains" "NeumeCore.canReplace"
    ((.scorePitchV2, .pitchCurveV2) : PayloadSchema × PayloadSchema)
    (fun (old, new) => canReplace old new) true
  let cr1 ← step "NeumeCore.canReplace" ((.pitchOffsetV2, .modelOutputV1) : PayloadSchema × PayloadSchema)
    (fun (old, new) => canReplace old new)
  let cr2 ← step "NeumeCore.canReplace" ((.scorePitchV2, .modelOutputV1) : PayloadSchema × PayloadSchema)
    (fun (old, new) => canReplace old new)
  let cr3 ← step "NeumeCore.canReplace" ((.modelOutputV1, .modelOutputV1) : PayloadSchema × PayloadSchema)
    (fun (old, new) => canReplace old new)
  let cr4 ← step "NeumeCore.canReplace" ((.modelOutputV1, .pitchOffsetV2) : PayloadSchema × PayloadSchema)
    (fun (old, new) => canReplace old new)
  check "D04t replace_pin isolates modelOutputV1 in both directions"
    (cr1, cr2, cr3, cr4)
    (false, false, false, false)
  let bp1 ← step "NeumeCore.batchRequiresProbe"
    ([.scorePitchV2, .pitchCurveV2] : List PayloadSchema) batchRequiresProbe
  let bp2 ← step "NeumeCore.batchRequiresProbe"
    ([.phonemeDurationV2] : List PayloadSchema) batchRequiresProbe
  let bp3 ← step "NeumeCore.batchRequiresProbe"
    ([.scorePitchV2, .phonemeDurationV2] : List PayloadSchema) batchRequiresProbe
  check "D04p pure score v2 avoids probe while duration requires it"
    (bp1, bp2, bp3)
    (false, true, true)
  vec "D04r pitch lowering shifts offsets and preserves MIDI values" "NeumeCore.lowerPitchV2"
    ((480, [(0, 60), (120, 62)]) : Nat × List (Int × Coord))
    (fun (noteStart, offsets) => lowerPitchV2 noteStart offsets) [(480, 60), (600, 62)]
  let probeResolved ← step "NeumeCore.Resolve.resolveOne" (testWs, testPatch)
    (fun (ws, patch) => Resolve.resolveOne (fun _ => "fresh") ws patch testSpec)
  check "D04s Resolve probe ignores stale digest and failing projection"
    probeResolved (.ok "points")

  IO.println s!"All {← suiteCount} NeumeCore Pin checks passed."

end NeumeCore.PinChecks
