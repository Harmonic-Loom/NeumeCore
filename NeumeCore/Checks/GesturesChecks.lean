import NeumeCore.SVS.GesturesLaws

/-!
# NeumeCore.GesturesChecks

手势降级联动的可执行检查（15 项）：
- `SplitNote`：右子自动补 `melismaFlag`、接续 D1 组、界内 `scorePitchV2` 存活、越界 `scorePitchV2` 报错、`phonemeDurationV2` 组扩充触发 `:baseChanged`；
- `MergeNotes`：`into` 留内容原样、相邻检查、被吸收 pin 重定签并显式报告 `movedPins`、触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`；
- `DragNoteAcrossTracks`：复制内容并清除 `melismaFlag`、源 pin 死进墓地且零迁移、同轨/重叠拒绝；
- `GestureHistory`：三类手势单历史边提交与一步 `undo` 精确还原。
-/

set_option autoImplicit false

namespace NeumeCore.GesturesChecks

open NeumeCore
open NeumeCore.PinLifecycle
open NeumeCore.Gestures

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

private def mkNote (id : ElemId) (startTick endTick : Nat) (lyric : String)
    (pitch : Int := 60) (melisma : Bool := false) : PinNote :=
  { id := id
    startTick := startTick
    endTick := endTick
    pitch := pitch
    lyric := some lyric
    explicitPhonemes := some [("zh", "l"), ("zh", "a")]
    melismaFlag := melisma }

private def testDigest : PinBase → String
  | .pinInputV1 b => s!"v1:{b.lyric.getD ""}"
  | .scoreRegionV1 b => s!"sr:{b.trackId}:{b.noteId}"
  | .phonemeCorrespondenceV1 b =>
      s!"co:{b.trackId}:{b.noteId}:{b.unitHead}:{b.members.length}:{b.phonologyDigest.getD ""}"

private def npTwo : NotePhonemes String
  | "n1" => some ["l", "a"]
  | "n1b" => some ["a"]
  | "n2" => some ["m", "i"]
  | _ => none

private def mkHistory (state : MultiTrackState) : GestureHistory :=
  { nodes := [(0, { parent := none, record := none, checkpoint := some state })]
    cursor := 0
    seq := 0
    rootSeq := 0
    present := state
    checkpointInterval := 100
    maxEdges := 100 }

def run : IO Unit := do
  let n1 := mkNote "n1" 0 480 "la"
  let lead0 : ScoreTrack :=
    { trackId := "lead", notes := [n1], usedIds := ["n1"] }

  -- G01–G04: SplitNote 联动
  let leadSplit :=
    match splitNoteOnTrack lead0 "n1" "n1b" 240 with
    | .ok t => t
    | .error _ => lead0
  check "G01 splitNote flags right child melisma and joins left group"
    (leadSplit.notes.map (fun n => (n.id, n.startTick, n.endTick, n.melismaFlag)),
      membershipsOf leadSplit.notes)
    ([("n1", 0, 240, false), ("n1b", 240, 480, true)],
      [{ id := "n1", headId := "n1", memberIndex := 0, isContinuation := false },
       { id := "n1b", headId := "n1", memberIndex := 1, isContinuation := true }])

  check "G02 splitNote rejects out-of-span split point and reused id"
    (splitNoteOnTrack lead0 "n1" "n1b" 480,
      splitNoteOnTrack leadSplit "n1" "n1b" 120)
    (.error (.invalidSplitPoint 480 0 480),
      .error (.duplicateId "n1b"))

  let srDigest := testDigest (.scoreRegionV1 (deriveScoreRegionV1 "lead" n1))
  let inBoundsPitch : TrackPatch :=
    { id := "sp1", trackId := "lead", noteId := "n1", channel := .pitch
      baseDigest := srDigest, payload := .scorePitchV2 [(0, 62), (120, 63)] }
  let oobPitch : TrackPatch :=
    { id := "sp2", trackId := "lead", noteId := "n1", channel := .pitch
      baseDigest := srDigest, payload := .scorePitchV2 [(300, 64)] }
  check "G03 splitNote keeps in-bounds scorePitchV2 expressible and rejects out-of-bounds offset"
    (expressible leadSplit.notes npTwo "n1" inBoundsPitch.payload,
      adjudicate testDigest "lead" leadSplit.notes none none [inBoundsPitch],
      expressible leadSplit.notes npTwo "n1" oobPitch.payload)
    (.ok (), [], .error (.pitchOffsetOutOfRange "n1" 300 240))

  let coDigest :=
    match deriveBase "lead" lead0.notes none (some "ph/1") "n1" (describe .phonemeDurationV2) with
    | .ok b => testDigest b
    | .error _ => ""
  let durPatch : TrackPatch :=
    { id := "dp1", trackId := "lead", noteId := "n1", channel := .duration
      baseDigest := coDigest,
      payload := .phonemeDurationV2 [{ segment := ⟨"n1", 0, 0⟩, durationTick := 96 }] }
  check "G04 splitNote extends unit membership and triggers baseChanged on duration v2"
    (adjudicate testDigest "lead" leadSplit.notes none (some "ph/1") [durPatch])
    [{ stage := .probe, trackId := "lead", patchId := some "dp1",
       noteId := some "n1", channel := some .duration, reason := .baseChanged }]

  -- G05–G09: MergeNotes 联动
  let n2 := mkNote "n2" 480 960 "mi" 64
  let n3 := mkNote "n3" 960 1440 "lu" 67
  let srN2Digest := testDigest (.scoreRegionV1 (deriveScoreRegionV1 "lead" n2))
  let pOnN2 : TrackPatch :=
    { id := "p_n2", trackId := "lead", noteId := "n2", channel := .pitch
      baseDigest := srN2Digest, payload := .scorePitchV2 [(60, 70)] }
  let leadMergeSrc : ScoreTrack :=
    { trackId := "lead", notes := [n1, n2, n3], patches := [pOnN2], usedIds := ["n1", "n2", "n3"] }

  check "G05 mergeNotes rejects non-adjacent selection"
    (mergeNotesOnTrack leadMergeSrc ["n1", "n3"])
    (.error (.idsNotAdjacent ["n1", "n3"]))

  let (mergedTrack, report) :=
    match mergeNotesOnTrack leadMergeSrc ["n1", "n2"] with
    | .ok res => res
    | .error _ => (leadMergeSrc, { movedPins := [] })
  check "G06 mergeNotes keeps into content unchanged and spans [0, 960)"
    mergedTrack.notes
    [{ n1 with startTick := 0, endTick := 960 }, n3]

  check "G07 mergeNotes relocates absorbed pin to into and reports movedPins explicitly"
    (mergedTrack.patches.map (fun p => (p.id, p.noteId)),
      mergedTrack.deadPatches,
      report.movedPins)
    ([("p_n2", "n1")],
      [],
      [{ patchId := "p_n2", channel := .pitch, fromNoteId := "n2", noteId := "n1" }])

  check "G08 relocated scorePitchV2 pin triggers baseChanged conflict on new origin"
    (adjudicate testDigest "lead" mergedTrack.notes none none mergedTrack.patches)
    [{ stage := .probe, trackId := "lead", patchId := some "p_n2",
       noteId := some "n1", channel := some .pitch, reason := .baseChanged }]

  let outOnN1 : TrackPatch :=
    { id := "out_n1", trackId := "lead", noteId := "n1", channel := .pitch
      baseDigest := "bo1", payload := .modelOutputV1 .pitch (.pitch [(0, 60)]) }
  let leadOutMerge : ScoreTrack :=
    { leadMergeSrc with patches := [outOnN1, pOnN2] }
  let mergedOutTrack :=
    match mergeNotesOnTrack leadOutMerge ["n1", "n2"] with
    | .ok (t, _) => t
    | .error _ => leadOutMerge
  let resolvedAfterOutMerge : List ResolvedPin :=
    mergedOutTrack.patches.map fun p =>
      { patchId := p.id, channel := p.channel, noteId := p.noteId
        descriptor := describe p.payload.schema, baseDigest := p.baseDigest, payload := p.payload }
  check "G09 mergeNotes colliding output pin on same channel triggers ambiguousOutputPins in Lower"
    (lower resolvedAfterOutMerge mergedOutTrack.notes)
    (.error (.ambiguousOutputPins .pitch "n1"))

  -- G10–G12: DragNoteAcrossTracks 联动
  let pOnN1b : TrackPatch :=
    { id := "p_n1b", trackId := "lead", noteId := "n1b", channel := .pitch
      baseDigest := "d", payload := .scorePitchV2 [(10, 62)] }
  let leadWithPin : ScoreTrack := { leadSplit with patches := [pOnN1b] }
  let harm0 : ScoreTrack := { trackId := "harmony", notes := [], usedIds := [] }
  let multi0 : MultiTrackState := [leadWithPin, harm0]

  let multiDragged :=
    match dragNoteAcrossTracks multi0 "lead" "n1b" "harmony" "m1" 0 240 with
    | .ok s => s
    | .error _ => multi0
  let leadAfterDrag := (findTrack multiDragged "lead").getD leadWithPin
  let harmAfterDrag := (findTrack multiDragged "harmony").getD harm0
  check "G10a dragAcross deletes source note and kills source pins to graveyard"
    (leadAfterDrag.notes.map PinNote.id,
      leadAfterDrag.patches,
      leadAfterDrag.deadPatches)
    (["n1"], [], [(pOnN1b, .discarded "deleted")])

  check "G10b dragAcross copies content, clears melismaFlag, and migrates zero pins"
    (harmAfterDrag.patches, harmAfterDrag.notes)
    ([],
      [{ id := "m1", startTick := 0, endTick := 240, pitch := 60,
         lyric := some "la", explicitPhonemes := some [("zh", "l"), ("zh", "a")],
         melismaFlag := false }])

  check "G11 dragAcross rejects same track and target overlap"
    (dragNoteAcrossTracks multi0 "lead" "n1" "lead" "x" 0 240,
      dragNoteAcrossTracks multiDragged "lead" "n1" "harmony" "x" 120 360)
    (.error (.sameTrack "lead"),
      .error (.noteOverlap 120 360))

  -- G12–G14: GestureHistory 单边与 1 步 undo 还原
  let h0 := mkHistory multi0
  let resSplit := do
    let h1 ← runGesture h0 (.splitNote "lead" "n1" "n1a" 120) (some 0)
    let hUndo ← History.undo applyGesture h1
    pure (h1.seq, hUndo.present == h0.present)
  check "G12 splitNote via GestureHistory commits 1 edge and undoes cleanly"
    (match resSplit with | .ok x => some x | .error _ => none)
    (some (1, true))

  let hMerge0 := mkHistory [leadMergeSrc, harm0]
  let resMerge := do
    let h1 ← runGesture hMerge0 (.mergeNotes "lead" ["n1", "n2"]) (some 0)
    let hUndo ← History.undo applyGesture h1
    pure (h1.seq, hUndo.present == hMerge0.present)
  check "G13 mergeNotes via GestureHistory commits 1 edge and undoes relocated pin cleanly"
    (match resMerge with | .ok x => some x | .error _ => none)
    (some (1, true))

  let resDrag := do
    let h1 ← runGesture h0 (.dragAcross "lead" "n1b" "harmony" "m1" 0 240) (some 0)
    let hUndo ← History.undo applyGesture h1
    pure (h1.seq, hUndo.present == h0.present)
  check "G14 dragAcross via GestureHistory commits 1 edge and revives source note + pin on undo"
    (match resDrag with | .ok x => some x | .error _ => none)
    (some (1, true))

  IO.println "All 15 NeumeCore Gestures checks passed."

end NeumeCore.GesturesChecks
