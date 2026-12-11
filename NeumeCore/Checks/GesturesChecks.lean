import NeumeCore.SVS.GesturesLaws

/-!
# NeumeCore.GesturesChecks

手势降级联动的可执行检查（15 项，统一 `SvsWorkspace` 版）：
- `SplitNote`：右子自动补 `melismaFlag`、接续 D1 组、界内 `scorePitchV2` 存活、越界 `scorePitchV2` 报错、`phonemeDurationV2` 组扩充触发 `:baseChanged`；
- `MergeNotes`：`into` 留内容原样、相邻检查、被吸收 pin 由写时 transport 重定向并显式报告 `movedPins`、触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`；
- `DragNoteAcrossTracks`：复制内容并清除 `melismaFlag`、源 pin 死进墓地且零迁移、同轨/重叠拒绝；
- `SvsHistory`：三类手势单历史边提交与一步 `undo` 精确还原。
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

private def insertBatch (tid : TrackId) (note : PinNote) (afterId : Option ElemId) :
    TrackBatch PinNote PinPayload :=
  (tid, [.insert note.id afterId],
    { elements := [(note.id, .upsert (.content note))]
      spanSnapshot := [(note.id, .upsert ((note.startTick : Coord), (note.endTick : Coord)))] })

private def noteBatches (tid : TrackId) : List PinNote → Option ElemId → List (TrackBatch PinNote PinPayload)
  | [], _ => []
  | n :: rest, after => insertBatch tid n after :: noteBatches tid rest (some n.id)

private def mkWorkspace (specs : List (TrackId × List PinNote)) : SvsWorkspace :=
  let ws0 := specs.foldl (fun acc (tid, _) =>
    match Workspace.addTrack acc { id := tid, kind := .vocal, metadata := (), extras := {} } with
    | .ok w => w
    | .error _ => acc) (Workspace.empty "test" () {})
  let batches := specs.flatMap fun (tid, notes) => noteBatches tid notes none
  match Workspace.applyBatches ws0 ws0.editVersion batches with
  | .ok w => w
  | .error _ => ws0

private def fetchTrack (ws : SvsWorkspace) (tid : TrackId) : SvsTrack :=
  (Workspace.fetchTrack ws tid).toOption.getD { id := tid, kind := .vocal, metadata := (), extras := {} }

private def attach (ws : SvsWorkspace) (patches : List SvsPatch) : SvsWorkspace :=
  match Workspace.attachPatches defaultPatchIdMinter ws patches with
  | .ok (w, _) => w
  | .error _ => ws

private def mkHistory (ws : SvsWorkspace) : SvsHistory :=
  { nodes := [(0, { parent := none, record := none, checkpoint := some ws })]
    cursor := 0
    seq := 0
    rootSeq := 0
    present := ws
    checkpointInterval := 100
    maxEdges := 100 }

private def undoExec : SvsWorkspace → SvsCommand → Except WorkspaceError (SvsWorkspace × SvsCommand) :=
  Command.executeReplay defaultPatchIdMinter

private def errOf {α : Type} : Except GestureFailure α → Option GestureFailure
  | .error e => some e
  | .ok _ => none

private def undoInGesture (h : SvsHistory) : Except GestureFailure SvsHistory :=
  (History.undo undoExec h).mapError GestureFailure.history

def run : IO Unit := do
  let n1 := mkNote "n1" 0 480 "la"
  let leadWs := mkWorkspace [("lead", [n1])]
  let atVer := (fetchTrack leadWs "lead").space.version

  -- G01–G04: SplitNote 联动
  let leadSplit :=
    match applyGesture leadWs (.splitNote "lead" "n1" "n1b" 240) with
    | .ok (w, _) => fetchTrack w "lead"
    | .error _ => fetchTrack leadWs "lead"
  check "G01 splitNote flags right child melisma and joins left group"
    (leadSplit.notes.map (fun n => (n.id, n.startTick, n.endTick, n.melismaFlag)),
      membershipsOf leadSplit.notes)
    ([("n1", 0, 240, false), ("n1b", 240, 480, true)],
      [{ id := "n1", headId := "n1", memberIndex := 0, isContinuation := false },
       { id := "n1b", headId := "n1", memberIndex := 1, isContinuation := true }])

  let splitWs := ((applyGesture leadWs (.splitNote "lead" "n1" "n1b" 240)).toOption.getD (leadWs, .split)).1
  check "G02 splitNote rejects out-of-span split point and reused id"
    (errOf (applyGesture leadWs (.splitNote "lead" "n1" "n1b" 480)),
      errOf (applyGesture splitWs (.splitNote "lead" "n1" "n1b" 120)))
    (some (.gesture (.invalidSplitPoint 480 0 480)),
      some (.gesture (.duplicateId "n1b")))

  let srDigest := testDigest (.scoreRegionV1 (deriveScoreRegionV1 "lead" n1))
  let inBoundsPitch : SvsPatch :=
    EditPatch.mkSvs "sp1" "lead" "n1" .pitch srDigest (.scorePitchV2 [(0, 62), (120, 63)]) atVer
  let oobPitch : SvsPatch :=
    EditPatch.mkSvs "sp2" "lead" "n1" .pitch srDigest (.scorePitchV2 [(300, 64)]) atVer
  check "G03 splitNote keeps in-bounds scorePitchV2 expressible and rejects out-of-bounds offset"
    (expressible leadSplit.notes npTwo "n1" inBoundsPitch.payload,
      adjudicate testDigest "lead" leadSplit.notes none none [inBoundsPitch],
      expressible leadSplit.notes npTwo "n1" oobPitch.payload)
    (.ok (), [], .error (.pitchOffsetOutOfRange "n1" 300 240))

  let coDigest :=
    match deriveBase "lead" (fetchTrack leadWs "lead").notes none (some "ph/1") "n1" (describe .phonemeDurationV2) with
    | .ok b => testDigest b
    | .error _ => ""
  let durPatch : SvsPatch :=
    EditPatch.mkSvs "dp1" "lead" "n1" .duration coDigest
      (.phonemeDurationV2 [{ segment := ⟨"n1", 0, 0⟩, durationTick := 96 }]) atVer
  check "G04 splitNote extends unit membership and triggers baseChanged on duration v2"
    (adjudicate testDigest "lead" leadSplit.notes none (some "ph/1") [durPatch])
    [{ stage := .probe, trackId := "lead", patchId := some "dp1",
       noteId := some "n1", channel := some .duration, reason := .baseChanged }]

  -- G05–G09: MergeNotes 联动
  let n2 := mkNote "n2" 480 960 "mi" 64
  let n3 := mkNote "n3" 960 1440 "lu" 67
  let srN2Digest := testDigest (.scoreRegionV1 (deriveScoreRegionV1 "lead" n2))
  let leadMergeBase := mkWorkspace [("lead", [n1, n2, n3])]
  let pOnN2 : SvsPatch :=
    EditPatch.mkSvs "p_n2" "lead" "n2" .pitch srN2Digest (.scorePitchV2 [(60, 70)])
      (fetchTrack leadMergeBase "lead").space.version
  let leadMergeWs := attach leadMergeBase [pOnN2]

  check "G05 mergeNotes rejects non-adjacent selection"
    (errOf (applyGesture leadMergeWs (.mergeNotes "lead" ["n1", "n3"])))
    (some (.gesture (.idsNotAdjacent ["n1", "n3"])))

  let (mergedTrack, mergeReport) :=
    match applyGesture leadMergeWs (.mergeNotes "lead" ["n1", "n2"]) with
    | .ok (w, .merge rep) => (fetchTrack w "lead", rep)
    | _ => (fetchTrack leadMergeWs "lead", { movedPins := [] })
  check "G06 mergeNotes keeps into content unchanged and spans [0, 960)"
    mergedTrack.notes
    [{ n1 with startTick := 0, endTick := 960 }, n3]

  check "G07 mergeNotes relocates absorbed pin to into and reports movedPins explicitly"
    (mergedTrack.patches.map (fun p => (p.pid, p.noteId)),
      mergedTrack.deadPatches,
      mergeReport.movedPins)
    ([("p_n2", "n1")],
      [],
      [{ patchId := "p_n2", channel := .pitch, fromNoteId := "n2", noteId := "n1" }])

  check "G08 relocated scorePitchV2 pin triggers baseChanged conflict on new origin"
    (adjudicate testDigest "lead" mergedTrack.notes none none mergedTrack.patches)
    [{ stage := .probe, trackId := "lead", patchId := some "p_n2",
       noteId := some "n1", channel := some .pitch, reason := .baseChanged }]

  let outOnN1 : SvsPatch :=
    EditPatch.mkSvs "out_n1" "lead" "n1" .pitch "bo1"
      (.modelOutputV1 .pitch (.pitch [(0, 60)])) (fetchTrack leadMergeBase "lead").space.version
  let leadOutMerge := attach leadMergeBase [outOnN1, pOnN2]
  let mergedOutTrack :=
    match applyGesture leadOutMerge (.mergeNotes "lead" ["n1", "n2"]) with
    | .ok (w, _) => fetchTrack w "lead"
    | .error _ => fetchTrack leadOutMerge "lead"
  let resolvedAfterOutMerge : List ResolvedPin :=
    mergedOutTrack.patches.map fun p =>
      { patchId := p.pid, channel := p.pinChannel, noteId := p.noteId
        descriptor := describe p.payload.schema, baseDigest := p.baseDigest, payload := p.payload }
  check "G09 mergeNotes colliding output pin on same channel triggers ambiguousOutputPins in Lower"
    (lower resolvedAfterOutMerge mergedOutTrack.notes)
    (.error (.ambiguousOutputPins .pitch "n1"))

  -- G10–G12: DragNoteAcrossTracks 联动
  let pOnN1b : SvsPatch :=
    EditPatch.mkSvs "p_n1b" "lead" "n1b" .pitch "d" (.scorePitchV2 [(10, 62)])
      (fetchTrack splitWs "lead").space.version
  let multi0 := attach (mkWorkspace [("lead", [n1, mkNote "n1b" 240 480 "la" 60 true]), ("harmony", [])])
    [pOnN1b]

  let multiDragged :=
    match applyGesture multi0 (.dragAcross "lead" "n1b" "harmony" "m1" 0 240) with
    | .ok (w, _) => w
    | .error _ => multi0
  let leadAfterDrag := fetchTrack multiDragged "lead"
  let harmAfterDrag := fetchTrack multiDragged "harmony"
  check "G10a dragAcross deletes source note and kills source pins to graveyard"
    (leadAfterDrag.notes.map PinNote.id,
      leadAfterDrag.patches,
      leadAfterDrag.deadPatches)
    (["n1"], [], [(pOnN1b, .transportResult (.undefined (.deleted "n1b")))])

  check "G10b dragAcross copies content, clears melismaFlag, and migrates zero pins"
    (harmAfterDrag.patches, harmAfterDrag.notes)
    ([],
      [{ id := "m1", startTick := 0, endTick := 240, pitch := 60,
         lyric := some "la", explicitPhonemes := some [("zh", "l"), ("zh", "a")],
         melismaFlag := false }])

  check "G11 dragAcross rejects same track and target overlap"
    (errOf (applyGesture multi0 (.dragAcross "lead" "n1" "lead" "x" 0 240)),
      errOf (applyGesture multiDragged (.dragAcross "lead" "n1" "harmony" "x" 120 360)))
    (some (.gesture (.sameTrack "lead")),
      some (.gesture (.noteOverlap 120 360)))

  -- G12–G14: SvsHistory 单边与 1 步 undo 还原
  let h0 := mkHistory multi0
  let resSplit := do
    let h1 ← runGesture h0 (.splitNote "lead" "n1" "n1a" 120) (some 0)
    let hUndo ← undoInGesture h1
    pure (h1.seq, hUndo.present == h0.present)
  check "G12 splitNote via SvsHistory commits 1 edge and undoes cleanly"
    (match resSplit with | .ok x => some x | .error _ => none)
    (some (1, true))

  let hMerge0 := mkHistory leadMergeWs
  let resMerge := do
    let h1 ← runGesture hMerge0 (.mergeNotes "lead" ["n1", "n2"]) (some 0)
    let hUndo ← undoInGesture h1
    pure (h1.seq, hUndo.present == hMerge0.present)
  check "G13 mergeNotes via SvsHistory commits 1 edge and undoes relocated pin cleanly"
    (match resMerge with | .ok x => some x | .error _ => none)
    (some (1, true))

  let resDrag := do
    let h1 ← runGesture h0 (.dragAcross "lead" "n1b" "harmony" "m1" 0 240) (some 0)
    let hUndo ← undoInGesture h1
    pure (h1.seq, hUndo.present == h0.present)
  check "G14 dragAcross via SvsHistory commits 1 edge and revives source note + pin on undo"
    (match resDrag with | .ok x => some x | .error _ => none)
    (some (1, true))

  IO.println "All 15 NeumeCore Gestures checks passed."

end NeumeCore.GesturesChecks
