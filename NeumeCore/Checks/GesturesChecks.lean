import NeumeCore.Checks.Support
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

open NeumeCore.CheckSupport

open NeumeCore
open NeumeCore.PinLifecycle
open NeumeCore.Gestures

private def mkNote (id : ElemId) (startTick endTick : Nat) (lyric : String)
    (pitch : Pitch := .midi 60) (melisma : Bool := false) : PinNote :=
  { id := id
    startTick := startTick
    endTick := endTick
    pitch := pitch
    lyric := some lyric
    explicitPhonemes := some [("zh", "l"), ("zh", "a")]
    melismaFlag := melisma }

private def testDigest : PinBase → String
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

private def runGestureStep (h : SvsHistory) (g : Gesture) (pin : Option NodeId := none) :
    IO (Except GestureFailure SvsHistory) :=
  step "NeumeCore.Gestures.runGesture" (h, g, pin) (fun (h, g, pin) => runGesture h g pin)

private def undoGestureStep (h : SvsHistory) : IO (Except GestureFailure SvsHistory) :=
  step "NeumeCore.History.undo" h
    (fun h => (History.undo undoExec h).mapError GestureFailure.history)

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  let n1 := mkNote "n1" 0 480 "la"
  let leadWs := mkWorkspace [("lead", [n1])]
  let atVer := (fetchTrack leadWs "lead").space.version

  -- G01–G04: SplitNote 联动
  let g01 ← step "NeumeCore.Gestures.applyGesture"
    (leadWs, (.splitNote "lead" "n1" "n1b" 240 : Gesture))
    (fun (ws, g) => applyGesture ws g)
  let leadSplit :=
    match g01 with
    | .ok (w, _) => fetchTrack w "lead"
    | .error _ => fetchTrack leadWs "lead"
  check "G01 splitNote flags right child melisma and joins left group"
    (leadSplit.notes.map (fun n => (n.id, n.startTick, n.endTick, n.melismaFlag)),
      membershipsOf leadSplit.notes)
    ([("n1", 0, 240, false), ("n1b", 240, 480, true)],
      [{ id := "n1", headId := "n1", memberIndex := 0, isContinuation := false },
       { id := "n1b", headId := "n1", memberIndex := 1, isContinuation := true }])

  let splitWs := (g01.toOption.getD (leadWs, .split)).1
  let g02a ← step "NeumeCore.Gestures.applyGesture"
    (leadWs, (.splitNote "lead" "n1" "n1b" 480 : Gesture))
    (fun (ws, g) => applyGesture ws g)
  let g02b ← step "NeumeCore.Gestures.applyGesture"
    (splitWs, (.splitNote "lead" "n1" "n1b" 120 : Gesture))
    (fun (ws, g) => applyGesture ws g)
  check "G02 splitNote rejects out-of-span split point and reused id"
    (errOf g02a, errOf g02b)
    (some (.gesture (.invalidSplitPoint 480 0 480)),
      some (.gesture (.duplicateId "n1b")))

  let srDigest := testDigest (.scoreRegionV1 (deriveScoreRegionV1 "lead" n1))
  let inBoundsPitch : SvsPatch :=
    EditPatch.mkSvs "sp1" "lead" "n1" .pitch srDigest
      (.scorePitchV2 [(0, .midi 62), (120, .midi 63)]) atVer
  let oobPitch : SvsPatch :=
    EditPatch.mkSvs "sp2" "lead" "n1" .pitch srDigest (.scorePitchV2 [(300, .midi 64)]) atVer
  let g03a ← step "NeumeCore.PinLifecycle.expressible"
    (leadSplit.notes, "n1", inBoundsPitch.payload)
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  let g03b ← step "NeumeCore.PinLifecycle.adjudicate"
    ("lead", leadSplit.notes, (none : Option String), (none : Option String), [inBoundsPitch])
    (fun (tid, ns, vb, ph, ps) => adjudicate testDigest tid ns vb ph ps)
  let g03c ← step "NeumeCore.PinLifecycle.expressible"
    (leadSplit.notes, "n1", oobPitch.payload)
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  check "G03 splitNote keeps in-bounds scorePitchV2 expressible and rejects out-of-bounds offset"
    (g03a, g03b, g03c)
    (.ok (), [], .error (.pitchOffsetOutOfRange "n1" 300 240))

  let coDigest :=
    match deriveBase "lead" (fetchTrack leadWs "lead").notes none (some "ph/1") "n1" phonemeDurationDescriptor with
    | .ok b => testDigest b
    | .error _ => ""
  let durPatch : SvsPatch :=
    EditPatch.mkSvs "dp1" "lead" "n1" .duration coDigest
      (.phonemeDurationV2 [{ segment := ⟨"n1", 0, 0⟩, durationTick := 96 }]) atVer
  let g04 ← step "NeumeCore.PinLifecycle.adjudicate"
    ("lead", leadSplit.notes, (none : Option String), (some "ph/1"), [durPatch])
    (fun (tid, ns, vb, ph, ps) => adjudicate testDigest tid ns vb ph ps)
  check "G04 splitNote extends unit membership and triggers baseChanged on duration v2"
    g04
    [{ stage := .probe, trackId := "lead", patchId := some "dp1",
       noteId := some "n1", channel := some .duration, reason := .baseChanged }]

  -- G05–G09: MergeNotes 联动
  let n2 := mkNote "n2" 480 960 "mi" (.midi 64)
  let n3 := mkNote "n3" 960 1440 "lu" (.midi 67)
  let srN2Digest := testDigest (.scoreRegionV1 (deriveScoreRegionV1 "lead" n2))
  let leadMergeBase := mkWorkspace [("lead", [n1, n2, n3])]
  let pOnN2 : SvsPatch :=
    EditPatch.mkSvs "p_n2" "lead" "n2" .pitch srN2Digest (.scorePitchV2 [(60, .midi 70)])
      (fetchTrack leadMergeBase "lead").space.version
  let leadMergeWs := attach leadMergeBase [pOnN2]

  let g05 ← step "NeumeCore.Gestures.applyGesture"
    (leadMergeWs, (.mergeNotes "lead" ["n1", "n3"] : Gesture))
    (fun (ws, g) => applyGesture ws g)
  check "G05 mergeNotes rejects non-adjacent selection"
    (errOf g05)
    (some (.gesture (.idsNotAdjacent ["n1", "n3"])))

  let g06 ← step "NeumeCore.Gestures.applyGesture"
    (leadMergeWs, (.mergeNotes "lead" ["n1", "n2"] : Gesture))
    (fun (ws, g) => applyGesture ws g)
  let (mergedTrack, mergeReport) :=
    match g06 with
    | .ok (w, .merge rep) => (fetchTrack w "lead", rep)
    | _ => (fetchTrack leadMergeWs "lead", { movedPins := [] })
  check "G06 mergeNotes keeps into content unchanged and spans [0, 960)"
    mergedTrack.notes
    [{ n1 with startTick := 0, endTick := 960 }, n3]

  let _ ← step "NeumeCore.Workspace.fetchTrack" (leadMergeWs, "lead")
    (fun (ws, tid) => ws.fetchTrack tid)
  check "G07 mergeNotes relocates absorbed pin to into and reports movedPins explicitly"
    (mergedTrack.patches.map (fun p => (p.pid, p.noteId)),
      mergedTrack.deadPatches,
      mergeReport.movedPins)
    ([("p_n2", "n1")],
      [],
      [{ patchId := "p_n2", channel := .pitch, fromNoteId := "n2", noteId := "n1" }])

  let g08 ← step "NeumeCore.PinLifecycle.adjudicate"
    ("lead", mergedTrack.notes, (none : Option String), (none : Option String), mergedTrack.patches)
    (fun (tid, ns, vb, ph, ps) => adjudicate testDigest tid ns vb ph ps)
  check "G08 relocated scorePitchV2 pin triggers baseChanged conflict on new origin"
    g08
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
        descriptor := (describe p.payload.schema).getD modelOutputDescriptor
        baseDigest := p.baseDigest, payload := p.payload }
  let g09 ← step "NeumeCore.PinLifecycle.lower"
    (resolvedAfterOutMerge, mergedOutTrack.notes)
    (fun (pins, notes) => lower pins notes)
  check "G09 mergeNotes colliding output pin on same channel triggers ambiguousOutputPins in Lower"
    g09
    (.error (.ambiguousOutputPins .pitch "n1"))

  -- G10–G12: DragNoteAcrossTracks 联动
  let pOnN1b : SvsPatch :=
    EditPatch.mkSvs "p_n1b" "lead" "n1b" .pitch "d" (.scorePitchV2 [(10, .midi 62)])
      (fetchTrack splitWs "lead").space.version
  let multi0 := attach (mkWorkspace [("lead", [n1, mkNote "n1b" 240 480 "la" (.midi 60) true]), ("harmony", [])])
    [pOnN1b]

  let g10 ← step "NeumeCore.Gestures.applyGesture"
    (multi0, (.dragAcross "lead" "n1b" "harmony" "m1" 0 240 : Gesture))
    (fun (ws, g) => applyGesture ws g)
  let multiDragged :=
    match g10 with
    | .ok (w, _) => w
    | .error _ => multi0
  let leadAfterDrag := fetchTrack multiDragged "lead"
  check "G10a dragAcross deletes source note and kills source pins to graveyard"
    (leadAfterDrag.notes.map PinNote.id,
      leadAfterDrag.patches,
      leadAfterDrag.deadPatches)
    (["n1"], [], [(pOnN1b, .transportResult (.undefined (.deleted "n1b")))])

  let harmAfterDrag := fetchTrack multiDragged "harmony"
  let _ ← step "NeumeCore.Workspace.fetchTrack" (multiDragged, "harmony")
    (fun (ws, tid) => ws.fetchTrack tid)
  check "G10b dragAcross copies content, clears melismaFlag, and migrates zero pins"
    (harmAfterDrag.patches, harmAfterDrag.notes)
    ([],
      [{ id := "m1", startTick := 0, endTick := 240, pitch := .midi 60,
         lyric := some "la", explicitPhonemes := some [("zh", "l"), ("zh", "a")],
         melismaFlag := false }])

  let g11a ← step "NeumeCore.Gestures.applyGesture"
    (multi0, (.dragAcross "lead" "n1" "lead" "x" 0 240 : Gesture))
    (fun (ws, g) => applyGesture ws g)
  let g11b ← step "NeumeCore.Gestures.applyGesture"
    (multiDragged, (.dragAcross "lead" "n1" "harmony" "x" 120 360 : Gesture))
    (fun (ws, g) => applyGesture ws g)
  check "G11 dragAcross rejects same track and target overlap"
    (errOf g11a, errOf g11b)
    (some (.gesture (.sameTrack "lead")),
      some (.gesture (.noteOverlap 120 360)))

  -- G12–G14: SvsHistory 单边与 1 步 undo 还原
  let h0 := mkHistory multi0
  let resSplit ← do
    let r1 ← runGestureStep h0 (.splitNote "lead" "n1" "n1a" 120) (some 0)
    match r1 with
    | .ok h1 =>
        let r2 ← undoGestureStep h1
        match r2 with
        | .ok hUndo => pure (some (h1.seq, hUndo.present == h0.present))
        | .error _ => pure none
    | .error _ => pure none
  check "G12 splitNote via SvsHistory commits 1 edge and undoes cleanly"
    resSplit (some (1, true))

  let hMerge0 := mkHistory leadMergeWs
  let resMerge ← do
    let r1 ← runGestureStep hMerge0 (.mergeNotes "lead" ["n1", "n2"]) (some 0)
    match r1 with
    | .ok h1 =>
        let r2 ← undoGestureStep h1
        match r2 with
        | .ok hUndo => pure (some (h1.seq, hUndo.present == hMerge0.present))
        | .error _ => pure none
    | .error _ => pure none
  check "G13 mergeNotes via SvsHistory commits 1 edge and undoes relocated pin cleanly"
    resMerge (some (1, true))

  let resDrag ← do
    let r1 ← runGestureStep h0 (.dragAcross "lead" "n1b" "harmony" "m1" 0 240) (some 0)
    match r1 with
    | .ok h1 =>
        let r2 ← undoGestureStep h1
        match r2 with
        | .ok hUndo => pure (some (h1.seq, hUndo.present == h0.present))
        | .error _ => pure none
    | .error _ => pure none
  check "G14 dragAcross via SvsHistory commits 1 edge and revives source note + pin on undo"
    resDrag (some (1, true))

  IO.println s!"All {← suiteCount} NeumeCore Gestures checks passed."

end NeumeCore.GesturesChecks
