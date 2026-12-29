import NeumeCore.Checks.Support
import NeumeCore.SVS.PinLifecycleLaws

/-!
# NeumeCore.PinLifecycleChecks

D4 Pin 生命周期编排的可执行检查（33 项）：
- `describePayload` 通道隔离；
- `phonology_digest` 缺失门禁、`modelOutputV1` 提取拒绝、`mountBase` schema 校验；
- `expressible` 全 schema 界内/handle/ref 校验；
- `expressibleOrRedirect` 机械重定与原错保底；
- `Lower.lower` 无裁剪偏移、handle 透传、later-write-wins、`ambiguousOutputPins` ；
- `adjudicate` 跳过 `modelOutputV1` 与三阶段 `checkedProbe`；
- `planRepatch` / `runRepatch` / `replacePin` 历史边计数与一步 `undo` 还原。
-/

set_option autoImplicit false

namespace NeumeCore.PinLifecycleChecks

open NeumeCore.CheckSupport

open NeumeCore
open NeumeCore.PinLifecycle

private def mkNote (id : ElemId) (startTick endTick : Nat) (lyric : String)
    (melisma : Bool := false) : PinNote :=
  { id := id
    startTick := startTick
    endTick := endTick
    pitch := .midi 60
    lyric := some lyric
    explicitPhonemes := none
    melismaFlag := melisma }

private def noteA := mkNote "n1" 0 480 "la"
private def noteB := mkNote "n1b" 480 720 "ignored" true
private def notes := [noteA, noteB]

private def testDigest : PinBase → String
  | .scoreRegionV1 b => s!"sr:{b.trackId}:{b.noteId}"
  | .phonemeCorrespondenceV1 b =>
      s!"co:{b.trackId}:{b.noteId}:{b.unitHead}:{b.members.length}:{b.phonologyDigest.getD ""}"

private def npTwo : NotePhonemes String
  | "n1" => some ["l", "a"]
  | "n1b" => some ["a"]
  | _ => none

private def npShort : NotePhonemes String
  | "n1" => some ["a"]
  | "n1b" => some ["a"]
  | _ => none

private def mkPatch (id noteId : String) (ch : PinChannel) (digest : String)
    (payload : PinPayload) : SvsPatch :=
  EditPatch.mkSvs id "vocal" noteId ch digest payload

private def mkWorkspace (patches : List SvsPatch) (score : List PinNote) : SvsWorkspace :=
  let base := Workspace.empty "test" () {}
  let ws := match Workspace.addTrack base { id := "vocal", kind := .vocal, metadata := (), extras := {} } with
    | .ok w => w
    | .error _ => base
  let batches : List (TrackBatch PinNote PinPayload) := score.zipIdx.map fun (note, idx) =>
    ("vocal", [.insert note.id (if idx = 0 then none else score[idx - 1]?.map PinNote.id)],
      { elements := [(note.id, .upsert (.content note))]
        spanSnapshot := [(note.id, .upsert ((note.startTick : Coord), (note.endTick : Coord)))] })
  let ws := (Workspace.applyBatches ws ws.editVersion batches).toOption.getD ws
  match Workspace.attachPatches defaultPatchIdMinter ws patches with
  | .ok (w, _) => w
  | .error _ => ws

private def mkHistory (patches : List SvsPatch) (score : List PinNote := notes) : SvsHistory :=
  let ws := mkWorkspace patches score
  { nodes := [(0, { parent := none, record := none, checkpoint := some ws })]
    cursor := 0
    seq := 0
    rootSeq := 0
    present := ws
    checkpointInterval := 100
    maxEdges := 100 }

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["testDigest", "npTwo", "npShort", "defaultPatchIdMinter", "replay"]

private def emptySpace : Space ElemId :=
  { ids := [], seen := [], version := 0, baseVersion := 0, log := [] }

private def startOfName : String → SegmentRef → Option Coord
  | "none" => fun _ => none
  | "432" => fun _ => some 432
  | "528" => fun _ => some 528
  | "n1b528" => fun segment => if segment.unit == "n1b" then some 528 else none
  | _ => fun _ => none

private def projectIntentStep (warp : Warp) (ns : List PinNote) (noteId : ElemId)
    (payload : PinPayload) (startSel : String) :
    IO (Except ProjectionFailure (List FrameIntent)) :=
  step "NeumeCore.PinLifecycle.projectIntent" (warp, ns, noteId, payload, startSel)
    (fun (warp, ns, noteId, payload, startSel) =>
      projectIntent warp ns npTwo (startOfName startSel) noteId payload)

private def projectPatchStep (track : SvsTrack) (vb pd : Option String) (warp : Warp)
    (startSel : String) (patchId : String) :
    IO (Except ProjectionFailure (List FrameIntent)) :=
  step "NeumeCore.PinLifecycle.projectPatch" (track, vb, pd, warp, startSel, patchId)
    (fun (track, vb, pd, warp, startSel, patchId) =>
      projectPatch testDigest track vb pd npTwo warp (startOfName startSel) patchId)

def run : IO Unit := do
  -- PL01–PL02: describePayload 通道隔离
  let dp1 ← step "NeumeCore.PinLifecycle.describePayload"
    ((.pitch, .scorePitchV2 [(0, .midi 60)]) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  let dp2 ← step "NeumeCore.PinLifecycle.describePayload"
    ((.duration, .phonemeDurationV2 [{ segment := ⟨"n1", 0, 0⟩, durationTick := 96 }]) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  check "PL01 describePayload accepts matching pitch and duration payloads"
    (dp1, dp2)
    (.ok (describe .scorePitchV2), .ok (describe .phonemeDurationV2))

  let dp3 ← step "NeumeCore.PinLifecycle.describePayload"
    ((.pitch, .phonemeDurationV2 []) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  let dp4 ← step "NeumeCore.PinLifecycle.describePayload"
    ((.duration, .pitchCurveV2 []) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  let dp5 ← step "NeumeCore.PinLifecycle.describePayload"
    ((.pitch, .modelOutputV1 .duration (.duration [10])) : PinChannel × PinPayload)
    (fun (ch, pl) => describePayload ch pl)
  check "PL02 describePayload rejects cross-channel and mismatched modelOutput"
    (dp3, dp4, dp5)
    (.error (.channelPayloadMismatch .pitch .phonemeDurationV2),
      .error (.channelPayloadMismatch .duration .pitchCurveV2),
      .error (.channelPayloadMismatch .pitch .modelOutputV1))

  -- PL03–PL05: phonology_digest 门禁、modelOutput 提取拒绝、mountBase 校验
  vec "PL03 correspondence requires phonologyDigest when voicebank is present"
    "NeumeCore.PinLifecycle.deriveBase"
    ("vocal", notes, (some "vb-1" : Option String), (none : Option String), "n1",
      describe .phonemeDurationV2)
    (fun (trackId, ns, vb, ph, nid, d) => deriveBase trackId ns vb ph nid d)
    (.error (.missingPhonologyDigest "vocal"))

  vec "PL04 scoreRegionV1 succeeds even when phonologyDigest is missing"
    "NeumeCore.PinLifecycle.deriveBase"
    ("vocal", notes, (some "vb-1" : Option String), (none : Option String), "n1",
      describe .scorePitchV2)
    (fun (trackId, ns, vb, ph, nid, d) => deriveBase trackId ns vb ph nid d)
    (.ok (.scoreRegionV1 { trackId := "vocal", noteId := "n1", coordinates := "note_tick" }))

  let mb ← step "NeumeCore.PinLifecycle.mountBase"
    ("vocal", notes, (none : Option String), (none : Option String), "n1",
      describe .phonemeDurationV2,
      (some (.scoreRegionV1 (deriveScoreRegionV1 "vocal" noteA)) : Option PinBase))
    (fun (trackId, ns, vb, ph, nid, d, b) => mountBase trackId ns vb ph nid d b)
  let dbOut ← step "NeumeCore.PinLifecycle.deriveBase"
    ("vocal", notes, (none : Option String), (none : Option String), "n1", describe .modelOutputV1)
    (fun (trackId, ns, vb, ph, nid, d) => deriveBase trackId ns vb ph nid d)
  check "PL05 mountBase rejects schema mismatch and modelOutput extraction"
    (mb, dbOut)
    (.error (.pinBaseSchemaMismatch .phonemeCorrespondenceV1 .scoreRegionV1),
      .error .outputExtractionRequired)

  -- PL06–PL09: expressible 全 schema 校验
  let ex1 ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1", (.scorePitchV2 [(0, .midi 60), (479, .midi 62)] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  let ex2 ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1", (.scorePitchV2 [(480, .midi 60)] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  let ex3 ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1", (.scorePitchV2 [(-1, .midi 60)] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  check "PL06 scorePitchV2 checks half-open note span [0, span)"
    (ex1, ex2, ex3)
    (.ok (),
      .error (.pitchOffsetOutOfRange "n1" 480 480),
      .error (.pitchOffsetOutOfRange "n1" (-1) 480))

  let ex7 ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1",
      (.pitchCurveV2
        [{ offsetTick := 0, value := .midi 60, handleRight := some (600, 4) },
         { offsetTick := 479, value := .midi 62, handleLeft := some (-200, -4) }] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  check "PL07 pitchCurveV2 ignores out-of-range Bezier handles"
    ex7
    (.ok ())

  let ex8a ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1b", (.phonemeDurationV2 [{ segment := ⟨"n1", 1, 0⟩, durationTick := 96 }] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  let ex8b ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1b", (.phonemeDurationV2 [{ segment := ⟨"n1b", 0, 0⟩, durationTick := 96 }] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  let ex8c ← step "NeumeCore.PinLifecycle.expressible"
    (notes, "n1b", (.phonemeDurationV2 [{ segment := ⟨"n1", 1, 1⟩, durationTick := 96 }] : PinPayload))
    (fun (ns, nid, pl) => expressible ns npTwo nid pl)
  check "PL08 phonemeDurationV2 checks unit/member match and phoneme bounds"
    (ex8a, ex8b, ex8c)
    (.ok (),
      .error (.segmentRefMismatch "n1b" ⟨"n1b", 0, 0⟩),
      .error (.phonemeIndexOutOfRange 1 1))

  -- PL10–PL12: expressibleOrRedirect
  let brokenGroupNotes := [noteA, mkNote "n1b" 720 960 "ignored" true]
  let driftedDurPayload := PinPayload.phonemeDurationV2 [{ segment := ⟨"n1", 1, 0⟩, durationTick := 96 }]
  let er10 ← step "NeumeCore.PinLifecycle.expressibleOrRedirect"
    (notes, "n1b", driftedDurPayload)
    (fun (ns, nid, pl) => expressibleOrRedirect ns npTwo nid pl)
  check "PL10 expressibleOrRedirect keeps valid payload unredirected"
    er10
    (.ok (driftedDurPayload, false))

  let er11 ← step "NeumeCore.PinLifecycle.expressibleOrRedirect"
    (brokenGroupNotes, "n1b", driftedDurPayload)
    (fun (ns, nid, pl) => expressibleOrRedirect ns npTwo nid pl)
  check "PL11 expressibleOrRedirect rewrites drifted unit/member while keeping index"
    er11
    (.ok (.phonemeDurationV2 [{ segment := ⟨"n1b", 0, 0⟩, durationTick := 96 }], true))

  let oobDurPayload := PinPayload.phonemeDurationV2 [{ segment := ⟨"n1", 1, 1⟩, durationTick := 96 }]
  let er12 ← step "NeumeCore.PinLifecycle.expressibleOrRedirect"
    (brokenGroupNotes, "n1b", oobDurPayload)
    (fun (ns, nid, pl) => expressibleOrRedirect ns npShort nid pl)
  check "PL12 expressibleOrRedirect returns original error if redirected payload is still out of bounds"
    er12
    (.error (.segmentRefMismatch "n1b" ⟨"n1", 1, 1⟩))

  -- PL13–PL15: Lower.lower
  let pV2 : ResolvedPin :=
    { patchId := "p1", channel := .pitch, noteId := "n1b"
      descriptor := describe .scorePitchV2, baseDigest := "d"
      payload := .scorePitchV2 [(-10, .midi 60), (300, .midi 65)] }
  let cV2 : ResolvedPin :=
    { patchId := "p2", channel := .pitch, noteId := "n1b"
      descriptor := describe .pitchCurveV2, baseDigest := "d"
      payload := .pitchCurveV2
        [{ offsetTick := 10, value := .midi 62, handleRight := some (50, 2) }] }
  let lowerP1 ← step "NeumeCore.PinLifecycle.lower" ([pV2], notes)
    (fun (pins, ns) => lower pins ns)
  let lowerC1 ← step "NeumeCore.PinLifecycle.lower" ([cV2], notes)
    (fun (pins, ns) => lower pins ns)
  check "PL13 lower shifts v2 pitch/curve offsets without clamping and preserves handles"
    (lowerP1, lowerC1)
    (.ok { pitch := [("n1b", .pitchPoints [(470, .midi 60), (780, .midi 65)])], duration := [] },
      .ok { pitch := [("n1b", .pitchCurve [{ tick := 490, value := .midi 62, handleLeft := none, handleRight := some (50, 2) }])], duration := [] })

  let dV2Bad : ResolvedPin :=
    { patchId := "d1", channel := .duration, noteId := "n1b"
      descriptor := describe .phonemeDurationV2, baseDigest := "d"
      payload := .phonemeDurationV2 [{ segment := ⟨"n9", 0, 0⟩, durationTick := 96 }] }
  let lowerBad ← step "NeumeCore.PinLifecycle.lower" ([dV2Bad], notes)
    (fun (pins, ns) => lower pins ns)
  check "PL14 lower rejects drifted duration v2 segment ref loudly"
    lowerBad
    (.error (.segmentRefMismatch "n1b" ⟨"n9", 0, 0⟩))

  let pV2b : ResolvedPin :=
    { pV2 with patchId := "p1b", payload := .scorePitchV2 [(0, .midi 72)] }
  let outPin : ResolvedPin :=
    { patchId := "po", channel := .pitch, noteId := "n1b"
      descriptor := describe .modelOutputV1, baseDigest := "bo"
      payload := .modelOutputV1 .pitch (.pitch [(0, 60)]) }
  let lowerW1 ← step "NeumeCore.PinLifecycle.lower" ([pV2, pV2b], notes)
    (fun (pins, ns) => lower pins ns)
  let lowerW2 ← step "NeumeCore.PinLifecycle.lower" ([pV2, outPin], notes)
    (fun (pins, ns) => lower pins ns)
  let lowerW3 ← step "NeumeCore.PinLifecycle.lower" ([outPin, pV2], notes)
    (fun (pins, ns) => lower pins ns)
  check "PL15 lower applies later-write-wins for non-output and rejects ambiguous output pins"
    (lowerW1, lowerW2, lowerW3)
    (.ok { pitch := [("n1b", .pitchPoints [(480, .midi 72)])], duration := [] },
      .error (.ambiguousOutputPins .pitch "n1b"),
      .error (.ambiguousOutputPins .pitch "n1b"))

  -- PL17–PL19: adjudicate 与三阶段 checkedProbe
  let staleOutPatch : SvsPatch :=
    mkPatch "out1" "missing" .pitch "stale" (.modelOutputV1 .pitch (.pitch [(0, 60)]))
  let adj17 ← step "NeumeCore.PinLifecycle.adjudicate"
    ("vocal", notes, (none : Option String), (none : Option String), [staleOutPatch],
      ({} : SvsExtras))
    (fun (tid, ns, vb, pd, ps, ex) => adjudicate testDigest tid ns vb pd ps ex)
  check "PL17 adjudicate skips modelOutputV1 patches" adj17 []

  -- 默认 space 无存活音符，ordinal 锚未对齐
  let deadPatch : SvsPatch :=
    mkPatch "dead1" "n1" .pitch "stale" (.scorePitchV2 [(0, .midi 60)])
  let is17a ← step "NeumeCore.PinLifecycle.inspectSupport"
    ("vocal", notes, (none : Option String), (none : Option String),
      { deadPatch with anchorVersion := 99 })
    (fun (tid, ns, vb, pd, p) => inspectSupport testDigest tid ns vb pd p)
  check "PL17a unknown structural version is not a digest mismatch"
    (match is17a with
     | .error (.anchorFailed (.unsupportedVersion key 99)) => key == scoreRegionAnchorKey
     | _ => false) true
  let cp18 ← step "NeumeCore.PinLifecycle.checkedProbe"
    ("vocal", notes, (none : Option String), (none : Option String), [deadPatch],
      ({} : ProbeInput), emptySpace, ({} : SvsExtras))
    (fun (tid, ns, vb, pd, ps, probe, space, ex) =>
      checkedProbe testDigest tid ns vb pd ps probe space ex)
  check "PL18 checkedProbe static transport vetoes before lowering"
    cp18
    (.failed [{ stage := .static, trackId := "vocal", patchId := some "dead1",
                noteId := some "n1", channel := some .pitch, reason := .staticTransportFailed (.discarded "unaligned") }])

  let oldCoDigest :=
    match deriveBase "vocal" notes none (some "ph/1") "n1b" (describe .phonemeDurationV2) with
    | .ok b => testDigest b
    | .error _ => ""
  let driftedDurPatch : SvsPatch :=
    mkPatch "dur1" "n1b" .duration oldCoDigest driftedDurPayload
  let liveSpace : Space ElemId :=
    { ids := ["n1", "n1b"], seen := ["n1", "n1b"], version := 0, baseVersion := 0, log := [] }
  let cp19 ← step "NeumeCore.PinLifecycle.checkedProbe"
    ("vocal", brokenGroupNotes, (none : Option String), (some "ph/1"), [driftedDurPatch],
      ({} : ProbeInput), liveSpace, ({} : SvsExtras))
    (fun (tid, ns, vb, pd, ps, probe, space, ex) =>
      checkedProbe testDigest tid ns vb pd ps probe space ex)
  check "PL19 checkedProbe aggregates both lowering pin error and probe identity conflict"
    cp19
    (.failed
      [{ stage := .pin, trackId := "vocal", reason := .segmentRefMismatch "n1b" ⟨"n1", 1, 0⟩ },
       { stage := .probe, trackId := "vocal", patchId := some "dur1",
         noteId := some "n1b", channel := some .duration, reason := .baseChanged }])

  let is29 ← step "NeumeCore.PinLifecycle.inspectSupport"
    ("vocal", brokenGroupNotes, (none : Option String), (some "ph/1"), driftedDurPatch)
    (fun (tid, ns, vb, pd, p) => inspectSupport testDigest tid ns vb pd p)
  check "PL29 probe exposes previous and current duration support"
    (match is29 with
     | .ok (.changed position expected observed) =>
       position == "n1b" && expected == oldCoDigest && observed != expected
     | _ => false) true

  -- PL20–PL22: planRepatch / runRepatch / replacePin 与 History 集成
  let badPitchPatch : SvsPatch :=
    mkPatch "badp" "n1" .pitch "stale" (.scorePitchV2 [(999, .midi 60)])
  let hBad := mkHistory [badPitchPatch]
  let rr20 ← step "NeumeCore.PinLifecycle.runRepatch"
    (hBad, "vocal", (none : Option String), (none : Option String),
      [("badp", "badp2")], (0 : NodeId))
    (fun (h, tid, vb, pd, targets, pin) => runRepatch testDigest h tid vb pd npTwo targets pin)
  check "PL20 all-degraded repatch emits zero history edges"
    (match rr20 with
     | .ok (next, plan) => next == hBad && plan.discards.isEmpty && plan.attaches.isEmpty
     | .error _ => false) true

  let hMix := mkHistory [driftedDurPatch, badPitchPatch] brokenGroupNotes
  let rr21 ← step "NeumeCore.PinLifecycle.runRepatch"
    (hMix, "vocal", (none : Option String), (some "ph/1"),
      [("dur1", "dur2"), ("badp", "badp2")], (0 : NodeId))
    (fun (h, tid, vb, pd, targets, pin) => runRepatch testDigest h tid vb pd npTwo targets pin)
  let repatchRes := do
    let (h1, planMix) ← rr21
    let h0 ← (History.undo (Command.executeReplay defaultPatchIdMinter) h1).mapError LifecycleError.commitFailed
    pure (h1.seq, planMix.results, h0.present == hMix.present)
  check "PL21 mixed repatch commits single edge, redirects duration, preserves degraded, undoes in 1 step"
    (match repatchRes with | .ok x => some x | .error _ => none)
    (some (1,
      [{ patchId := "dur1", status := .repatched true },
       { patchId := "badp", status := .degraded (.pitchOffsetOutOfRange "n1" 999 480) }],
      true))

  let initialPitchPatch : SvsPatch :=
    mkPatch "lp1" "n1" .pitch "old" (.scorePitchV2 [(0, .midi 60)])
  let hRep := mkHistory [initialPitchPatch]
  let v2NewPayload := PinPayload.scorePitchV2 [(0, .midi 64)]
  let rp22 ← step "NeumeCore.PinLifecycle.replacePin"
    (hRep, "vocal", (none : Option String), (none : Option String), "lp1", "vp2",
      v2NewPayload, some (0 : NodeId))
    (fun (h, tid, vb, pd, pid, npid, pl, pin) =>
      replacePin testDigest h tid vb pd npTwo pid npid pl pin)
  let repOutcome :=
    match rp22 with
    | .ok (h1, newId, schema) =>
        match History.undo (Command.executeReplay defaultPatchIdMinter) h1 with
        | .ok h0 => some (h1.seq, newId, schema, h0.present == hRep.present)
        | .error _ => none
    | .error _ => none
  check "PL22 replacePin updates score points in 1 edge and undoes cleanly"
    repOutcome
    (some (1, "vp2", .scorePitchV2, true))

  let errOf := fun res => match res with | .error e => some e | .ok _ => none
  let rp23a ← step "NeumeCore.PinLifecycle.replacePin"
    (hRep, "vocal", (none : Option String), (none : Option String), "lp1", "vp2",
      (.modelOutputV1 .pitch (.pitch [(0, 60)]) : PinPayload), some (0 : NodeId))
    (fun (h, tid, vb, pd, pid, npid, pl, pin) =>
      replacePin testDigest h tid vb pd npTwo pid npid pl pin)
  let rp23b ← step "NeumeCore.PinLifecycle.replacePin"
    (hRep, "vocal", (none : Option String), (none : Option String), "lp1", "vp2",
      v2NewPayload, some (99 : NodeId))
    (fun (h, tid, vb, pd, pid, npid, pl, pin) =>
      replacePin testDigest h tid vb pd npTwo pid npid pl pin)
  check "PL23 replacePin rejects modelOutputV1 target and stalePin"
    [errOf rp23a, errOf rp23b]
    [some .outputExtractionRequired,
     some (.stalePin 99 0)]

  let foreignPatch := { initialPitchPatch with trackId := "other" }
  let pr24 ← step "NeumeCore.PinLifecycle.planRepatch"
    ("vocal", notes, (none : Option String), (none : Option String),
      [(foreignPatch, "fresh")], ({} : SvsExtras))
    (fun (tid, ns, vb, pd, targets, ex) => planRepatch testDigest tid ns vb pd npTwo targets ex)
  check "PL24 foreign preview cannot discard or attach on another track"
    pr24
    ⟨[], [], [⟨"lp1", .degraded (.wrongTrack "vocal" "other")⟩]⟩
  let rp25 ← step "NeumeCore.PinLifecycle.replacePin"
    (mkHistory [initialPitchPatch] [], "vocal", (none : Option String), (none : Option String),
      "lp1", "fresh", v2NewPayload, (none : Option NodeId))
    (fun (h, tid, vb, pd, pid, npid, pl, pin) =>
      replacePin testDigest h tid vb pd npTwo pid npid pl pin)
  check "PL25 replacePin requires an actual workspace note"
    (errOf rp25) (some (.unknownNote "n1"))
  let rp26 ← step "NeumeCore.PinLifecycle.replacePin"
    (hRep, "vocal", (none : Option String), (none : Option String), "lp1", "lp1",
      v2NewPayload, (none : Option NodeId))
    (fun (h, tid, vb, pd, pid, npid, pl, pin) =>
      replacePin testDigest h tid vb pd npTwo pid npid pl pin)
  check "PL26 reused ID is not a dead source"
    (errOf rp26)
    (some (.commitFailed (.execFailed (.trackInvalid "vocal" (.duplicatePatchId "lp1")))))
  let replay := Command.executeReplay (V := PinNote) (Meta := Unit) (Extras := SvsExtras)
    (Payload := PinPayload) defaultPatchIdMinter
  let .ok added := History.run replay hRep
      (.addTrack { id := "other", kind := .vocal, metadata := (), extras := {} }) none none
    | throw (IO.userError "add track fixture")
  let .ok both := History.run replay added (.attachPatches [foreignPatch]) none none
    | throw (IO.userError "attach fixture")
  let rq27 ← step "NeumeCore.PinLifecycle.runRepatch"
    (both, "vocal", (none : Option String), (none : Option String), [("lp1", "fresh")], (0 : NodeId))
    (fun (h, tid, vb, pd, targets, pin) => runRepatch testDigest h tid vb pd npTwo targets pin)
  check "PL27 repatch rejects an earlier cursor"
    (match rq27 with | .error reason => some reason | _ => none) (some (.stalePin 0 both.cursor))
  let rq28 ← step "NeumeCore.PinLifecycle.runRepatch"
    (both, "vocal", (none : Option String), (none : Option String), [("lp1", "fresh")], both.cursor)
    (fun (h, tid, vb, pd, targets, pin) => runRepatch testDigest h tid vb pd npTwo targets pin)
  check "PL28 same ID on another track remains untouched"
    (match rq28 with
     | .error _ => false
     | .ok (next, _) =>
       let other := Workspace.fetchTrack next.present "other"
       let vocal := Workspace.fetchTrack next.present "vocal"
       other == Workspace.fetchTrack both.present "other" &&
         vocal.toOption.map (fun track => track.patches.map EditPatch.pid) == some ["fresh"]) true

  let .ok steady := WarpProvider.tempoWarp [(0, 120000)] 100 480 960 | throw (IO.userError "steady tempo")
  let .ok slower := WarpProvider.tempoWarp [(0, 120000), (480, 60000)] 100 480 960
    | throw (IO.userError "tempo change")
  let relative := PinPayload.pitchOffsetV2 [(48, -2)]
  let pi30a ← projectIntentStep steady notes "n1b" relative "none"
  let pi30b ← projectIntentStep slower notes "n1b" relative "none"
  check "PL30 local ticks shift to different exact frames without retuning"
    (pi30a.toOption, pi30b.toOption)
    (some [.point .pitchOffset 55 (.offset (-2))],
      some [.point .pitchOffset 60 (.offset (-2))])
  let duration := PinPayload.phonemeDurationV2 [⟨⟨"n1", 0, 0⟩, 96⟩]
  let pi31 ← projectIntentStep slower notes "n1" duration "432"
  check "PL31 duration across tempo boundary uses both endpoints"
    pi31.toOption
    (some [.duration ⟨"n1", 0, 0⟩ 45 15])
  let pi32 ← projectIntentStep steady notes "n1" duration "none"
  check "PL32 missing start is not silently replaced by note onset"
    (match pi32 with
     | .error (.missingStart _) => true | _ => false) true
  let pi33 ← projectIntentStep slower brokenGroupNotes "n1b" driftedDurPayload "n1b528"
  check "PL33 regrouped duration uses the redirected reference for alignment"
    pi33.toOption
    (some [.duration ⟨"n1b", 0, 0⟩ 60 20])
  let .ok live := Workspace.fetchTrack (mkWorkspace [] notes) "vocal" | throw (IO.userError "track")
  let mounted := EditPatch.mkSvs "dur" "vocal" "n1b" .duration oldCoDigest driftedDurPayload live.space.version
  let pp34a ← projectPatchStep { live with patches := [mounted] } none (some "ph/1") slower "528" "dur"
  let pp34b ← projectPatchStep { live with patches := [mounted] } none (some "ph/2") slower "528" "dur"
  let pp34c ← projectPatchStep { live with patches := [mounted] } none (some "ph/1") slower "528" "dur"
  let initial := pp34a.toOption
  let blocked := match pp34b with | .error (.invalid .baseChanged) => true | _ => false
  check "PL34 restoring correspondence reprojects the same duration intent without rebinding"
    (initial, blocked, pp34c.toOption)
    (some [.duration ⟨"n1", 1, 0⟩ 60 20], true, initial)
  IO.println s!"All {← suiteCount} NeumeCore PinLifecycle checks passed."

end NeumeCore.PinLifecycleChecks
