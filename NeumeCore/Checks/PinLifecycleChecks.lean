import NeumeCore.Checks.Support
import NeumeCore.SVS.PinLifecycleLaws

/-!
# NeumeCore.PinLifecycleChecks

D4 Pin 生命周期编排的可执行检查（34 项）：
- `describePayload` 通道隔离；
- `phonology_digest` 缺失门禁、`modelOutputV1` 提取拒绝、`mountBase` schema 校验；
- `expressible` 全 schema 界内/handle/ref 校验；
- `expressibleOrRedirect` 机械重定与原错保底；
- `Lower.lower` 无裁剪偏移、handle 透传、later-write-wins、`ambiguousOutputPins` 与回退矩阵；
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
    pitch := 60
    lyric := some lyric
    explicitPhonemes := none
    melismaFlag := melisma }

private def noteA := mkNote "n1" 0 480 "la"
private def noteB := mkNote "n1b" 480 720 "ignored" true
private def notes := [noteA, noteB]

private def testDigest : PinBase → String
  | .pinInputV1 b =>
      s!"v1:{b.voicebank.getD ""}:{b.lyric.getD ""}:{match b.group with | .head => "h" | .continuation id _ _ => s!"c:{id}"}"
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

def run : IO Unit := do
  -- PL01–PL02: describePayload 通道隔离
  check "PL01 describePayload accepts matching pitch and duration payloads"
    (describePayload .pitch (.scorePitchV2 [(0, 60)]),
      describePayload .duration (.phonemeDurationV2 [{ segment := ⟨"n1", 0, 0⟩, durationTick := 96 }]))
    (.ok (describe .scorePitchV2), .ok (describe .phonemeDurationV2))

  check "PL02 describePayload rejects cross-channel and mismatched modelOutput"
    (describePayload .pitch (.phonemeDurationV1 [(0, 96)]),
      describePayload .duration (.pitchCurveV2 []),
      describePayload .pitch (.modelOutputV1 .duration (.duration [10])))
    (.error (.channelPayloadMismatch .pitch .phonemeDurationV1),
      .error (.channelPayloadMismatch .duration .pitchCurveV2),
      .error (.channelPayloadMismatch .pitch .modelOutputV1))

  -- PL03–PL05: phonology_digest 门禁、modelOutput 提取拒绝、mountBase 校验
  check "PL03 correspondence requires phonologyDigest when voicebank is present"
    (deriveBase "vocal" notes (some "vb-1") none "n1" (describe .phonemeDurationV2))
    (.error (.missingPhonologyDigest "vocal"))

  check "PL04 scoreRegionV1 succeeds even when phonologyDigest is missing"
    (deriveBase "vocal" notes (some "vb-1") none "n1" (describe .scorePitchV2))
    (.ok (.scoreRegionV1 { trackId := "vocal", noteId := "n1", coordinates := "note_tick" }))

  check "PL05 mountBase rejects schema mismatch and modelOutput extraction"
    (mountBase "vocal" notes none none "n1" (describe .scorePitchV2)
        (some (.pinInputV1 (derivePinInputV1 none noteA ⟨"n1", "n1", 0, false⟩ noteA))),
      deriveBase "vocal" notes none none "n1" (describe .modelOutputV1))
    (.error (.pinBaseSchemaMismatch .scoreRegionV1 .pinInputV1),
      .error .outputExtractionRequired)

  -- PL06–PL09: expressible 全 schema 校验
  check "PL06 scorePitchV2 checks half-open note span [0, span)"
    (expressible notes npTwo "n1" (.scorePitchV2 [(0, 60), (479, 62)]),
      expressible notes npTwo "n1" (.scorePitchV2 [(480, 60)]),
      expressible notes npTwo "n1" (.scorePitchV2 [(-1, 60)]))
    (.ok (),
      .error (.pitchOffsetOutOfRange "n1" 480 480),
      .error (.pitchOffsetOutOfRange "n1" (-1) 480))

  check "PL07 pitchCurveV2 ignores out-of-range Bezier handles"
    (expressible notes npTwo "n1"
      (.pitchCurveV2
        [{ offsetTick := 0, value := 60, handleRight := some (600, 4) },
         { offsetTick := 479, value := 62, handleLeft := some (-200, -4) }]))
    (.ok ())

  check "PL08 phonemeDurationV2 checks unit/member match and phoneme bounds"
    (expressible notes npTwo "n1b"
        (.phonemeDurationV2 [{ segment := ⟨"n1", 1, 0⟩, durationTick := 96 }]),
      expressible notes npTwo "n1b"
        (.phonemeDurationV2 [{ segment := ⟨"n1b", 0, 0⟩, durationTick := 96 }]),
      expressible notes npTwo "n1b"
        (.phonemeDurationV2 [{ segment := ⟨"n1", 1, 1⟩, durationTick := 96 }]))
    (.ok (),
      .error (.segmentRefMismatch "n1b" ⟨"n1b", 0, 0⟩),
      .error (.phonemeIndexOutOfRange 1 1))

  check "PL09 phonemeDurationV1 checks negative index and missing probe"
    (expressible notes npTwo "n1" (.phonemeDurationV1 [(-1, 96)]),
      expressible notes (fun _ => (none : Option (List String))) "n1" (.phonemeDurationV1 [(0, 96)]))
    (.error (.invalidDurationIndex (-1)),
      .error (.unknownNote "n1"))

  -- PL10–PL12: expressibleOrRedirect
  let brokenGroupNotes := [noteA, mkNote "n1b" 720 960 "ignored" true]
  let driftedDurPayload := PinPayload.phonemeDurationV2 [{ segment := ⟨"n1", 1, 0⟩, durationTick := 96 }]
  check "PL10 expressibleOrRedirect keeps valid payload unredirected"
    (expressibleOrRedirect notes npTwo "n1b" driftedDurPayload)
    (.ok (driftedDurPayload, false))

  check "PL11 expressibleOrRedirect rewrites drifted unit/member while keeping index"
    (expressibleOrRedirect brokenGroupNotes npTwo "n1b" driftedDurPayload)
    (.ok (.phonemeDurationV2 [{ segment := ⟨"n1b", 0, 0⟩, durationTick := 96 }], true))

  let oobDurPayload := PinPayload.phonemeDurationV2 [{ segment := ⟨"n1", 1, 1⟩, durationTick := 96 }]
  check "PL12 expressibleOrRedirect returns original error if redirected payload is still out of bounds"
    (expressibleOrRedirect brokenGroupNotes npShort "n1b" oobDurPayload)
    (.error (.segmentRefMismatch "n1b" ⟨"n1", 1, 1⟩))

  -- PL13–PL16: Lower.lower 与回退矩阵
  let pV2 : ResolvedPin :=
    { patchId := "p1", channel := .pitch, noteId := "n1b"
      descriptor := describe .scorePitchV2, baseDigest := "d"
      payload := .scorePitchV2 [(-10, 60), (300, 65)] }
  let cV2 : ResolvedPin :=
    { patchId := "p2", channel := .pitch, noteId := "n1b"
      descriptor := describe .pitchCurveV2, baseDigest := "d"
      payload := .pitchCurveV2 [{ offsetTick := 10, value := 62, handleRight := some (50, 2) }] }
  check "PL13 lower shifts v2 pitch/curve offsets without clamping and preserves handles"
    (lower [pV2] notes, lower [cV2] notes)
    (.ok { pitch := [("n1b", .pitchPoints [(470, 60), (780, 65)])], duration := [] },
      .ok { pitch := [("n1b", .pitchCurve [{ tick := 490, value := 62, handleLeft := none, handleRight := some (50, 2) }])], duration := [] })

  let dV2Bad : ResolvedPin :=
    { patchId := "d1", channel := .duration, noteId := "n1b"
      descriptor := describe .phonemeDurationV2, baseDigest := "d"
      payload := .phonemeDurationV2 [{ segment := ⟨"n9", 0, 0⟩, durationTick := 96 }] }
  check "PL14 lower rejects drifted duration v2 segment ref loudly"
    (lower [dV2Bad] notes)
    (.error (.segmentRefMismatch "n1b" ⟨"n9", 0, 0⟩))

  let pV2b : ResolvedPin := { pV2 with patchId := "p1b", payload := .scorePitchV2 [(0, 72)] }
  let outPin : ResolvedPin :=
    { patchId := "po", channel := .pitch, noteId := "n1b"
      descriptor := describe .modelOutputV1, baseDigest := "bo"
      payload := .modelOutputV1 .pitch (.pitch [(0, 60)]) }
  check "PL15 lower applies later-write-wins for non-output and rejects ambiguous output pins"
    (lower [pV2, pV2b] notes,
      lower [pV2, outPin] notes,
      lower [outPin, pV2] notes)
    (.ok { pitch := [("n1b", .pitchPoints [(480, 72)])], duration := [] },
      .error (.ambiguousOutputPins .pitch "n1b"),
      .error (.ambiguousOutputPins .pitch "n1b"))

  let legacyResolved : ResolvedPin :=
    { patchId := "lp", channel := .pitch, noteId := "n1"
      descriptor := describe .pitchPointsV1, baseDigest := "d"
      payload := .pitchPointsV1 [(0, 60)] }
  let fallbackPins : LoweredPins := { pitch := [("n1", .pitchPoints [(0, 60)])], duration := [] }
  check "PL16 loweredPins fallback allows legacy only with checked_pins and rejects v2"
    (loweredPins { hasLowerPins := false, hasCheckedPins := true } notes [legacyResolved] fallbackPins,
      loweredPins { hasLowerPins := false, hasCheckedPins := false } notes [legacyResolved] fallbackPins,
      loweredPins { hasLowerPins := false, hasCheckedPins := true } notes [legacyResolved, pV2] fallbackPins)
    (.ok fallbackPins,
      .error .missingPinLowering,
      .error (.unsupportedPinSchema .scorePitchV2))

  -- PL17–PL19: adjudicate 与三阶段 checkedProbe
  let staleOutPatch : SvsPatch :=
    mkPatch "out1" "missing" .pitch "stale" (.modelOutputV1 .pitch (.pitch [(0, 60)]))
  check "PL17 adjudicate skips modelOutputV1 patches"
    (adjudicate testDigest "vocal" notes none none [staleOutPatch])
    []

  -- 默认 space 无存活音符，ordinal 锚未对齐
  let deadPatch : SvsPatch :=
    mkPatch "dead1" "n1" .pitch "stale" (.scorePitchV2 [(0, 60)])
  check "PL18 checkedProbe static transport vetoes before lowering"
    (checkedProbe testDigest {} "vocal" notes none none [deadPatch] {} {})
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
  check "PL19 checkedProbe aggregates both lowering pin error and probe identity conflict"
    (checkedProbe testDigest {} "vocal" brokenGroupNotes none (some "ph/1") [driftedDurPatch] {} {}
      liveSpace)
    (.failed
      [{ stage := .pin, trackId := "vocal", reason := .segmentRefMismatch "n1b" ⟨"n1", 1, 0⟩ },
       { stage := .probe, trackId := "vocal", patchId := some "dur1",
         noteId := some "n1b", channel := some .duration, reason := .baseChanged }])

  check "PL29 probe exposes previous and current duration support"
    (match inspectSupport testDigest "vocal" brokenGroupNotes none (some "ph/1") driftedDurPatch with
     | .ok (.changed position expected observed) =>
       position == "n1b" && expected == oldCoDigest && observed != expected
     | _ => false) true

  -- PL20–PL22: planRepatch / runRepatch / replacePin 与 History 集成
  let badPitchPatch : SvsPatch :=
    mkPatch "badp" "n1" .pitch "stale" (.scorePitchV2 [(999, 60)])
  let hBad := mkHistory [badPitchPatch]
  check "PL20 all-degraded repatch emits zero history edges"
    (match runRepatch testDigest hBad "vocal" none none npTwo [("badp", "badp2")] 0 with
     | .ok (next, plan) => next == hBad && plan.discards.isEmpty && plan.attaches.isEmpty
     | .error _ => false) true

  let hMix := mkHistory [driftedDurPatch, badPitchPatch] brokenGroupNotes
  let repatchRes := do
    let (h1, planMix) ← runRepatch testDigest hMix "vocal" none (some "ph/1") npTwo
      [("dur1", "dur2"), ("badp", "badp2")] 0
    let h0 ← (History.undo (Command.executeReplay defaultPatchIdMinter) h1).mapError LifecycleError.commitFailed
    pure (h1.seq, planMix.results, h0.present == hMix.present)
  check "PL21 mixed repatch commits single edge, redirects duration, preserves degraded, undoes in 1 step"
    (match repatchRes with | .ok x => some x | .error _ => none)
    (some (1,
      [{ patchId := "dur1", status := .repatched true },
       { patchId := "badp", status := .degraded (.pitchOffsetOutOfRange "n1" 999 480) }],
      true))

  let legacyPitchPatch : SvsPatch :=
    mkPatch "lp1" "n1" .pitch "old" (.pitchPointsV1 [(0, 60)])
  let hRep := mkHistory [legacyPitchPatch]
  let v2NewPayload := PinPayload.scorePitchV2 [(0, 64)]
  let repOutcome :=
    match replacePin testDigest hRep "vocal" none none npTwo "lp1" "vp2" v2NewPayload (some 0) with
    | .ok (h1, newId, schema) =>
        match History.undo (Command.executeReplay defaultPatchIdMinter) h1 with
        | .ok h0 => some (h1.seq, newId, schema, h0.present == hRep.present)
        | .error _ => none
    | .error _ => none
  check "PL22 replacePin upgrades legacy->v2 in 1 edge and undoes cleanly"
    repOutcome
    (some (1, "vp2", .scorePitchV2, true))

  let errOf := fun res => match res with | .error e => some e | .ok _ => none
  check "PL23 replacePin rejects v2->legacy downgrade, modelOutputV1 target, and stalePin"
    [errOf (replacePin testDigest hRep "vocal" none none npTwo "lp1" "vp2"
        (.modelOutputV1 .pitch (.pitch [(0, 60)])) (some 0)),
     errOf (replacePin testDigest hRep "vocal" none none npTwo "lp1" "vp2"
        v2NewPayload (some 99)),
     errOf (replacePin testDigest (mkHistory [{ legacyPitchPatch with payload := v2NewPayload }])
        "vocal" none none npTwo "lp1" "lp2" (.pitchPointsV1 [(0, 60)]) (some 0))]
    [some .outputExtractionRequired,
     some (.stalePin 99 0),
     some (.pinSchemaDowngrade .scorePitchV2 .pitchPointsV1)]

  let foreignPatch := { legacyPitchPatch with trackId := "other" }
  check "PL24 foreign preview cannot discard or attach on another track"
    (planRepatch testDigest "vocal" notes none none npTwo [(foreignPatch, "fresh")])
    ⟨[], [], [⟨"lp1", .degraded (.wrongTrack "vocal" "other")⟩]⟩
  check "PL25 replacePin requires an actual workspace note"
    (errOf (replacePin testDigest (mkHistory [legacyPitchPatch] []) "vocal" none none npTwo
      "lp1" "fresh" v2NewPayload)) (some (.unknownNote "n1"))
  check "PL26 reused ID is not a dead source"
    (errOf (replacePin testDigest hRep "vocal" none none npTwo "lp1" "lp1" v2NewPayload))
    (some (.commitFailed (.execFailed (.trackInvalid "vocal" (.duplicatePatchId "lp1")))))
  let replay := Command.executeReplay (V := PinNote) (Meta := Unit) (Extras := SvsExtras)
    (Payload := PinPayload) defaultPatchIdMinter
  let .ok added := History.run replay hRep
      (.addTrack { id := "other", kind := .vocal, metadata := (), extras := {} }) none none
    | throw (IO.userError "add track fixture")
  let .ok both := History.run replay added (.attachPatches [foreignPatch]) none none
    | throw (IO.userError "attach fixture")
  let request := runRepatch testDigest both "vocal" none none npTwo [("lp1", "fresh")]
  check "PL27 repatch rejects an earlier cursor"
    (match request 0 with | .error reason => some reason | _ => none) (some (.stalePin 0 both.cursor))
  check "PL28 same ID on another track remains untouched"
    (match request both.cursor with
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
  let project := fun warp payload => projectIntent warp notes npTwo (fun _ => none) "n1b" payload
  check "PL30 local ticks shift to different exact frames without retuning"
    ((project steady relative).toOption, (project slower relative).toOption)
    (some [.point .pitchOffset 55 (-2)], some [.point .pitchOffset 60 (-2)])
  let duration := PinPayload.phonemeDurationV2 [⟨⟨"n1", 0, 0⟩, 96⟩]
  check "PL31 duration across tempo boundary uses both endpoints"
    (projectIntent slower notes npTwo (fun _ => some 432) "n1" duration).toOption
    (some [.duration ⟨"n1", 0, 0⟩ 45 15])
  check "PL32 missing start is not silently replaced by note onset"
    (match projectIntent steady notes npTwo (fun _ => none) "n1" duration with
     | .error (.missingStart _) => true | _ => false) true
  check "PL33 regrouped duration uses the redirected reference for alignment"
    (projectIntent slower brokenGroupNotes npTwo (fun segment =>
      if segment.unit == "n1b" then some 528 else none) "n1b" driftedDurPayload).toOption
    (some [.duration ⟨"n1b", 0, 0⟩ 60 20])
  let .ok live := Workspace.fetchTrack (mkWorkspace [] notes) "vocal" | throw (IO.userError "track")
  let mounted := EditPatch.mkSvs "dur" "vocal" "n1b" .duration oldCoDigest driftedDurPayload live.space.version
  let render := fun dictionary => projectPatch testDigest { live with patches := [mounted] }
    none (some dictionary) npTwo slower (fun _ => some 528) "dur"
  check "PL34 frame projection respects correspondence support before applying duration"
    ((render "ph/1").toOption, (match render "ph/2" with | .error (.invalid .baseChanged) => true | _ => false))
    (some [.duration ⟨"n1", 1, 0⟩ 60 20], true)
  IO.println "All 34 NeumeCore PinLifecycle checks passed."

end NeumeCore.PinLifecycleChecks
