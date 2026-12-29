import NeumeCore.Checks.Support
import NeumeCore.SVS.OutputLaws
import NeumeCore.SVS.PinTransfer

/-!
# NeumeCore.OutputChecks

D5 可执行检查（28 项）：在上游实现的输出 pin 测试之上加强，
覆盖局部底料投影、预算/点列校验、精确有理数插值、`applyValues`、`merge` 快照隔离与上游否决、
`OutputPipeline` 级联与下游失败保上游、`OutputEditor` 阻断/过期/降级与双向隔离墙。
-/

set_option autoImplicit false

namespace NeumeCore.OutputChecks

open NeumeCore.CheckSupport

open NeumeCore
open NeumeCore.Output

private def q (num den : Int) : Coord := Rat.divInt num den

private def testDigest (base : OutputBase) : String :=
  toString (repr base)

private def seg1a : OutputSegment :=
  { noteId := some "n1", language := "zh", symbol := "l", startFrame := 0, endFrame := 20 }

private def seg1b : OutputSegment :=
  { noteId := some "n1", language := "zh", symbol := "a", startFrame := 20, endFrame := 48 }

private def seg2a : OutputSegment :=
  { noteId := some "n2", language := "zh", symbol := "m", startFrame := 48, endFrame := 58 }

private def seg2b : OutputSegment :=
  { noteId := some "n2", language := "zh", symbol := "i", startFrame := 58, endFrame := 80 }

private def durPacket : OutputPacket :=
  { channel := .duration
    values := .duration [20, 28, 10, 22]
    segments := [seg1a, seg1b, seg2a, seg2b]
    entries := []
    projections := []
    frameRate := 100
    frameOffset := 0
    available := true }

private def smallSeg1 : OutputSegment :=
  { noteId := some "n1", language := "zh", symbol := "l", startFrame := 0, endFrame := 4 }

private def smallSeg2 : OutputSegment :=
  { noteId := some "n1", language := "zh", symbol := "a", startFrame := 4, endFrame := 12 }

private def smallSeg3 : OutputSegment :=
  { noteId := some "n2", language := "zh", symbol := "i", startFrame := 12, endFrame := 16 }

private def pitchPacket : OutputPacket :=
  { channel := .pitch
    values := .pitch (List.replicate 16 (60 : Coord))
    segments := [smallSeg1, smallSeg2, smallSeg3]
    entries := []
    projections := []
    frameRate := 100
    frameOffset := 10
    available := true }

private def regeneratedPacket : OutputPacket :=
  { pitchPacket with values := PacketValues.pitch (List.replicate 16 (121/2 : Coord)) }

private def shiftedRegenerated : OutputPacket :=
  { regeneratedPacket with frameOffset := 22 }

private def goodProducer : OutputProducer :=
  { runDuration := .ok durPacket
    runPitch := fun afterDur =>
      let total :=
        match afterDur.values with
        | .duration ds => sumNat ds
        | .pitch _ => 0
      .ok
        { afterDur with
          channel := .pitch
          values := .pitch (List.replicate total (60 : Coord)) } }

private def failingPitchProducer : OutputProducer :=
  { runDuration := .ok durPacket
    runPitch := fun _ => .error "pitch_model_unavailable" }

private def transportedProducer : OutputProducer :=
  { runDuration := .ok durPacket
    runPitch := fun _ => .ok shiftedRegenerated }

private def producerOf (name : String) : OutputProducer :=
  match name with
  | "good" => goodProducer
  | "failing" => failingPitchProducer
  | "transported" => transportedProducer
  | _ => goodProducer

private def contextOf (name : String) : RenderContext :=
  match name with
  | "translated" =>
      { frameWarp := fun _ _ => Warp.pieces [⟨10, 14, 22, 26⟩, ⟨14, 22, 26, 34⟩] }
  | "resample" =>
      { frameWarp := fun _ _ => Warp.pieces [⟨10, 14, 22, 27⟩, ⟨14, 22, 27, 34⟩] }
  | "gap" =>
      { frameWarp := fun _ _ => Warp.pieces [⟨10, 14, 22, 26⟩, ⟨15, 22, 27, 34⟩] }
  | "shrink" =>
      { frameWarp := fun _ _ => Warp.pieces [⟨10, 15, 22, 27⟩, ⟨14, 22, 26, 34⟩] }
  | _ => {}

private def projectStep (packet : OutputPacket) (noteId : ElemId) :
    IO (Except OutputConflictReason OutputProjection) :=
  step "NeumeCore.Output.project" (packet, noteId)
    (fun (packet, noteId) => project packet noteId)

private def validateStep (channel : OutputChannel) (payload : OutputPayload)
    (proj : OutputProjection) : IO (Except OutputConflictReason Unit) :=
  step "NeumeCore.Output.validate" (channel, payload, proj)
    (fun (channel, payload, proj) => validate channel payload proj)

private def interpolateStep (points : List (Int × Coord)) (frame : Int) : IO Coord :=
  step "NeumeCore.Output.interpolate" (points, frame)
    (fun (points, frame) => interpolate points frame)

private def applyValuesStep (packet : OutputPacket) (proj : OutputProjection)
    (payload : OutputPayload) : IO OutputPacket :=
  step "NeumeCore.Output.applyValues" (packet, proj, payload)
    (fun (packet, proj, payload) => applyValues packet proj payload)

private def mergeStep (context : String) (packet : OutputPacket)
    (pins : List (ElemId × OutputPin)) : IO OutputPacket :=
  step "NeumeCore.Output.merge" (context, packet, pins)
    (fun (context, packet, pins) => merge testDigest packet pins (contextOf context))

private def extractStep (packets : List OutputPacket) : IO ExtractedOutput :=
  step "NeumeCore.Output.extractFromPackets" packets extractFromPackets

private def fetchRegionStep (extracted : ExtractedOutput) (noteId : ElemId)
    (channel : OutputChannel) : IO (Except OutputEditorError OutputProjection) :=
  step "NeumeCore.Output.fetchRegion" (extracted, noteId, channel)
    (fun (extracted, noteId, channel) => fetchRegion extracted noteId channel)

private def outputPutStep (extracted : ExtractedOutput) (patches : List SlotPatch)
    (newPatchId : String) (noteId : ElemId) (channel : OutputChannel)
    (payload : OutputPayload) (expectedDigest : String) (tolerance : Option Coord := none) :
    IO (Except OutputEditorError (List SlotPatch)) :=
  step "NeumeCore.Output.outputPut"
    (extracted, patches, newPatchId, noteId, channel, payload, expectedDigest, tolerance)
    (fun (extracted, patches, newPatchId, noteId, channel, payload, expectedDigest, tolerance) =>
      outputPut testDigest extracted patches newPatchId noteId channel payload expectedDigest tolerance)

private def outputRepatchStep (extracted : ExtractedOutput) (patches : List SlotPatch)
    (patchId newPatchId : String) :
    IO (Except OutputEditorError (List SlotPatch × OutputRepatchStatus)) :=
  step "NeumeCore.Output.outputRepatch" (extracted, patches, patchId, newPatchId)
    (fun (extracted, patches, patchId, newPatchId) =>
      outputRepatch testDigest extracted patches patchId newPatchId)

private def acceptsFramesStep (reference observed : OutputBase) (tolerance : Coord) : IO Bool :=
  step "NeumeCore.Output.acceptsFrames" (reference, observed, tolerance)
    (fun (reference, observed, tolerance) => acceptsFrames reference observed tolerance)

private def evaluateOutputAnchorStep (channel : OutputChannel) (pin : OutputPin)
    (proj : OutputProjection) :
    IO (Except Generic.Anchor.Error OutputAnchorEvidence) :=
  step "NeumeCore.Output.evaluateOutputAnchor" (channel, pin, proj)
    (fun (channel, pin, proj) => evaluateOutputAnchor testDigest channel pin proj)

private def checkPinOutputStep (channel : OutputChannel) (pin : OutputPin)
    (proj : OutputProjection) : IO (Except OutputConflictReason Unit) :=
  step "NeumeCore.Output.checkPinOutput" (channel, pin, proj)
    (fun (channel, pin, proj) => checkPinOutput testDigest channel pin proj)

private def pipelineStep (producer context : String)
    (durationPins pitchPins : List (ElemId × OutputPin)) :
    IO (Except String OutputPacket) :=
  step "NeumeCore.Output.runPipeline" (producer, context, durationPins, pitchPins)
    (fun (producer, context, durationPins, pitchPins) =>
      runPipeline testDigest (producerOf producer) durationPins pitchPins (contextOf context))

private def histRunStep (h : SvsHistory) (cmd : SvsCommand) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.run" (h, cmd) (fun (h, cmd) => History.run PinTransfer.replay h cmd)

private def histRestoreStep (snapshot : HistorySnapshot SvsWorkspace SvsCommand) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.restore" snapshot
    (fun snapshot => History.restore PinTransfer.replay snapshot)

private def histUndoStep (h : SvsHistory) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.undo" h (fun h => History.undo PinTransfer.replay h)

private def histRedoStep (h : SvsHistory) :
    IO (Except (HistoryError WorkspaceError) SvsHistory) :=
  step "NeumeCore.History.redo" h (fun h => History.redo PinTransfer.replay h)

private def fetchTrackStep (ws : SvsWorkspace) (tid : TrackId) :
    IO (Except WorkspaceError SvsTrack) :=
  step "NeumeCore.Workspace.fetchTrack" (ws, tid)
    (fun (ws, tid) => Workspace.fetchTrack ws tid)

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["testDigest"]

def run : IO Unit := do
  -- D05a: 缺失音符返回 outputRegionUnavailable
  let d05a ← projectStep durPacket "missing"
  check "D05a project missing note returns outputRegionUnavailable"
    d05a
    (.error (.outputRegionUnavailable "missing"))

  -- D05b: duration 投影提取准确段形状、帧界与帧长
  let d05b ← projectStep durPacket "n1"
  let durProjN1 ←
    match d05b with
    | .ok p => pure p
    | .error e => throw (IO.Error.userError s!"D05b unexpected error: {repr e}")
  check "D05b duration project extracts segments, indices, and frames"
    (durProjN1.startFrame, durProjN1.endFrame, durProjN1.indices, durProjN1.values)
    (0, 48, [0, 1], .duration [20, 28])

  -- D05c: pitch 投影按 [first, last) 切片并应用 frameOffset
  let d05c ← projectStep pitchPacket "n1"
  let pitchProjN1 ←
    match d05c with
    | .ok p => pure p
    | .error e => throw (IO.Error.userError s!"D05c unexpected error: {repr e}")
  check "D05c pitch project slices [first, last) and shifts base frameOffset"
    (pitchProjN1.base.startFrame, pitchProjN1.base.endFrame,
      pitchProjN1.startFrame, pitchProjN1.endFrame, pitchProjN1.values)
    (10, 22, 0, 12, .pitch (List.replicate 12 (60 : Coord)))

  -- D05d: 帧轴平移破坏 base，无关音符改动保持 base 不变
  let d05dShifted ← projectStep { pitchPacket with frameOffset := 22 } "n1"
  let shiftedBase :=
    match d05dShifted with
    | .ok p => some p.base
    | .error _ => none
  let neighborChangedPacket : OutputPacket :=
    { durPacket with
      values := .duration [20, 28, 12, 20]
      segments := [seg1a, seg1b,
        { seg2a with symbol := "b", endFrame := 60 },
        { seg2b with startFrame := 60, endFrame := 80 }] }
  let d05dNeighbor ← projectStep neighborChangedPacket "n1"
  let neighborBase :=
    match d05dNeighbor with
    | .ok p => some p.base
    | .error _ => none
  check "D05d frame shift invalidates base while unrelated neighbor change preserves it"
    (shiftedBase != some pitchProjN1.base, neighborBase == some durProjN1.base)
    (true, true)

  -- D05e: duration validate 门禁
  let ve1 ← validateStep .duration (.duration [18, 30]) durProjN1
  let ve2 ← validateStep .duration (.duration [-2, 50]) durProjN1
  let ve3 ← validateStep .duration (.duration [20, 29]) durProjN1
  let ve4 ← validateStep .duration (.duration [48]) durProjN1
  check "D05e duration validate checks length, non-negativity, positivity, and budget"
    (ve1, ve2, ve3, ve4)
    (.ok (), .error .invalidDurationBudget,
      .error .invalidDurationBudget, .error .invalidDurationBudget)

  -- D05f: pitch validate 门禁
  let vf1 ← validateStep .pitch (.pitch [(0, 65), (10, 66)]) pitchProjN1
  let vf2 ← validateStep .pitch (.pitch []) pitchProjN1
  let vf3 ← validateStep .pitch (.pitch [(5, 65), (5, 66)]) pitchProjN1
  let vf4 ← validateStep .pitch (.pitch [(12, 65)]) pitchProjN1
  let vf5 ← validateStep .pitch (.pitch [(0, 128)]) pitchProjN1
  check "D05f pitch validate checks length, bounds, MIDI range, and strict order"
    ([vf1, vf2, vf3, vf4, vf5])
    ([.ok (), .error .invalidOutputValues,
      .error .invalidOutputPitchPoints, .error .invalidOutputPitchPoints,
      .error .invalidOutputPitchPoints])

  -- D05g: 精确有理数线性插值（与 output_pin_test.exs 中 65.5 对应）
  let pts : List (Int × Coord) := [(0, 65), (10, 66)]
  let ig0 ← interpolateStep pts 0
  let ig5 ← interpolateStep pts 5
  let ig10 ← interpolateStep pts 10
  check "D05g exact rational interpolation hits endpoints and midpoint 131/2"
    (ig0, ig5, ig10)
    (65, q 131 2, 66)

  -- D05h: duration applyValues 更新帧长并连续重排 segments
  let appliedDur ← applyValuesStep durPacket durProjN1 (.duration [18, 30])
  check "D05h applyValues duration updates frames and rebuilds contiguous segments"
    (appliedDur.values,
      appliedDur.segments.map (fun s => (s.startFrame, s.endFrame)))
    (.duration [18, 30, 10, 22], [(0, 18), (18, 48), (48, 58), (58, 80)])

  -- D05i: pitch applyValues 按区间插值覆写帧且不改 segments
  let appliedPitch ← applyValuesStep pitchPacket pitchProjN1 (.pitch [(0, 65), (2, 67)])
  let pitchFrames :=
    match appliedPitch.values with
    | .pitch fs => fs.take 4
    | _ => []
  check "D05i applyValues pitch interpolates range and preserves segments"
    (pitchFrames, appliedPitch.segments == pitchPacket.segments)
    ([65, 66, 67, 60], true)

  -- D05j: merge 同阶段双音符快照隔离
  let d05j ← projectStep durPacket "n2"
  let durProjN2 ←
    match d05j with
    | .ok p => pure p
    | .error e => throw (IO.Error.userError s!"D05j unexpected error: {repr e}")
  let pinN1 : OutputPin :=
    { patchId := some "p1", channel := .duration, baseDigest := testDigest durProjN1.base,
      payload := .duration [18, 30] }
  let pinN2 : OutputPin :=
    { patchId := some "p2", channel := .duration, baseDigest := testDigest durProjN2.base,
      payload := .duration [12, 20] }
  let mergedBoth ← mergeStep "default" durPacket [("n1", pinN1), ("n2", pinN2)]
  check "D05j merge evaluates sibling pins against pre-merge snapshot"
    (mergedBoth.entries, mergedBoth.values)
    ([], .duration [18, 30, 12, 20])

  -- D05k: merge 摘要失配报 baseChanged；上游脏条目触发 upstreamOutputConflict 且不改值
  let stalePin : OutputPin := { pinN1 with baseDigest := "stale" }
  let staleMerged ← mergeStep "default" durPacket [("n1", stalePin)]
  let dirtyEntry : OutputEntry :=
    { kind := .conflict
      channel := .duration
      patchId := some "d1"
      noteId := some "n1"
      reason := .baseChanged }
  let dirtyPacket : OutputPacket :=
    { pitchPacket with entries := [dirtyEntry] }
  let pitchPinN1 : OutputPin :=
    { patchId := some "pp1"
      channel := .pitch
      baseDigest := testDigest pitchProjN1.base
      payload := .pitch [(0, 65)] }
  let dirtyMerged ← mergeStep "default" dirtyPacket [("n1", pitchPinN1)]
  check "D05k merge reports baseChanged and upstreamOutputConflict without mutating values"
    (staleMerged.entries.map (·.reason),
      dirtyMerged.entries.map (·.reason),
      dirtyMerged.values == dirtyPacket.values)
    ([.baseChanged], [.baseChanged, .upstreamOutputConflict], true)

  -- D05l: OutputPipeline 正常级联：duration 先合并，下游 pitch 消费其结果
  let pipeOkResult ←
    pipelineStep "good" "default" [("n1", pinN1)] []
  let pipeOk ←
    match pipeOkResult with
    | .ok pkt => pure pkt
    | .error e => throw (IO.Error.userError s!"D05l unexpected error: {e}")
  check "D05l pipeline merges duration before pitch and preserves both projections"
    (pipeOk.entries,
      pipeOk.segments.take 2 |>.map (fun s => (s.startFrame, s.endFrame)),
      (lookupAssoc pipeOk.projections .duration).isSome,
      (lookupAssoc pipeOk.projections .pitch).isSome)
    ([], [(0, 18), (18, 48)], true, true)

  -- D05m: OutputPipeline 下游 pitch 模型失败保留 duration 投影且不伪造 pitch 底料
  let pipeFailResult ← pipelineStep "failing" "default" [] []
  let pipeFail ←
    match pipeFailResult with
    | .ok pkt => pure pkt
    | .error e => throw (IO.Error.userError s!"D05m unexpected error: {e}")
  check "D05m failing pitch preserves duration projections and keeps pitch empty"
    (pipeFail.available,
      (lookupAssoc pipeFail.projections .pitch).map List.length,
      (lookupAssoc pipeFail.projections .duration).isSome,
      pipeFail.entries.map (fun e => (e.kind, e.reason)))
    (false, some 0, true, [(.model, .modelFailed "pitch_model_unavailable")])

  -- D05n: extractFromPackets 在存在 duration 条目时阻断 pitch 区域
  let extractedBlocked ← extractStep [dirtyMerged]
  let extractedBlockedWithPitch ←
    extractStep [{ dirtyPacket with projections := [(.pitch, [("n1", .ok pitchProjN1)])] }]
  let fetchedBlocked ← fetchRegionStep extractedBlockedWithPitch "n1" .pitch
  check "D05n duration entry marks pitch region blocked and fetchRegion vetoes it"
    (fetchedBlocked, extractedBlocked.entries.length)
    (.error .upstreamOutputConflict, 2)

  -- D05o: outputPut 正常写入并可覆盖已有 modelOutputV1
  let cleanMerged ← mergeStep "default" durPacket []
  let cleanExtracted ← extractStep [cleanMerged]
  let putRes1 ←
    outputPutStep cleanExtracted [] "out1" "n1" .duration
      (.duration [20, 28]) (testDigest durProjN1.base)
  let putRes2 ←
    match putRes1 with
    | .ok ps =>
        outputPutStep cleanExtracted ps "out2" "n1" .duration
          (.duration [19, 29]) (testDigest durProjN1.base)
    | .error e => pure (.error e)
  check "D05o outputPut writes modelOutputV1 and replaces same-slot modelOutputV1"
    (putRes2.map (fun ps => ps.map (fun p => (p.id, p.schema))))
    (.ok [("out2", .modelOutputV1)])

  -- D05p: outputPut 拒绝过期摘要
  let putStale ←
    outputPutStep cleanExtracted [] "out1" "n1" .duration
      (.duration [20, 28]) "stale-digest"
  check "D05p outputPut rejects stale digest with outputContextChanged"
    putStale
    (.error .outputContextChanged)

  -- D05q: outputPut 拒绝覆盖同槽 普通 pin
  let ordinarySlot : SlotPatch :=
    { id := "leg1", noteId := "n1", channel := .duration, schema := .phonemeDurationV2,
      baseDigest := "b", payload := none }
  let putOrdinary ←
    outputPutStep cleanExtracted [ordinarySlot] "out1" "n1" .duration
      (.duration [20, 28]) (testDigest durProjN1.base)
  check "D05q outputPut rejects non-output existing pin in same slot"
    putOrdinary
    (.error .ordinaryPinRequiresExplicitRemoval)

  -- D05r: outputRepatch 成功重挂返回 repatched 并刷新摘要
  let oldOutSlot : SlotPatch :=
    { id := "out1", noteId := "n1", channel := .duration, schema := .modelOutputV1,
      baseDigest := "old-digest", payload := some (.duration [18, 30]) }
  let repatchOk ← outputRepatchStep cleanExtracted [oldOutSlot] "out1" "out2"
  check "D05r outputRepatch resigns valid output pin and refreshes baseDigest"
    (repatchOk.map (fun (ps, st) => (ps.map (fun p => (p.id, p.baseDigest == testDigest durProjN1.base)), st)))
    (.ok ([("out2", true)], .repatched))

  -- D05s: outputRepatch 新预算不满足时降级并保留原 patch 列表
  let badBudgetSlot : SlotPatch :=
    { id := "out1", noteId := "n1", channel := .duration, schema := .modelOutputV1,
      baseDigest := "old-digest", payload := some (.duration [10, 10]) }
  let repatchBad ← outputRepatchStep cleanExtracted [badBudgetSlot] "out1" "out2"
  check "D05s outputRepatch degrades and preserves patches when budget mismatches"
    repatchBad
    (.ok ([badBudgetSlot], .degraded (.invalidPayload .invalidDurationBudget)))

  -- D05t: splitPins 与 hasOutputPins 严格分流 modelOutputV1
  let mixed : List ChannelPinRef :=
    [{ noteId := "n1", schema := .scorePitchV2 },
     { noteId := "n2", schema := .modelOutputV1 },
     { noteId := "n3", schema := .pitchOffsetV2 }]
  let splitMixed ← step "NeumeCore.Output.splitPins" mixed splitPins
  let outRefs := splitMixed.1
  let nonOutRefs := splitMixed.2
  let hasMixed ← step "NeumeCore.Output.hasOutputPins" mixed hasOutputPins
  let hasNonOut ← step "NeumeCore.Output.hasOutputPins" nonOutRefs hasOutputPins
  check "D05t splitPins and hasOutputPins isolate modelOutputV1"
    (hasMixed, hasNonOut,
      outRefs.map (·.noteId), nonOutRefs.map (·.noteId))
    (true, false, ["n2"], ["n1", "n3"])

  let anchored := { pitchPinN1 with feature := some (pitchProjN1.base, 1/2) }
  let incompatible := { anchored with payload := .duration [18, 30] }
  let ajMatched ← evaluateOutputAnchorStep .pitch anchored pitchProjN1
  let .ok matched := ajMatched
    | throw (IO.userError "anchor unavailable")
  let ajSame ← evaluateOutputAnchorStep .pitch incompatible pitchProjN1
  let .ok sameAnchor := ajSame
    | throw (IO.userError "payload affected anchor resolution")
  let ajCheck1 ← checkPinOutputStep .pitch incompatible pitchProjN1
  let ajCheck2 ← checkPinOutputStep .pitch { incompatible with baseDigest := "stale" } pitchProjN1
  let intentSeparated := match matched, sameAnchor, ajCheck1, ajCheck2 with
    | .matched .., .matched .., .error .baseChanged, _ => false
    | .matched .., .matched .., .error _, .error .baseChanged => true
    | _, _, _, _ => false
  check "D05aj payload rejection is separate from anchor identity and follows support checks" intentSeparated true
  let regenerated := regeneratedPacket
  let accepted ← mergeStep "default" regenerated [("n1", anchored)]
  let shifted := shiftedRegenerated
  let moved ← mergeStep "translated" shifted [("n1", anchored)]
  check "D05ac explicit translation preserves the original feature and user edit"
    (moved.entries.isEmpty && moved.values == accepted.values && moved.values != shifted.values) true
  let ad1 ← mergeStep "resample" shifted [("n1", anchored)]
  let ad2 ← mergeStep "gap" shifted [("n1", anchored)]
  let ad3 ← mergeStep "shrink" shifted [("n1", anchored)]
  check "D05ad equal endpoints cannot mask resampling or a gap"
    (!ad1.entries.isEmpty && !ad2.entries.isEmpty && !ad3.entries.isEmpty) true
  let ae1 ← mergeStep "translated" shifted [("n1", { anchored with baseDigest := "stale" })]
  let ae2 ← mergeStep "translated" shifted
    [("n1", { anchored with feature := some (pitchProjN1.base, 1/3) })]
  check "D05ae translation cannot bypass signature or tolerance"
    (!ae1.entries.isEmpty && !ae2.entries.isEmpty) true
  let d05u ← mergeStep "default" regenerated [("n1", anchored)]
  check "D05u inclusive tolerance accepts regenerated frames and applies user values"
    (d05u.entries.isEmpty && d05u.values != regenerated.values) true
  let d05v1 ← mergeStep "default" regenerated [("n1", pitchPinN1)]
  let d05v2 ← mergeStep "default" regenerated
    [("n1", { anchored with feature := some (pitchProjN1.base, 1/3) })]
  check "D05v strict default and narrower tolerance reject drift"
    (d05v1.entries.isEmpty, d05v2.entries.isEmpty)
    (false, false)
  let d05w1 ← mergeStep "default" { pitchPacket with frameOffset := 22 } [("n1", anchored)]
  let d05w2 ← mergeStep "default" regenerated [("n1", { anchored with baseDigest := "stale" })]
  check "D05w frame shift and unsigned reference cannot pass tolerance"
    (d05w1.entries.isEmpty, d05w2.entries.isEmpty) (false, false)
  let d05x1 ← acceptsFramesStep pitchProjN1.base pitchProjN1.base (-1)
  let d05x2 ← acceptsFramesStep pitchProjN1.base { pitchProjN1.base with frameRate := 200 } 100
  check "D05x invalid tolerance and changed frame rate fail closed"
    (d05x1, d05x2) (false, false)
  let mergedPitch ← mergeStep "default" pitchPacket []
  let extractedPitch ← extractStep [mergedPitch]
  let write (tolerance : Coord) : IO (Except OutputEditorError (List SlotPatch)) :=
    outputPutStep extractedPitch [] "anchored" "n1" .pitch
      pitchPinN1.payload (testDigest pitchProjN1.base) (some tolerance)
  let written0 ← write (1/2)
  let .ok [saved] := written0 | throw (IO.userError "feature write failed")
  let .ok replayed := saved.toOutputPin | throw (IO.userError "feature replay failed")
  let d05y ← mergeStep "default" regenerated [replayed]
  check "D05y replay uses original producer frames, not edited values"
    (saved.feature == some (pitchProjN1.base, 1/2) && d05y == accepted) true
  let farther := { pitchPacket with values := PacketValues.pitch (List.replicate 16 (61 : Coord)) }
  let d05z1 ← mergeStep "default" farther [replayed]
  let d05z2 ← write (-1)
  check "D05z replay cannot ratchet tolerance and negative tolerance fails"
    (!d05z1.entries.isEmpty &&
      (match d05z2 with | .error .invalidFeature => true | _ => false)) true
  let refreshedMerged ← mergeStep "default" regenerated []
  let refreshed ← extractStep [refreshedMerged]
  let repaired ← outputRepatchStep refreshed [saved] saved.id "fresh"
  let d05aa ← match repaired with
    | .ok ([fresh], .repatched) =>
        match fresh.toOutputPin with
        | .ok updated => do
            let mergedFarther ← mergeStep "default" farther [updated]
            pure (fresh.feature.map Prod.snd == some (1/2) && mergedFarther.entries.isEmpty)
        | _ => pure false
    | _ => pure false
  check "D05aa explicit repatch refreshes only the anchor and preserves tolerance" d05aa true
  let base : SvsWorkspace := Workspace.empty "project" () {}
  let .ok added := Workspace.addTrack base { id := "lead", kind := .vocal, metadata := (), extras := {} }
    | throw (IO.userError "track")
  let note : PinNote := ⟨"n1", 0, 480, .midi 60, none, none, false⟩
  let batch : TrackBatch PinNote PinLifecycle.PinPayload := ("lead", [.insert "n1" none],
    { elements := [("n1", .upsert (.content note))], spanSnapshot := [("n1", .upsert (0, 480))] })
  let .ok score := Workspace.applyBatches added added.editVersion [batch] | throw (IO.userError "score")
  let ftScore ← fetchTrackStep score "lead"
  let .ok track := ftScore | throw (IO.userError "track lookup")
  let .ok patch := PinLifecycle.outputPatch track saved | throw (IO.userError "mount")
  let rAB ← histRunStep (History.new score 10 4) (.attachPatches [patch])
  let .ok written := rAB | throw (IO.userError "attach")
  let rsAB ← histRestoreStep (History.toSnapshot written)
  let .ok restored := rsAB | throw (IO.userError "restore")
  let huAB ← histUndoStep restored
  let .ok undone := huAB | throw (IO.userError "undo")
  let hrAB ← histRedoStep undone
  let .ok redone := hrAB | throw (IO.userError "redo")
  let ftLive ← fetchTrackStep redone.present "lead"
  let .ok live := ftLive | throw (IO.userError "restored track")
  let .ok pins := PinLifecycle.resolvePins "lead" live.patches | throw (IO.userError "resolve")
  let .ok lowered := PinLifecycle.lower pins (SvsTrack.notes live) | throw (IO.userError "lower")
  let some (.modelOutput recovered) := lowered.pitch.lookup "n1" | throw (IO.userError "missing output")
  let abAccepted ← mergeStep "default" regenerated [("n1", recovered)]
  let abFarther ← mergeStep "default" farther [("n1", recovered)]
  check "D05ab history restore and redo preserve signed feature and replay behavior"
    (written.seq == 1 && undone.present == score && restored.present == written.present &&
      recovered == replayed.2 && abAccepted == accepted && !abFarther.entries.isEmpty) true
  let af1 ← pipelineStep "transported" "translated" [] [("n1", recovered)]
  let .ok transported := af1
    | throw (IO.userError "transport after restore")
  let af2 ← pipelineStep "transported" "default" [] [("n1", recovered)]
  let .ok unaligned := af2
    | throw (IO.userError "render without evidence")
  check "D05af restored pins accept per-render evidence without retaining it"
    (transported.entries.isEmpty && transported.values == moved.values &&
      !unaligned.entries.isEmpty && unaligned.values == shifted.values) true
  let .ok unknown := PinLifecycle.outputPatch track { saved with anchorVersion := 99 }
    | throw (IO.userError "mount unknown version")
  let rAG ← histRunStep (History.new score 10 4) (.attachPatches [unknown])
  let .ok edited := rAG | throw (IO.userError "attach unknown version")
  let rsAG ← histRestoreStep (History.toSnapshot edited)
  let .ok loaded := rsAG | throw (IO.userError "restore unknown version")
  let ftAG ← fetchTrackStep loaded.present "lead"
  let .ok lead := ftAG | throw (IO.userError "lead")
  let .ok resolved := PinLifecycle.resolvePins "lead" lead.patches | throw (IO.userError "resolve unknown")
  let .ok result := PinLifecycle.lower resolved (SvsTrack.notes lead) | throw (IO.userError "lower unknown")
  let some (.modelOutput old) := result.pitch.lookup "n1" | throw (IO.userError "unknown version lost")
  let agCheck ← checkPinOutputStep .pitch old pitchProjN1
  check "D05ag restore and lowering never silently upgrade an unknown version"
    (match agCheck with
     | .error (.anchorResolutionFailed (.unsupportedVersion key 99)) => key == outputAnchorKey
     | _ => false) true
  let invalid (feature : OutputBase × Coord) : IO Bool := do
    let res ← checkPinOutputStep .pitch { recovered with feature := some feature } pitchProjN1
    match res with
    | .error (.anchorResolutionFailed (.invalidCapture _ _ _)) => pure true
    | _ => pure false
  let ah ← invalid (pitchProjN1.base, -1)
  check "D05ah restored negative tolerance fails capture validation" ah true
  let ai ← invalid ({ pitchProjN1.base with endFrame := pitchProjN1.base.endFrame + 1 }, 0)
  check "D05ai malformed reference extent fails before digest comparison" ai true
  IO.println s!"All {← suiteCount} NeumeCore Output checks passed."

end NeumeCore.OutputChecks
