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

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  -- D05a: 缺失音符返回 outputRegionUnavailable
  check "D05a project missing note returns outputRegionUnavailable"
    (project durPacket "missing")
    (.error (.outputRegionUnavailable "missing"))

  -- D05b: duration 投影提取准确段形状、帧界与帧长
  let durProjN1 ←
    match project durPacket "n1" with
    | .ok p => pure p
    | .error e => throw (IO.Error.userError s!"D05b unexpected error: {repr e}")
  check "D05b duration project extracts segments, indices, and frames"
    (durProjN1.startFrame, durProjN1.endFrame, durProjN1.indices, durProjN1.values)
    (0, 48, [0, 1], .duration [20, 28])

  -- D05c: pitch 投影按 [first, last) 切片并应用 frameOffset
  let pitchProjN1 ←
    match project pitchPacket "n1" with
    | .ok p => pure p
    | .error e => throw (IO.Error.userError s!"D05c unexpected error: {repr e}")
  check "D05c pitch project slices [first, last) and shifts base frameOffset"
    (pitchProjN1.base.startFrame, pitchProjN1.base.endFrame,
      pitchProjN1.startFrame, pitchProjN1.endFrame, pitchProjN1.values)
    (10, 22, 0, 12, .pitch (List.replicate 12 (60 : Coord)))

  -- D05d: 帧轴平移破坏 base，无关音符改动保持 base 不变
  let shiftedBase :=
    match project { pitchPacket with frameOffset := 22 } "n1" with
    | .ok p => some p.base
    | .error _ => none
  let neighborChangedPacket : OutputPacket :=
    { durPacket with
      values := .duration [20, 28, 12, 20]
      segments := [seg1a, seg1b,
        { seg2a with symbol := "b", endFrame := 60 },
        { seg2b with startFrame := 60, endFrame := 80 }] }
  let neighborBase :=
    match project neighborChangedPacket "n1" with
    | .ok p => some p.base
    | .error _ => none
  check "D05d frame shift invalidates base while unrelated neighbor change preserves it"
    (shiftedBase != some pitchProjN1.base, neighborBase == some durProjN1.base)
    (true, true)

  -- D05e: duration validate 门禁
  check "D05e duration validate checks length, non-negativity, positivity, and budget"
    (validate .duration (.duration [18, 30]) durProjN1,
      validate .duration (.duration [-2, 50]) durProjN1,
      validate .duration (.duration [20, 29]) durProjN1,
      validate .duration (.duration [48]) durProjN1)
    (.ok (), .error .invalidDurationBudget,
      .error .invalidDurationBudget, .error .invalidDurationBudget)

  -- D05f: pitch validate 门禁
  check "D05f pitch validate checks length, bounds, MIDI range, and strict order"
    ([validate .pitch (.pitch [(0, 65), (10, 66)]) pitchProjN1,
      validate .pitch (.pitch []) pitchProjN1,
      validate .pitch (.pitch [(5, 65), (5, 66)]) pitchProjN1,
      validate .pitch (.pitch [(12, 65)]) pitchProjN1,
      validate .pitch (.pitch [(0, 128)]) pitchProjN1])
    ([.ok (), .error .invalidOutputValues,
      .error .invalidOutputPitchPoints, .error .invalidOutputPitchPoints,
      .error .invalidOutputPitchPoints])

  -- D05g: 精确有理数线性插值（与 output_pin_test.exs 中 65.5 对应）
  let pts : List (Int × Coord) := [(0, 65), (10, 66)]
  check "D05g exact rational interpolation hits endpoints and midpoint 131/2"
    (interpolate pts 0, interpolate pts 5, interpolate pts 10)
    (65, q 131 2, 66)

  -- D05h: duration applyValues 更新帧长并连续重排 segments
  let appliedDur := applyValues durPacket durProjN1 (.duration [18, 30])
  check "D05h applyValues duration updates frames and rebuilds contiguous segments"
    (appliedDur.values,
      appliedDur.segments.map (fun s => (s.startFrame, s.endFrame)))
    (.duration [18, 30, 10, 22], [(0, 18), (18, 48), (48, 58), (58, 80)])

  -- D05i: pitch applyValues 按区间插值覆写帧且不改 segments
  let appliedPitch := applyValues pitchPacket pitchProjN1 (.pitch [(0, 65), (2, 67)])
  let pitchFrames :=
    match appliedPitch.values with
    | .pitch fs => fs.take 4
    | _ => []
  check "D05i applyValues pitch interpolates range and preserves segments"
    (pitchFrames, appliedPitch.segments == pitchPacket.segments)
    ([65, 66, 67, 60], true)

  -- D05j: merge 同阶段双音符快照隔离
  let durProjN2 ←
    match project durPacket "n2" with
    | .ok p => pure p
    | .error e => throw (IO.Error.userError s!"D05j unexpected error: {repr e}")
  let pinN1 : OutputPin :=
    { patchId := some "p1", channel := .duration, baseDigest := testDigest durProjN1.base,
      payload := .duration [18, 30] }
  let pinN2 : OutputPin :=
    { patchId := some "p2", channel := .duration, baseDigest := testDigest durProjN2.base,
      payload := .duration [12, 20] }
  let mergedBoth := merge testDigest durPacket [("n1", pinN1), ("n2", pinN2)]
  check "D05j merge evaluates sibling pins against pre-merge snapshot"
    (mergedBoth.entries, mergedBoth.values)
    ([], .duration [18, 30, 12, 20])

  -- D05k: merge 摘要失配报 baseChanged；上游脏条目触发 upstreamOutputConflict 且不改值
  let stalePin : OutputPin := { pinN1 with baseDigest := "stale" }
  let staleMerged := merge testDigest durPacket [("n1", stalePin)]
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
  let dirtyMerged := merge testDigest dirtyPacket [("n1", pitchPinN1)]
  check "D05k merge reports baseChanged and upstreamOutputConflict without mutating values"
    (staleMerged.entries.map (·.reason),
      dirtyMerged.entries.map (·.reason),
      dirtyMerged.values == dirtyPacket.values)
    ([.baseChanged], [.baseChanged, .upstreamOutputConflict], true)

  -- D05l: OutputPipeline 正常级联：duration 先合并，下游 pitch 消费其结果
  let goodProducer : OutputProducer :=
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
  let pipeOk ←
    match runPipeline testDigest goodProducer [("n1", pinN1)] [] with
    | .ok pkt => pure pkt
    | .error e => throw (IO.Error.userError s!"D05l unexpected error: {e}")
  check "D05l pipeline merges duration before pitch and preserves both projections"
    (pipeOk.entries,
      pipeOk.segments.take 2 |>.map (fun s => (s.startFrame, s.endFrame)),
      (lookupAssoc pipeOk.projections .duration).isSome,
      (lookupAssoc pipeOk.projections .pitch).isSome)
    ([], [(0, 18), (18, 48)], true, true)

  -- D05m: OutputPipeline 下游 pitch 模型失败保留 duration 投影且不伪造 pitch 底料
  let failingPitchProducer : OutputProducer :=
    { runDuration := .ok durPacket
      runPitch := fun _ => .error "pitch_model_unavailable" }
  let pipeFail ←
    match runPipeline testDigest failingPitchProducer [] [] with
    | .ok pkt => pure pkt
    | .error e => throw (IO.Error.userError s!"D05m unexpected error: {e}")
  check "D05m failing pitch preserves duration projections and keeps pitch empty"
    (pipeFail.available,
      (lookupAssoc pipeFail.projections .pitch).map List.length,
      (lookupAssoc pipeFail.projections .duration).isSome,
      pipeFail.entries.map (fun e => (e.kind, e.reason)))
    (false, some 0, true, [(.model, .modelFailed "pitch_model_unavailable")])

  -- D05n: extractFromPackets 在存在 duration 条目时阻断 pitch 区域
  let extractedBlocked := extractFromPackets [dirtyMerged]
  let extractedBlockedWithPitch :=
    extractFromPackets [{ dirtyPacket with projections := [(.pitch, [("n1", .ok pitchProjN1)])] }]
  check "D05n duration entry marks pitch region blocked and fetchRegion vetoes it"
    (fetchRegion extractedBlockedWithPitch "n1" .pitch, extractedBlocked.entries.length)
    (.error .upstreamOutputConflict, 2)

  -- D05o: outputPut 正常写入并可覆盖已有 modelOutputV1
  let cleanExtracted := extractFromPackets [merge testDigest durPacket []]
  let putRes1 :=
    outputPut testDigest cleanExtracted [] "out1" "n1" .duration
      (.duration [20, 28]) (testDigest durProjN1.base)
  let putRes2 :=
    match putRes1 with
    | .ok ps =>
        outputPut testDigest cleanExtracted ps "out2" "n1" .duration
          (.duration [19, 29]) (testDigest durProjN1.base)
    | .error e => .error e
  check "D05o outputPut writes modelOutputV1 and replaces same-slot modelOutputV1"
    (putRes2.map (fun ps => ps.map (fun p => (p.id, p.schema))))
    (.ok [("out2", .modelOutputV1)])

  -- D05p: outputPut 拒绝过期摘要
  check "D05p outputPut rejects stale digest with outputContextChanged"
    (outputPut testDigest cleanExtracted [] "out1" "n1" .duration
      (.duration [20, 28]) "stale-digest")
    (.error .outputContextChanged)

  -- D05q: outputPut 拒绝覆盖同槽 普通 pin
  let ordinarySlot : SlotPatch :=
    { id := "leg1", noteId := "n1", channel := .duration, schema := .phonemeDurationV2,
      baseDigest := "b", payload := none }
  check "D05q outputPut rejects non-output existing pin in same slot"
    (outputPut testDigest cleanExtracted [ordinarySlot] "out1" "n1" .duration
      (.duration [20, 28]) (testDigest durProjN1.base))
    (.error .ordinaryPinRequiresExplicitRemoval)

  -- D05r: outputRepatch 成功重挂返回 repatched 并刷新摘要
  let oldOutSlot : SlotPatch :=
    { id := "out1", noteId := "n1", channel := .duration, schema := .modelOutputV1,
      baseDigest := "old-digest", payload := some (.duration [18, 30]) }
  let repatchOk := outputRepatch testDigest cleanExtracted [oldOutSlot] "out1" "out2"
  check "D05r outputRepatch resigns valid output pin and refreshes baseDigest"
    (repatchOk.map (fun (ps, st) => (ps.map (fun p => (p.id, p.baseDigest == testDigest durProjN1.base)), st)))
    (.ok ([("out2", true)], .repatched))

  -- D05s: outputRepatch 新预算不满足时降级并保留原 patch 列表
  let badBudgetSlot : SlotPatch :=
    { id := "out1", noteId := "n1", channel := .duration, schema := .modelOutputV1,
      baseDigest := "old-digest", payload := some (.duration [10, 10]) }
  check "D05s outputRepatch degrades and preserves patches when budget mismatches"
    (outputRepatch testDigest cleanExtracted [badBudgetSlot] "out1" "out2")
    (.ok ([badBudgetSlot], .degraded (.invalidPayload .invalidDurationBudget)))

  -- D05t: splitPins 与 hasOutputPins 严格分流 modelOutputV1
  let mixed : List ChannelPinRef :=
    [{ noteId := "n1", schema := .scorePitchV2 },
     { noteId := "n2", schema := .modelOutputV1 },
     { noteId := "n3", schema := .pitchOffsetV2 }]
  let (outRefs, nonOutRefs) := splitPins mixed
  check "D05t splitPins and hasOutputPins isolate modelOutputV1"
    (hasOutputPins mixed, hasOutputPins nonOutRefs,
      outRefs.map (·.noteId), nonOutRefs.map (·.noteId))
    (true, false, ["n2"], ["n1", "n3"])

  let anchored := { pitchPinN1 with feature := some (pitchProjN1.base, 1/2) }
  let incompatible := { anchored with payload := .duration [18, 30] }
  let .ok matched := evaluateOutputAnchor testDigest .pitch anchored pitchProjN1
    | throw (IO.userError "anchor unavailable")
  let .ok sameAnchor := evaluateOutputAnchor testDigest .pitch incompatible pitchProjN1
    | throw (IO.userError "payload affected anchor resolution")
  let intentSeparated := match matched, sameAnchor,
      checkPinOutput testDigest .pitch incompatible pitchProjN1,
      checkPinOutput testDigest .pitch { incompatible with baseDigest := "stale" } pitchProjN1 with
    | .matched .., .matched .., .error .baseChanged, _ => false
    | .matched .., .matched .., .error _, .error .baseChanged => true
    | _, _, _, _ => false
  check "D05aj payload rejection is separate from anchor identity and follows support checks" intentSeparated true
  let regenerated := { pitchPacket with values := PacketValues.pitch (List.replicate 16 (121/2 : Coord)) }
  let render := fun packet pin => merge testDigest packet [("n1", pin)]
  let accepted := render regenerated anchored
  let shifted := { regenerated with frameOffset := 22 }
  let translated : RenderContext := { frameWarp := fun _ _ => .pieces [⟨10, 14, 22, 26⟩, ⟨14, 22, 26, 34⟩] }
  let moved := merge testDigest shifted [("n1", anchored)] translated
  check "D05ac explicit translation preserves the original feature and user edit"
    (moved.entries.isEmpty && moved.values == accepted.values && moved.values != shifted.values) true
  check "D05ad equal endpoints cannot mask resampling or a gap"
    ([Warp.pieces [⟨10, 14, 22, 27⟩, ⟨14, 22, 27, 34⟩], .pieces [⟨10, 14, 22, 26⟩, ⟨15, 22, 27, 34⟩],
      .pieces [⟨10, 15, 22, 27⟩, ⟨14, 22, 26, 34⟩]].all fun warp =>
        !(merge testDigest shifted [("n1", anchored)] { frameWarp := fun _ _ => warp }).entries.isEmpty) true
  check "D05ae translation cannot bypass signature or tolerance"
    (!(merge testDigest shifted [("n1", { anchored with baseDigest := "stale" })] translated).entries.isEmpty &&
      !(merge testDigest shifted [("n1", { anchored with feature := some (pitchProjN1.base, 1/3) })] translated).entries.isEmpty) true
  check "D05u inclusive tolerance accepts regenerated frames and applies user values"
    (accepted.entries.isEmpty && accepted.values != regenerated.values) true
  check "D05v strict default and narrower tolerance reject drift"
    ((render regenerated pitchPinN1).entries.isEmpty,
      (render regenerated { anchored with feature := some (pitchProjN1.base, 1/3) }).entries.isEmpty)
    (false, false)
  check "D05w frame shift and unsigned reference cannot pass tolerance"
    ((render { pitchPacket with frameOffset := 22 } anchored).entries.isEmpty,
      (render regenerated { anchored with baseDigest := "stale" }).entries.isEmpty) (false, false)
  check "D05x invalid tolerance and changed frame rate fail closed"
    (acceptsFrames pitchProjN1.base pitchProjN1.base (-1),
      acceptsFrames pitchProjN1.base { pitchProjN1.base with frameRate := 200 } 100) (false, false)
  let extractedPitch := extractFromPackets [merge testDigest pitchPacket []]
  let write := fun tolerance => outputPut testDigest extractedPitch [] "anchored" "n1" .pitch
    pitchPinN1.payload (testDigest pitchProjN1.base) (some tolerance)
  let .ok [saved] := write (1/2) | throw (IO.userError "feature write failed")
  let .ok replayed := saved.toOutputPin | throw (IO.userError "feature replay failed")
  check "D05y replay uses original producer frames, not edited values"
    (saved.feature == some (pitchProjN1.base, 1/2) && merge testDigest regenerated [replayed] == accepted) true
  let farther := { pitchPacket with values := PacketValues.pitch (List.replicate 16 (61 : Coord)) }
  check "D05z replay cannot ratchet tolerance and negative tolerance fails"
    (!(merge testDigest farther [replayed]).entries.isEmpty &&
      (match write (-1) with | .error .invalidFeature => true | _ => false)) true
  let refreshed := extractFromPackets [merge testDigest regenerated []]
  check "D05aa explicit repatch refreshes only the anchor and preserves tolerance"
    (match outputRepatch testDigest refreshed [saved] saved.id "fresh" with
     | .ok ([fresh], .repatched) =>
       match fresh.toOutputPin with
       | .ok updated => fresh.feature.map Prod.snd == some (1/2) && (merge testDigest farther [updated]).entries.isEmpty
       | _ => false
     | _ => false) true
  let base : SvsWorkspace := Workspace.empty "project" () {}
  let .ok added := Workspace.addTrack base { id := "lead", kind := .vocal, metadata := (), extras := {} }
    | throw (IO.userError "track")
  let note : PinNote := ⟨"n1", 0, 480, 60, none, none, false⟩
  let batch : TrackBatch PinNote PinLifecycle.PinPayload := ("lead", [.insert "n1" none],
    { elements := [("n1", .upsert (.content note))], spanSnapshot := [("n1", .upsert (0, 480))] })
  let .ok score := Workspace.applyBatches added added.editVersion [batch] | throw (IO.userError "score")
  let .ok track := Workspace.fetchTrack score "lead" | throw (IO.userError "track lookup")
  let .ok patch := PinLifecycle.outputPatch track saved | throw (IO.userError "mount")
  let .ok written := History.run PinTransfer.replay (History.new score 10 4) (.attachPatches [patch])
    | throw (IO.userError "attach")
  let .ok restored := History.restore PinTransfer.replay (History.toSnapshot written) | throw (IO.userError "restore")
  let .ok undone := History.undo PinTransfer.replay restored | throw (IO.userError "undo")
  let .ok redone := History.redo PinTransfer.replay undone | throw (IO.userError "redo")
  let .ok live := Workspace.fetchTrack redone.present "lead" | throw (IO.userError "restored track")
  let .ok pins := PinLifecycle.resolvePins "lead" live.patches | throw (IO.userError "resolve")
  let .ok lowered := PinLifecycle.lower pins (SvsTrack.notes live) | throw (IO.userError "lower")
  let some (.modelOutput recovered) := lowered.pitch.lookup "n1" | throw (IO.userError "missing output")
  check "D05ab history restore and redo preserve signed feature and replay behavior"
    (written.seq == 1 && undone.present == score && restored.present == written.present &&
      recovered == replayed.2 && render regenerated recovered == accepted && !(render farther recovered).entries.isEmpty) true
  let producer : OutputProducer := { runDuration := .ok durPacket, runPitch := fun _ => .ok shifted }
  let .ok transported := runPipeline testDigest producer [] [("n1", recovered)] translated
    | throw (IO.userError "transport after restore")
  let .ok unaligned := runPipeline testDigest producer [] [("n1", recovered)]
    | throw (IO.userError "render without evidence")
  check "D05af restored pins accept per-render evidence without retaining it"
    (transported.entries.isEmpty && transported.values == moved.values &&
      !unaligned.entries.isEmpty && unaligned.values == shifted.values) true
  let .ok unknown := PinLifecycle.outputPatch track { saved with anchorVersion := 99 }
    | throw (IO.userError "mount unknown version")
  let .ok edited := History.run PinTransfer.replay (History.new score 10 4) (.attachPatches [unknown])
    | throw (IO.userError "attach unknown version")
  let .ok loaded := History.restore PinTransfer.replay (History.toSnapshot edited)
    | throw (IO.userError "restore unknown version")
  let .ok lead := Workspace.fetchTrack loaded.present "lead" | throw (IO.userError "lead")
  let .ok resolved := PinLifecycle.resolvePins "lead" lead.patches | throw (IO.userError "resolve unknown")
  let .ok result := PinLifecycle.lower resolved (SvsTrack.notes lead) | throw (IO.userError "lower unknown")
  let some (.modelOutput old) := result.pitch.lookup "n1" | throw (IO.userError "unknown version lost")
  check "D05ag restore and lowering never silently upgrade an unknown version"
    (match checkPinOutput testDigest .pitch old pitchProjN1 with
     | .error (.anchorResolutionFailed (.unsupportedVersion key 99)) => key == outputAnchorKey
     | _ => false) true
  let invalid := fun feature =>
    match checkPinOutput testDigest .pitch { recovered with feature := some feature } pitchProjN1 with
    | .error (.anchorResolutionFailed (.invalidCapture _ _ _)) => true
    | _ => false
  check "D05ah restored negative tolerance fails capture validation" (invalid (pitchProjN1.base, -1)) true
  check "D05ai malformed reference extent fails before digest comparison"
    (invalid ({ pitchProjN1.base with endFrame := pitchProjN1.base.endFrame + 1 }, 0)) true
  IO.println s!"All {← suiteCount} NeumeCore Output checks passed."

end NeumeCore.OutputChecks
