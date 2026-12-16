import NeumeCore.Checks.Support
import NeumeCore.Editing.WorkspaceLaws

/-!
# NeumeCore.WorkspaceChecks

C2 端到端可执行测试矩阵（覆盖 `Track` / `Workspace` / `Command` 及接入 C1 `History`）：
- W01：双命名空间守卫（保留 `"global:"` 前缀、重复 ID、普通轨禁放 tempo、全局轨不可删除）；
- W02：`editVersion` 演进律（全部 11 种写操作）；
- W03：多轨 `applyBatches` 原子回滚、乐观锁冲突、纯内容编辑不覆写 `versionClock`；
- W04：写时 Transport + Patch 守恒 + `patchesAdd` 不经本轮 transport；
- W05：跨坐标系锚点挂载守卫（缺 `frameRate` 拦截、`:tick` 锚禁止挂 `.audio` 轨）；
- W06：Tempo Echo 端到端（120→60 BPM 使未触及人声轨 `:frame` 锚翻倍；同批触及轨不双移；音频轨与非 `:frame` 锚原样不动）；
- W07：`Track.truncate` 稀疏基线保持；
- W08：完整 C1 `History (Workspace) (Command)` 闭环（ID 铸造 undo/redo、`repatchPatches` 单边撤销、
  `consumeDead` 排空与空排空不落边、分支 + `squash` + `restore` 逐位往返）；
- W09–W11：Patch 单调铸造、Track 内作用域、永久身份墓碑、全部写入口与删轨重建守卫；
- W12：tempo 内容修改/删除的编辑版本快照、frame echo 与 History 逐位重放。
-/

set_option autoImplicit false

namespace NeumeCore.WorkspaceChecks

open NeumeCore.CheckSupport

open NeumeCore

private abbrev WVal := String
private abbrev WMeta := String
private abbrev WExtras := String
private abbrev WPayload := String
private abbrev TestTrack := Track WVal WMeta WExtras WPayload
private abbrev TestWS := Workspace WVal WMeta WExtras WPayload
private abbrev TestCmd := Command WVal WMeta WExtras WPayload
private abbrev TestHist := History TestWS TestCmd

private def mkTrack (id : TrackId) (kind : TrackKind) : TestTrack :=
  { id := id, kind := kind, metadata := "", extras := "" }

private def mkNoteInsertBatch (tid : TrackId) (id : ElemId) (afterId : Option ElemId)
    (start stop : Coord) (lyric : String) : TrackBatch WVal WPayload :=
  (tid, [.insert id afterId],
    { elements := [(id, .upsert (.content lyric))]
      spanSnapshot := [(id, .upsert (start, stop))] })

private def mkTempoInsertBatch (id : ElemId) (afterId : Option ElemId)
    (start stop : Coord) (milliBpm : Nat) : TrackBatch WVal WPayload :=
  (Workspace.tempoGlobalId, [.insert id afterId],
    { elements := [(id, .upsert (.tempo milliBpm))]
      spanSnapshot := [(id, .upsert (start, stop))] })

private def execR := Command.executeReplay (V := WVal) (Meta := WMeta) (Extras := WExtras)
  (Payload := WPayload) defaultPatchIdMinter

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["defaultPatchIdMinter", "execR"]

private def attachPatchesFn (t : TestWS × List (EditPatch WPayload)) :
    Except WorkspaceError (TestWS × List (EditPatch WPayload)) :=
  Workspace.attachPatches defaultPatchIdMinter t.1 t.2

private def addTrackFn (t : TestWS × TestTrack) : Except WorkspaceError TestWS :=
  Workspace.addTrack t.1 t.2

private def attachPatchesStep (ws : TestWS) (patches : List (EditPatch WPayload)) :
    IO (Except WorkspaceError (TestWS × List (EditPatch WPayload))) :=
  step "NeumeCore.Workspace.attachPatches" (ws, patches) attachPatchesFn

private def applyBatchesStep (ws : TestWS) (expectedVersion : Version)
    (batches : List (TrackBatch WVal WPayload)) : IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.applyBatches" (ws, expectedVersion, batches)
    (fun (ws, expectedVersion, batches) => Workspace.applyBatches ws expectedVersion batches)

private def applyBatchStep (ws : TestWS) (trackId : TrackId) (expectedVersion : Version)
    (ops : List (Op ElemId)) (changes : SideChanges WVal WPayload) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.applyBatch" (ws, trackId, expectedVersion, ops, changes)
    (fun (ws, trackId, expectedVersion, ops, changes) =>
      Workspace.applyBatch ws trackId expectedVersion ops changes)

private def fetchTrackStep (ws : TestWS) (tid : TrackId) :
    IO (Except WorkspaceError TestTrack) :=
  step "NeumeCore.Workspace.fetchTrack" (ws, tid)
    (fun (ws, tid) => Workspace.fetchTrack ws tid)

private def addTrackStep (ws : TestWS) (track : TestTrack) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.addTrack" (ws, track) addTrackFn

private def removeTrackStep (ws : TestWS) (tid : TrackId) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.removeTrack" (ws, tid)
    (fun (ws, tid) => Workspace.removeTrack ws tid)

private def renameTrackStep (ws : TestWS) (tid : TrackId) (name : Option String) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.renameTrack" (ws, tid, name)
    (fun (ws, tid, name) => Workspace.renameTrack ws tid name)

private def putTrackMetadataStep (ws : TestWS) (tid : TrackId) (metadata : WMeta) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.putTrackMetadata" (ws, tid, metadata)
    (fun (ws, tid, metadata) => Workspace.putTrackMetadata ws tid metadata)

private def putTrackExtrasStep (ws : TestWS) (tid : TrackId) (extras : WExtras) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.putTrackExtras" (ws, tid, extras)
    (fun (ws, tid, extras) => Workspace.putTrackExtras ws tid extras)

private def setTimeSigsStep (ws : TestWS) (events : List TimeSigEvent) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.setTimeSigs" (ws, events)
    (fun (ws, events) => Workspace.setTimeSigs ws events)

private def discardPatchesStep (ws : TestWS) (entries : List (TrackId × PatchId × String)) :
    IO (Except WorkspaceError TestWS) :=
  step "NeumeCore.Workspace.discardPatches" (ws, entries)
    (fun (ws, entries) => Workspace.discardPatches ws entries)

private def historyRunStep (h : TestHist) (cmd : TestCmd) :
    IO (Except (HistoryError WorkspaceError) TestHist) :=
  step "NeumeCore.History.run" (h, cmd) (fun (h, cmd) => History.run execR h cmd)

private def historyUndoStep (h : TestHist) :
    IO (Except (HistoryError WorkspaceError) TestHist) :=
  step "NeumeCore.History.undo" h (fun h => History.undo execR h)

private def historyRedoStep (h : TestHist) :
    IO (Except (HistoryError WorkspaceError) TestHist) :=
  step "NeumeCore.History.redo" h (fun h => History.redo execR h)

def run : IO Unit := do
  let ws0 : TestWS := Workspace.empty "WSpc_1" "" "" 480 (some (100 : Coord))
  let vocal := mkTrack "vocal" .vocal
  let audio := mkTrack "audio" .audio

  -- W01: 双命名空间守卫
  vec "W01a addTrack rejects global: prefix" "NeumeCore.Workspace.addTrack"
    (ws0, mkTrack "global:other" .vocal) addTrackFn
    (.error (.globalIdReserved "global:other"))
  vec "W01b addTrack rejects tempo kind in tracks" "NeumeCore.Workspace.addTrack"
    (ws0, mkTrack "t2" .tempo) addTrackFn
    (.error (.tempoTrackInTracks "t2"))
  let ws1 ← unwrapOk "add vocal" (← addTrackStep ws0 vocal)
  vec "W01c addTrack rejects duplicate track id" "NeumeCore.Workspace.addTrack"
    (ws1, vocal) addTrackFn
    (.error (.trackIdTaken "vocal"))
  vec "W01d removeTrack rejects global:tempo" "NeumeCore.Workspace.removeTrack"
    (ws1, Workspace.tempoGlobalId)
    (fun (ws, tid) => Workspace.removeTrack ws tid)
    (.error (.globalTrackImmutable Workspace.tempoGlobalId))
  vec "W01e removeTrack rejects unknown track" "NeumeCore.Workspace.removeTrack"
    (ws1, "nope") (fun (ws, tid) => Workspace.removeTrack ws tid)
    (.error (.unknownTrack "nope"))

  -- W02: editVersion 演进律
  let ws2 ← unwrapOk "add audio" (← addTrackStep ws1 audio)
  check "W02a addTrack bumps editVersion" ws2.editVersion 2
  let ws2r ← unwrapOk "rename" (← renameTrackStep ws2 "vocal" (some "主唱"))
  check "W02b renameTrack preserves editVersion" ws2r.editVersion 2
  let ws2m ← unwrapOk "putMeta" (← putTrackMetadataStep ws2r "vocal" "color=blue")
  check "W02c putTrackMetadata preserves editVersion" ws2m.editVersion 2
  let ws2ts ← unwrapOk "setTimeSigs"
    (← setTimeSigsStep ws2m [(1, (4, 4)), (3, (3, 4))])
  check "W02d setTimeSigs preserves editVersion" ws2ts.editVersion 2
  vec "W02e setTimeSigs rejects malformed" "NeumeCore.Workspace.setTimeSigs"
    (ws2ts, ([] : List TimeSigEvent))
    (fun (ws, events) => Workspace.setTimeSigs ws events) (.error .invalidTimeSigs)
  let ws3 ← unwrapOk "putExtras" (← putTrackExtrasStep ws2ts "vocal" "vb=asaritsu")
  check "W02f putTrackExtras bumps editVersion" ws3.editVersion 3

  -- W03: 原子多轨批次、乐观锁与纯内容编辑不覆写 clock
  vec "W03a applyBatches rejects empty" "NeumeCore.Workspace.applyBatches"
    (ws3, (3 : Version), ([] : List (TrackBatch WVal WPayload)))
    (fun (ws, version, batches) => Workspace.applyBatches ws version batches)
    (.error .emptyBatches)
  vec "W03b applyBatches rejects stale expectedVersion" "NeumeCore.Workspace.applyBatches"
    (ws3, (2 : Version), [mkNoteInsertBatch "vocal" "n1" none 0 480 "la"])
    (fun (ws, version, batches) => Workspace.applyBatches ws version batches)
    (.error (.versionConflict 2 3))
  vec "W03c atomic rollback when second track fails" "NeumeCore.Workspace.applyBatches"
    (ws3, (3 : Version),
      [ mkNoteInsertBatch "vocal" "n1" none 0 480 "la",
        ("missing_track", [.insert "x" none],
          ({} : SideChanges WVal WPayload)) ])
    (fun (ws, version, batches) => Workspace.applyBatches ws version batches)
    (.error (.unknownTrack "missing_track"))
  let ws4 ← unwrapOk "insert n1 + tempo 120"
    (← applyBatchesStep ws3 3
      [ mkNoteInsertBatch "vocal" "n1" none 0 480 "la",
        mkTempoInsertBatch "t0" none 0 480 120000 ])
  check "W03d multi-track batch bumps editVersion once" ws4.editVersion 4
  -- 纯内容编辑（空 ops）不 bump Space version，也不覆写 clock
  let ws5 ← unwrapOk "pure content edit"
    (← applyBatchStep ws4 "vocal" 4 []
      { elements := [("n1", .upsert (.content "ra"))] })
  let vocal5 ← unwrapOk "fetch vocal5" (← fetchTrackStep ws5 "vocal")
  check "W03e pure content edit keeps space.version and clock intact"
    (vocal5.space.version, vocal5.editVersionAt 1) (1, some 4)

  -- W04: 写时 Transport + Patch 守恒 + patchesAdd 不经本轮 transport
  let ordPatch : EditPatch WPayload :=
    { id := none, trackId := "vocal",
      anchor := .ordinal { refs := ["n1"], atVersion := 1 },
      channel := "lyric", payload := "p_ord" }
  let tickPatch : EditPatch WPayload :=
    { id := none, trackId := "vocal",
      anchor := .metric { coord := .tick, start := 0, stop := 480, atVersion := 1 },
      channel := "pitch", payload := "p_tick" }
  let (ws5p, minted5) ← unwrapOk "attach 2 patches"
    (← attachPatchesStep ws5 [ordPatch, tickPatch])
  check "W04a attachPatches preserves editVersion and mints 2 ids"
    (ws5p.editVersion, minted5.length) (5, 2)
  -- Retime n1 (0..480 -> 0..240) 同时通过 patchesAdd 挂载一条新 patch（不应被本轮 retime 缩半）
  let freshPatch : EditPatch WPayload :=
    { id := some "fresh_1", trackId := "vocal",
      anchor := .metric { coord := .tick, start := 0, stop := 240, atVersion := 2 },
      channel := "pitch", payload := "p_fresh" }
  let ws6 ← unwrapOk "retime n1 + patchesAdd"
    (← applyBatchStep ws5p "vocal" 5 [.retime "n1" (0, 480) (0, 240)]
      { spanSnapshot := [("n1", .upsert (0, 240))], patchesAdd := [freshPatch] })
  let vocal6 ← unwrapOk "fetch vocal6" (← fetchTrackStep ws6 "vocal")
  let tickMovedOk :=
    match vocal6.patches with
    | [_, pTick, pFresh] =>
        pTick.anchor == .metric { coord := .tick, start := 0, stop := 240, atVersion := 2 } &&
        pFresh.anchor == .metric { coord := .tick, start := 0, stop := 240, atVersion := 2 }
    | _ => false
  check "W04b retime transports tick anchor and appends patchesAdd untransported" tickMovedOk true
  -- 删除 n1：Ordinal patch 判死进入 deadPatches，总 patch 守恒
  let ws7 ← unwrapOk "delete n1"
    (← applyBatchStep ws6 "vocal" 6 [.delete "n1"]
      { elements := [("n1", .delete)], spanSnapshot := [("n1", .delete)] })
  let vocal7 ← unwrapOk "fetch vocal7" (← fetchTrackStep ws7 "vocal")
  check "W04c delete moves dead patches to graveyard with conservation"
    (vocal7.patches.length + vocal7.deadPatches.length, vocal7.deadPatches.length) (3, 3)

  -- W05: 跨坐标系挂载守卫
  let wsNoFps : TestWS := Workspace.empty "WSpc_noFps" "" "" 480 none
  let wsNoFps1 ← unwrapOk "add vocal noFps" (Workspace.addTrack wsNoFps vocal)
  let framePatch : EditPatch WPayload :=
    { id := none, trackId := "vocal",
      anchor := .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 },
      channel := "pitch", payload := "p_frame" }
  vec "W05a frame anchor on tick track rejected without frameRate"
    "NeumeCore.Workspace.attachPatches" (wsNoFps1, [framePatch]) attachPatchesFn
    (.error .missingFrameRate)
  let tickOnAudio : EditPatch WPayload :=
    { id := none, trackId := "audio",
      anchor := .metric { coord := .tick, start := 0, stop := 100, atVersion := 0 },
      channel := "gain", payload := "p_bad" }
  vec "W05b tick anchor on audio frame-domain track rejected"
    "NeumeCore.Workspace.attachPatches" (ws5, [tickOnAudio]) attachPatchesFn
    (.error (.anchorCoordMismatch .tick .frame))

  -- W06: Tempo Echo 端到端验证（插入第 240 tick 处 60 BPM 事件，100 fps，480 tpqn）
  --   stepsOld = [(0, 120000)]         : tick 0→0, 240→25, 480→50
  --   stepsNew = [(0, 120000),(240,60000)] : tick 0→0, 240→25, 480→75
  let wsE0 : TestWS := Workspace.empty "WSpc_echo" "" "" 480 (some (100 : Coord))
  let wsE1 ← unwrapOk "echo add vocalA" (← addTrackStep wsE0 (mkTrack "vocalA" .vocal))
  let wsE2 ← unwrapOk "echo add vocalB" (← addTrackStep wsE1 (mkTrack "vocalB" .vocal))
  let wsE3 ← unwrapOk "echo add audio" (← addTrackStep wsE2 (mkTrack "audio" .audio))
  let wsE4 ← unwrapOk "echo seed tracks + tempo 120"
    (← applyBatchesStep wsE3 3
      [ mkTempoInsertBatch "t0" none 0 240 120000,
        mkNoteInsertBatch "vocalA" "a1" none 0 480 "ah",
        mkNoteInsertBatch "vocalB" "b1" none 0 480 "oh",
        mkNoteInsertBatch "audio" "c1" none 0 50 "wav" ])
  let pAFrame : EditPatch WPayload :=
    { id := some "pa_f", trackId := "vocalA",
      anchor := .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 },
      payload := "af" }
  let pATick : EditPatch WPayload :=
    { id := some "pa_t", trackId := "vocalA",
      anchor := .metric { coord := .tick, start := 0, stop := 480, atVersion := 1 },
      payload := "at" }
  let pAOrd : EditPatch WPayload :=
    { id := some "pa_o", trackId := "vocalA",
      anchor := .ordinal { refs := ["a1"], atVersion := 1 },
      payload := "ao" }
  let pBFrame : EditPatch WPayload :=
    { id := some "pb_f", trackId := "vocalB",
      anchor := .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 },
      payload := "bf" }
  let pAudioFrame : EditPatch WPayload :=
    { id := some "pc_f", trackId := "audio",
      anchor := .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 },
      payload := "cf" }
  let (wsE5, _) ← unwrapOk "echo attach patches"
    (← attachPatchesStep wsE4 [pAFrame, pATick, pAOrd, pBFrame, pAudioFrame])
  -- 同批操作：在 tick 240 插入 60 BPM 事件 + vocalB 音符改时 (0..480 -> 240..480)；vocalA、audio 未触及
  -- 期望：
  --   vocalA (未触及): pa_f 经 tempoShift (T_new ∘ T_old⁻¹) 映射到 (0, 75)；pa_t 和 pa_o 原样不动！
  --   vocalB (同批触及): pb_f 经 frameOverTick 映射到 T_new([240, 480]) = (25, 75)，绝不二次 echo 到 (25, 125)！
  --   audio  (帧域轨): pc_f 原样停留在 (0, 50)！
  let wsE6 ← unwrapOk "tempo insert 60bpm@240 + vocalB retime"
    (← applyBatchesStep wsE5 4
      [ mkTempoInsertBatch "t1" (some "t0") 240 480 60000,
        ("vocalB", [.retime "b1" (0, 480) (240, 480)],
          { spanSnapshot := [("b1", .upsert (240, 480))] }) ])
  let trA ← unwrapOk "fetch vocalA" (← fetchTrackStep wsE6 "vocalA")
  let echoAOk :=
    match trA.patches with
    | [pf, pt, po] =>
        pf.anchor == .metric { coord := .frame, start := 0, stop := 75, atVersion := 1 } &&
        pt.anchor == .metric { coord := .tick, start := 0, stop := 480, atVersion := 1 } &&
        po.anchor == .ordinal { refs := ["a1"], atVersion := 1 }
    | _ => false
  check "W06a untouched vocalA :frame anchor shifts to (0,75), :tick & Ordinal untouched" echoAOk true
  let trB ← unwrapOk "fetch vocalB" (← fetchTrackStep wsE6 "vocalB")
  let echoBOk :=
    match trB.patches with
    | [pf] => pf.anchor == .metric { coord := .frame, start := 25, stop := 75, atVersion := 2 }
    | _ => false
  check "W06b same-batch touched vocalB NOT double-moved (lands at (25,75))" echoBOk true
  let trC ← unwrapOk "fetch audio" (← fetchTrackStep wsE6 "audio")
  let echoCOk :=
    match trC.patches with
    | [pf] => pf.anchor == .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 }
    | _ => false
  check "W06c frame-domain audio track untouched by tempo echo" echoCOk true

  -- W07: Track.truncate 稀疏基线保持
  let trSparse : TestTrack :=
    { id := "vocal", kind := .vocal, metadata := "", extras := "",
      spansByVersion := [(1, [("n1", (0, 480))]), (5, [("n1", (0, 960))])],
      versionClock := [(1, 10), (5, 20)] }
  let trTrunc ← step "NeumeCore.Track.truncate" (trSparse, (3 : Version))
    (fun (p : TestTrack × Version) => p.1.truncate p.2)
  check "W07a truncate preserves spansAt baseline below cut"
    (trTrunc.spansAt 3 == trSparse.spansAt 3 &&
     trTrunc.spansAt 5 == trSparse.spansAt 5 &&
     trTrunc.latestSpans == trSparse.latestSpans) true
  let ev3 ← step "NeumeCore.Track.editVersionAt" (trTrunc, (3 : Version))
    (fun (p : TestTrack × Version) => p.1.editVersionAt p.2)
  let ev5 ← step "NeumeCore.Track.editVersionAt" (trTrunc, (5 : Version))
    (fun (p : TestTrack × Version) => p.1.editVersionAt p.2)
  check "W07b truncate preserves editVersionAt baseline below cut"
    (ev3, ev5)
    (trSparse.editVersionAt 3, trSparse.editVersionAt 5)

  -- W08: 完整 C1 History (Workspace) (Command) 端到端闭环
  let mut h : TestHist := History.new ws0 2 5
  h ← unwrapOk "H addTrack"
    (← historyRunStep h (.addTrack vocal : TestCmd))
  h ← unwrapOk "H insert n1"
    (← historyRunStep h
      (.batch [mkNoteInsertBatch "vocal" "n1" none 0 480 "la"] : TestCmd))
  -- 挂载未指定 ID 的 patch：铸造后 undo 再 redo 必须保持完全相同的 PatchId
  h ← unwrapOk "H attach"
    (← historyRunStep h (.attachPatches [ordPatch] : TestCmd))
  let mintedTrackOut ← step "NeumeCore.Workspace.fetchTrack" (h.present, "vocal")
    (fun (p : TestWS × TrackId) => Workspace.fetchTrack p.1 p.2)
  let mintedPid :=
    match mintedTrackOut with
    | .ok t =>
        match t.patches with
        | [p] => p.id
        | _ => none
    | .error _ => none
  let hAfterUndo ← unwrapOk "H undo attach" (← historyUndoStep h)
  let hAfterRedo ← unwrapOk "H redo attach" (← historyRedoStep hAfterUndo)
  let replayedTrackOut ← step "NeumeCore.Workspace.fetchTrack" (hAfterRedo.present, "vocal")
    (fun (p : TestWS × TrackId) => Workspace.fetchTrack p.1 p.2)
  let replayedPid :=
    match replayedTrackOut with
    | .ok t =>
        match t.patches with
        | [p] => p.id
        | _ => none
    | .error _ => none
  check "W08a attach → undo → redo preserves exact minted patch id"
    (mintedPid.isSome && replayedPid == mintedPid) true
  -- repatchPatches 单边撤销
  let pidStr := mintedPid.getD ""
  let repatched : EditPatch WPayload :=
    { id := none, trackId := "vocal",
      anchor := .ordinal { refs := ["n1"], atVersion := 1 },
      channel := "lyric", payload := "p_repatched" }
  h ← unwrapOk "H repatch"
    (← historyRunStep hAfterRedo
      (.repatchPatches [("vocal", pidStr, "repatched")] [repatched] : TestCmd))
  let hUndoRepatch ← unwrapOk "H undo repatch" (← historyUndoStep h)
  check "W08b single undo of repatchPatches restores pre-repatch workspace bitwise"
    hUndoRepatch.present hAfterRedo.present
  -- consumeDead 排空与撤销复活，以及空排空不落边
  let drainOut ← step "NeumeCore.Command.takeDeadPatchesInHistory" h
    (fun (h : TestHist) => Command.takeDeadPatchesInHistory defaultPatchIdMinter h)
  let (drained, hDrained) := drainOut
  check "W08c takeDeadPatchesInHistory drains 1 discarded patch as 1 edge"
    (drained.length, hDrained.seq == h.seq + 1) (1, true)
  let drainEmptyOut ← step "NeumeCore.Command.takeDeadPatchesInHistory" hDrained
    (fun (h : TestHist) => Command.takeDeadPatchesInHistory defaultPatchIdMinter h)
  let (drainedEmpty, hSame) := drainEmptyOut
  check "W08d empty drain records no history edge"
    (drainedEmpty.length, hSame == hDrained) (0, true)
  let hRevived ← unwrapOk "H undo consumeDead" (← historyUndoStep hDrained)
  let revivedTrackOut ← step "NeumeCore.Workspace.fetchTrack" (hRevived.present, "vocal")
    (fun (p : TestWS × TrackId) => Workspace.fetchTrack p.1 p.2)
  let deadCountRevived :=
    match revivedTrackOut with
    | .ok t => t.deadPatches.length
    | .error _ => 999
  check "W08e undo consumeDead revives graveyard" deadCountRevived 1
  -- 分叉 + 触发 squash + toSnapshot/restore 逐位往返
  let mut hb := hRevived
  hb ← unwrapOk "H branch rename"
    (← historyRunStep hb (.renameTrack "vocal" (some "B1") : TestCmd))
  hb ← unwrapOk "H branch meta"
    (← historyRunStep hb (.putTrackMetadata "vocal" "m1" : TestCmd))
  hb ← unwrapOk "H branch extras"
    (← historyRunStep hb (.putTrackExtras "vocal" "e1" : TestCmd))
  hb ← unwrapOk "H branch timeSigs"
    (← historyRunStep hb (.setTimeSigs [(1, (3, 4))] : TestCmd))
  check "W08f branched workspace history triggered squash within maxEdges"
    (hb.rootSeq > 0 && hb.seq - hb.rootSeq ≤ hb.maxEdges) true
  let snap ← step "NeumeCore.History.toSnapshot" hb History.toSnapshot
  let restored ← step "NeumeCore.History.restore" snap
    (fun (s : HistorySnapshot TestWS TestCmd) => History.restore execR s)
  check "W08g restore(toSnapshot) round-trips full Workspace History bitwise"
    restored (.ok hb)

  -- W09: Patch ID 单调铸造、永久墓碑与 Track 内作用域
  let (wsId1, mintedId1) ← unwrapOk "W09 first attach"
    (← attachPatchesStep ws5 [ordPatch])
  let (wsId2, mintedId2) ← unwrapOk "W09 second attach"
    (← attachPatchesStep wsId1 [ordPatch])
  check "W09a consecutive attach commands never collide"
    (mintedId1.map (fun p => p.id), mintedId2.map (fun p => p.id))
    ([some "Patch_0_0"], [some "Patch_1_0"])
  let pid1 := match mintedId1 with | [p] => p.id.getD "" | _ => ""
  let wsDiscard1 ← unwrapOk "W09 discard first"
    (← discardPatchesStep wsId2 [("vocal", pid1, "first")])
  let wsDiscard2 ← unwrapOk "W09 discard second"
    (← discardPatchesStep wsDiscard1 [("vocal", "Patch_1_0", "second")])
  let trackDiscard2 ← unwrapOk "W09 empty after scoped discards"
    (← fetchTrackStep wsDiscard2 "vocal")
  check "W09b both minted ids remain precisely addressable" trackDiscard2.patches.length 0
  let duplicatePatch : EditPatch WPayload := { ordPatch with id := some "dup" }
  let (wsDup, _) ← unwrapOk "W09 seed explicit id"
    (Workspace.attachPatches defaultPatchIdMinter wsId2 [duplicatePatch])
  vec "W09c explicit duplicate id rejected" "NeumeCore.Workspace.attachPatches"
    (wsDup, [duplicatePatch]) attachPatchesFn
    (.error (.trackInvalid "vocal" (.duplicatePatchId "dup")))
  let sameOld : EditPatch WPayload := { ordPatch with id := some pid1 }
  vec "W09d repatch cannot reuse discarded id" "NeumeCore.Command.execute"
    (wsId2, (.repatchPatches [("vocal", pid1, "replace")] [sameOld] : TestCmd))
    (fun (ws, cmd) => Command.execute defaultPatchIdMinter ws cmd)
    (.error (.trackInvalid "vocal" (.duplicatePatchId pid1)))
  let repOut ← step "NeumeCore.Command.execute"
    (wsId2, (.repatchPatches [("vocal", pid1, "replace")] [ordPatch] : TestCmd))
    (fun (ws, cmd) => Command.execute defaultPatchIdMinter ws cmd)
  let (wsRep, resolvedRep) ← unwrapOk "W09 fresh repatch" repOut
  let repatchedPid := match resolvedRep with
    | .repatchPatches _ [p] _ => p.id.getD ""
    | _ => ""
  check "W09e successful repatch mints a fresh identity" (repatchedPid != pid1) true
  let drainedOut ← step "NeumeCore.Workspace.takeDeadPatches" wsRep
    (fun (ws : TestWS) => Workspace.takeDeadPatches ws)
  let (_, wsRepDrained) := drainedOut
  vec "W09f draining graveyard does not revive id" "NeumeCore.Workspace.attachPatches"
    (wsRepDrained, [sameOld]) attachPatchesFn
    (.error (.trackInvalid "vocal" (.duplicatePatchId pid1)))
  let sharedAudio : EditPatch WPayload := { duplicatePatch with trackId := "audio" }
  let (wsCross, _) ← unwrapOk "W09 same id on two tracks"
    (Workspace.attachPatches defaultPatchIdMinter wsId2 [duplicatePatch, sharedAudio])
  let wsCrossDiscard ← unwrapOk "W09 discard only vocal scoped id"
    (Workspace.discardPatches wsCross [("vocal", "dup", "vocal only")])
  let crossAudio ← unwrapOk "W09 audio scoped id survives"
    (← fetchTrackStep wsCrossDiscard "audio")
  check "W09g patch id scope is track-local" crossAudio.patches.length 1

  -- W10: patchesAdd / addTrack 与 Track 生命周期守卫
  let noIdAdd : EditPatch WPayload := { ordPatch with id := none }
  vec "W10a patchesAdd requires resolved id" "NeumeCore.Workspace.applyBatch"
    (ws5, "vocal", (5 : Version), ([] : List (Op ElemId)),
      ({ patchesAdd := [noIdAdd] } : SideChanges WVal WPayload))
    (fun (ws, tid, v, ops, ch) => Workspace.applyBatch ws tid v ops ch)
    (.error (.trackInvalid "vocal" .missingPatchId))
  let foreignAdd : EditPatch WPayload := { duplicatePatch with trackId := "missing" }
  vec "W10b patchesAdd cannot disagree with containing track" "NeumeCore.Workspace.applyBatch"
    (ws5, "vocal", (5 : Version), ([] : List (Op ElemId)),
      ({ patchesAdd := [foreignAdd] } : SideChanges WVal WPayload))
    (fun (ws, tid, v, ops, ch) => Workspace.applyBatch ws tid v ops ch)
    (.error (.trackInvalid "vocal" (.patchTrackMismatch "vocal" "missing")))
  let tickAudioAdd : EditPatch WPayload :=
    { duplicatePatch with
      trackId := "audio"
      anchor := .metric { coord := .tick, start := 0, stop := 100, atVersion := 0 } }
  vec "W10c patchesAdd shares anchor-domain guard" "NeumeCore.Workspace.applyBatch"
    (ws5, "audio", (5 : Version), ([] : List (Op ElemId)),
      ({ patchesAdd := [tickAudioAdd] } : SideChanges WVal WPayload))
    (fun (ws, tid, v, ops, ch) => Workspace.applyBatch ws tid v ops ch)
    (.error (.anchorCoordMismatch .tick .frame))
  vec "W10d patchesAdd cannot reuse historically seen id" "NeumeCore.Workspace.applyBatch"
    (wsId2, "vocal", (5 : Version), ([] : List (Op ElemId)),
      ({ patchesAdd := [sameOld] } : SideChanges WVal WPayload))
    (fun (ws, tid, v, ops, ch) => Workspace.applyBatch ws tid v ops ch)
    (.error (.trackInvalid "vocal" (.duplicatePatchId pid1)))
  let badNewTrack : TestTrack :=
    { mkTrack "bad" .vocal with patches := [foreignAdd], seenPatchIds := ["dup"] }
  vec "W10e addTrack validates prepopulated patch ownership" "NeumeCore.Workspace.addTrack"
    (ws5, badNewTrack) addTrackFn
    (.error (.trackInvalid "bad" (.patchTrackMismatch "bad" "missing")))
  let wsRemoved ← unwrapOk "W10 remove audio" (← removeTrackStep ws5 "audio")
  vec "W10f removed track id cannot be reincarnated" "NeumeCore.Workspace.addTrack"
    (wsRemoved, audio) addTrackFn (.error (.trackIdRetired "audio"))

  -- W11: 原始状态的全量校验同样覆盖 Patch 身份
  let invalidRawTrack : TestTrack := { vocal with patches := [noIdAdd] }
  let invalidRawWs : TestWS := { ws5 with tracks := putAssoc ws5.tracks "vocal" invalidRawTrack }
  vec "W11 full validate rejects stored patch without id" "NeumeCore.Workspace.validate"
    invalidRawWs (fun (ws : TestWS) => Workspace.validate ws)
    (.error (.trackInvalid "vocal" .missingPatchId))

  -- W12: tempo 纯内容修改/删除读取独立编辑版本快照
  let updateTempoChanges : SideChanges WVal WPayload :=
    { elements := [("t0", .upsert (.tempo 60000))] }
  let wsUpdated ← unwrapOk "W12 tempo content update"
    (← applyBatchStep wsE5 Workspace.tempoGlobalId 4 [] updateTempoChanges)
  let ts4 ← step "NeumeCore.Workspace.tempoStepsAt" (wsUpdated, (4 : Version))
    (fun (p : TestWS × Version) => Workspace.tempoStepsAt p.1 p.2)
  let ts5 ← step "NeumeCore.Workspace.tempoStepsAt" (wsUpdated, (5 : Version))
    (fun (p : TestWS × Version) => Workspace.tempoStepsAt p.1 p.2)
  check "W12a old and new tempo snapshots stay distinct"
    (ts4, ts5) (some [(0, 120000)], some [(0, 60000)])
  let updatedA ← unwrapOk "W12 fetch updated vocalA" (← fetchTrackStep wsUpdated "vocalA")
  let updatedFrameOk :=
    match updatedA.patches with
    | pf :: _ => pf.anchor == .metric { coord := .frame, start := 0, stop := 100, atVersion := 1 }
    | _ => false
  check "W12b tempo content update echoes frame anchor" updatedFrameOk true
  let hTempo0 : TestHist := History.new wsE5
  let hTempo ← unwrapOk "W12 history tempo update"
    (← historyRunStep hTempo0
      (.batch [(Workspace.tempoGlobalId, [], updateTempoChanges)] : TestCmd))
  let hTempoUndo ← unwrapOk "W12 undo tempo update" (← historyUndoStep hTempo)
  let hTempoRedo ← unwrapOk "W12 redo tempo update" (← historyRedoStep hTempoUndo)
  check "W12c tempo snapshots replay bitwise through history" hTempoRedo.present hTempo.present
  let wsDeleted ← unwrapOk "W12 delete tempo"
    (← applyBatchStep wsE5 Workspace.tempoGlobalId 4 [.delete "t0"]
      { elements := [("t0", .delete)], spanSnapshot := [("t0", .delete)] })
  let ts4b ← step "NeumeCore.Workspace.tempoStepsAt" (wsDeleted, (4 : Version))
    (fun (p : TestWS × Version) => Workspace.tempoStepsAt p.1 p.2)
  let ts5b ← step "NeumeCore.Workspace.tempoStepsAt" (wsDeleted, (5 : Version))
    (fun (p : TestWS × Version) => Workspace.tempoStepsAt p.1 p.2)
  check "W12d deletion preserves old snapshot and clears new snapshot"
    (ts4b, ts5b) (some [(0, 120000)], none)
  let deletedA ← unwrapOk "W12 fetch deleted vocalA" (← fetchTrackStep wsDeleted "vocalA")
  check "W12e missing new tempo visibly kills only frame anchor"
    (deletedA.patches.length, deletedA.deadPatches.length) (2, 1)

  IO.println s!"All {← suiteCount} NeumeCore Workspace/Command checks passed."

end NeumeCore.WorkspaceChecks
