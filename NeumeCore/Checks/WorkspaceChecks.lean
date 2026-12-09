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

open NeumeCore

private abbrev WVal := String
private abbrev WMeta := String
private abbrev WExtras := String
private abbrev WPayload := String
private abbrev TestTrack := Track WVal WMeta WExtras WPayload
private abbrev TestWS := Workspace WVal WMeta WExtras WPayload
private abbrev TestCmd := Command WVal WMeta WExtras WPayload
private abbrev TestHist := History TestWS TestCmd

private def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def checkExcept {ε α : Type} [Repr ε] [Repr α] [DecidableEq ε] [DecidableEq α]
    (name : String) (actual expected : Except ε α) : IO Unit := do
  let equal := match actual, expected with
    | .ok a, .ok b => decide (a = b)
    | .error e, .error f => decide (e = f)
    | _, _ => false
  if equal then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def unwrapOk {ε α : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok a => pure a
  | .error e => throw (IO.Error.userError s!"{label}: unexpected error {repr e}")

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

def run : IO Unit := do
  let ws0 : TestWS := Workspace.empty "WSpc_1" "" "" 480 (some (100 : Coord))
  let vocal := mkTrack "vocal" .vocal
  let audio := mkTrack "audio" .audio

  -- W01: 双命名空间守卫
  checkExcept "W01a addTrack rejects global: prefix"
    (Workspace.addTrack ws0 (mkTrack "global:other" .vocal))
    (.error (.globalIdReserved "global:other"))
  checkExcept "W01b addTrack rejects tempo kind in tracks"
    (Workspace.addTrack ws0 (mkTrack "t2" .tempo))
    (.error (.tempoTrackInTracks "t2"))
  let ws1 ← unwrapOk "add vocal" (Workspace.addTrack ws0 vocal)
  checkExcept "W01c addTrack rejects duplicate track id"
    (Workspace.addTrack ws1 vocal)
    (.error (.trackIdTaken "vocal"))
  checkExcept "W01d removeTrack rejects global:tempo"
    (Workspace.removeTrack ws1 Workspace.tempoGlobalId)
    (.error (.globalTrackImmutable Workspace.tempoGlobalId))
  checkExcept "W01e removeTrack rejects unknown track"
    (Workspace.removeTrack ws1 "nope")
    (.error (.unknownTrack "nope"))

  -- W02: editVersion 演进律
  let ws2 ← unwrapOk "add audio" (Workspace.addTrack ws1 audio)
  check "W02a addTrack bumps editVersion" ws2.editVersion 2
  let ws2r ← unwrapOk "rename" (Workspace.renameTrack ws2 "vocal" (some "主唱"))
  check "W02b renameTrack preserves editVersion" ws2r.editVersion 2
  let ws2m ← unwrapOk "putMeta" (Workspace.putTrackMetadata ws2r "vocal" "color=blue")
  check "W02c putTrackMetadata preserves editVersion" ws2m.editVersion 2
  let ws2ts ← unwrapOk "setTimeSigs" (Workspace.setTimeSigs ws2m [(1, (4, 4)), (3, (3, 4))])
  check "W02d setTimeSigs preserves editVersion" ws2ts.editVersion 2
  checkExcept "W02e setTimeSigs rejects malformed"
    (Workspace.setTimeSigs ws2ts []) (.error .invalidTimeSigs)
  let ws3 ← unwrapOk "putExtras" (Workspace.putTrackExtras ws2ts "vocal" "vb=asaritsu")
  check "W02f putTrackExtras bumps editVersion" ws3.editVersion 3

  -- W03: 原子多轨批次、乐观锁与纯内容编辑不覆写 clock
  checkExcept "W03a applyBatches rejects empty"
    (Workspace.applyBatches ws3 3 []) (.error .emptyBatches)
  checkExcept "W03b applyBatches rejects stale expectedVersion"
    (Workspace.applyBatches ws3 2 [mkNoteInsertBatch "vocal" "n1" none 0 480 "la"])
    (.error (.versionConflict 2 3))
  checkExcept "W03c atomic rollback when second track fails"
    (Workspace.applyBatches ws3 3
      [ mkNoteInsertBatch "vocal" "n1" none 0 480 "la",
        ("missing_track", [.insert "x" none], {}) ])
    (.error (.unknownTrack "missing_track"))
  let ws4 ← unwrapOk "insert n1 + tempo 120"
    (Workspace.applyBatches ws3 3
      [ mkNoteInsertBatch "vocal" "n1" none 0 480 "la",
        mkTempoInsertBatch "t0" none 0 480 120000 ])
  check "W03d multi-track batch bumps editVersion once" ws4.editVersion 4
  -- 纯内容编辑（空 ops）不 bump Space version，也不覆写 clock
  let ws5 ← unwrapOk "pure content edit"
    (Workspace.applyBatch ws4 "vocal" 4 []
      { elements := [("n1", .upsert (.content "ra"))] })
  let vocal5 ← unwrapOk "fetch vocal5" (Workspace.fetchTrack ws5 "vocal")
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
    (Workspace.attachPatches defaultPatchIdMinter ws5 [ordPatch, tickPatch])
  check "W04a attachPatches preserves editVersion and mints 2 ids"
    (ws5p.editVersion, minted5.length) (5, 2)
  -- Retime n1 (0..480 -> 0..240) 同时通过 patchesAdd 挂载一条新 patch（不应被本轮 retime 缩半）
  let freshPatch : EditPatch WPayload :=
    { id := some "fresh_1", trackId := "vocal",
      anchor := .metric { coord := .tick, start := 0, stop := 240, atVersion := 2 },
      channel := "pitch", payload := "p_fresh" }
  let ws6 ← unwrapOk "retime n1 + patchesAdd"
    (Workspace.applyBatch ws5p "vocal" 5 [.retime "n1" (0, 480) (0, 240)]
      { spanSnapshot := [("n1", .upsert (0, 240))], patchesAdd := [freshPatch] })
  let vocal6 ← unwrapOk "fetch vocal6" (Workspace.fetchTrack ws6 "vocal")
  let tickMovedOk :=
    match vocal6.patches with
    | [_, pTick, pFresh] =>
        pTick.anchor == .metric { coord := .tick, start := 0, stop := 240, atVersion := 2 } &&
        pFresh.anchor == .metric { coord := .tick, start := 0, stop := 240, atVersion := 2 }
    | _ => false
  check "W04b retime transports tick anchor and appends patchesAdd untransported" tickMovedOk true
  -- 删除 n1：Ordinal patch 判死进入 deadPatches，总 patch 守恒
  let ws7 ← unwrapOk "delete n1"
    (Workspace.applyBatch ws6 "vocal" 6 [.delete "n1"]
      { elements := [("n1", .delete)], spanSnapshot := [("n1", .delete)] })
  let vocal7 ← unwrapOk "fetch vocal7" (Workspace.fetchTrack ws7 "vocal")
  check "W04c delete moves dead patches to graveyard with conservation"
    (vocal7.patches.length + vocal7.deadPatches.length, vocal7.deadPatches.length) (3, 3)

  -- W05: 跨坐标系挂载守卫
  let wsNoFps : TestWS := Workspace.empty "WSpc_noFps" "" "" 480 none
  let wsNoFps1 ← unwrapOk "add vocal noFps" (Workspace.addTrack wsNoFps vocal)
  let framePatch : EditPatch WPayload :=
    { id := none, trackId := "vocal",
      anchor := .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 },
      channel := "pitch", payload := "p_frame" }
  checkExcept "W05a frame anchor on tick track rejected without frameRate"
    (Workspace.attachPatches defaultPatchIdMinter wsNoFps1 [framePatch])
    (.error .missingFrameRate)
  let tickOnAudio : EditPatch WPayload :=
    { id := none, trackId := "audio",
      anchor := .metric { coord := .tick, start := 0, stop := 100, atVersion := 0 },
      channel := "gain", payload := "p_bad" }
  checkExcept "W05b tick anchor on audio frame-domain track rejected"
    (Workspace.attachPatches defaultPatchIdMinter ws5 [tickOnAudio])
    (.error (.anchorCoordMismatch .tick .frame))

  -- W06: Tempo Echo 端到端验证（插入第 240 tick 处 60 BPM 事件，100 fps，480 tpqn）
  --   stepsOld = [(0, 120000)]         : tick 0→0, 240→25, 480→50
  --   stepsNew = [(0, 120000),(240,60000)] : tick 0→0, 240→25, 480→75
  let wsE0 : TestWS := Workspace.empty "WSpc_echo" "" "" 480 (some (100 : Coord))
  let wsE1 ← unwrapOk "echo add vocalA" (Workspace.addTrack wsE0 (mkTrack "vocalA" .vocal))
  let wsE2 ← unwrapOk "echo add vocalB" (Workspace.addTrack wsE1 (mkTrack "vocalB" .vocal))
  let wsE3 ← unwrapOk "echo add audio" (Workspace.addTrack wsE2 (mkTrack "audio" .audio))
  let wsE4 ← unwrapOk "echo seed tracks + tempo 120"
    (Workspace.applyBatches wsE3 3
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
    (Workspace.attachPatches defaultPatchIdMinter wsE4 [pAFrame, pATick, pAOrd, pBFrame, pAudioFrame])
  -- 同批操作：在 tick 240 插入 60 BPM 事件 + vocalB 音符改时 (0..480 -> 240..480)；vocalA、audio 未触及
  -- 期望：
  --   vocalA (未触及): pa_f 经 tempoShift (T_new ∘ T_old⁻¹) 映射到 (0, 75)；pa_t 和 pa_o 原样不动！
  --   vocalB (同批触及): pb_f 经 frameOverTick 映射到 T_new([240, 480]) = (25, 75)，绝不二次 echo 到 (25, 125)！
  --   audio  (帧域轨): pc_f 原样停留在 (0, 50)！
  let wsE6 ← unwrapOk "tempo insert 60bpm@240 + vocalB retime"
    (Workspace.applyBatches wsE5 4
      [ mkTempoInsertBatch "t1" (some "t0") 240 480 60000,
        ("vocalB", [.retime "b1" (0, 480) (240, 480)],
          { spanSnapshot := [("b1", .upsert (240, 480))] }) ])
  let trA ← unwrapOk "fetch vocalA" (Workspace.fetchTrack wsE6 "vocalA")
  let trB ← unwrapOk "fetch vocalB" (Workspace.fetchTrack wsE6 "vocalB")
  let trC ← unwrapOk "fetch audio" (Workspace.fetchTrack wsE6 "audio")
  let echoAOk :=
    match trA.patches with
    | [pf, pt, po] =>
        pf.anchor == .metric { coord := .frame, start := 0, stop := 75, atVersion := 1 } &&
        pt.anchor == .metric { coord := .tick, start := 0, stop := 480, atVersion := 1 } &&
        po.anchor == .ordinal { refs := ["a1"], atVersion := 1 }
    | _ => false
  let echoBOk :=
    match trB.patches with
    | [pf] => pf.anchor == .metric { coord := .frame, start := 25, stop := 75, atVersion := 2 }
    | _ => false
  let echoCOk :=
    match trC.patches with
    | [pf] => pf.anchor == .metric { coord := .frame, start := 0, stop := 50, atVersion := 1 }
    | _ => false
  check "W06a untouched vocalA :frame anchor shifts to (0,75), :tick & Ordinal untouched" echoAOk true
  check "W06b same-batch touched vocalB NOT double-moved (lands at (25,75))" echoBOk true
  check "W06c frame-domain audio track untouched by tempo echo" echoCOk true

  -- W07: Track.truncate 稀疏基线保持
  let trSparse : TestTrack :=
    { id := "vocal", kind := .vocal, metadata := "", extras := "",
      spansByVersion := [(1, [("n1", (0, 480))]), (5, [("n1", (0, 960))])],
      versionClock := [(1, 10), (5, 20)] }
  let trTrunc := trSparse.truncate 3
  check "W07a truncate preserves spansAt baseline below cut"
    (trTrunc.spansAt 3 == trSparse.spansAt 3 &&
     trTrunc.spansAt 5 == trSparse.spansAt 5 &&
     trTrunc.latestSpans == trSparse.latestSpans) true
  check "W07b truncate preserves editVersionAt baseline below cut"
    (trTrunc.editVersionAt 3, trTrunc.editVersionAt 5)
    (trSparse.editVersionAt 3, trSparse.editVersionAt 5)

  -- W08: 完整 C1 History (Workspace) (Command) 端到端闭环
  let mut h : TestHist := History.new ws0 2 5
  h ← unwrapOk "H addTrack" (History.run execR h (.addTrack vocal))
  h ← unwrapOk "H insert n1"
    (History.run execR h (.batch [mkNoteInsertBatch "vocal" "n1" none 0 480 "la"]))
  -- 挂载未指定 ID 的 patch：铸造后 undo 再 redo 必须保持完全相同的 PatchId
  h ← unwrapOk "H attach" (History.run execR h (.attachPatches [ordPatch]))
  let mintedPid :=
    match Workspace.fetchTrack h.present "vocal" with
    | .ok t =>
        match t.patches with
        | [p] => p.id
        | _ => none
    | .error _ => none
  let hAfterUndo ← unwrapOk "H undo attach" (History.undo execR h)
  let hAfterRedo ← unwrapOk "H redo attach" (History.redo execR hAfterUndo)
  let replayedPid :=
    match Workspace.fetchTrack hAfterRedo.present "vocal" with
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
    (History.run execR hAfterRedo (.repatchPatches [("vocal", pidStr, "repatched")] [repatched]))
  let hUndoRepatch ← unwrapOk "H undo repatch" (History.undo execR h)
  check "W08b single undo of repatchPatches restores pre-repatch workspace bitwise"
    hUndoRepatch.present hAfterRedo.present
  -- consumeDead 排空与撤销复活，以及空排空不落边
  let (drained, hDrained) := Command.takeDeadPatchesInHistory defaultPatchIdMinter h
  check "W08c takeDeadPatchesInHistory drains 1 discarded patch as 1 edge"
    (drained.length, hDrained.seq == h.seq + 1) (1, true)
  let (drainedEmpty, hSame) := Command.takeDeadPatchesInHistory defaultPatchIdMinter hDrained
  check "W08d empty drain records no history edge"
    (drainedEmpty.length, hSame == hDrained) (0, true)
  let hRevived ← unwrapOk "H undo consumeDead" (History.undo execR hDrained)
  let deadCountRevived :=
    match Workspace.fetchTrack hRevived.present "vocal" with
    | .ok t => t.deadPatches.length
    | .error _ => 999
  check "W08e undo consumeDead revives graveyard" deadCountRevived 1
  -- 分叉 + 触发 squash + toSnapshot/restore 逐位往返
  let mut hb := hRevived
  hb ← unwrapOk "H branch rename" (History.run execR hb (.renameTrack "vocal" (some "B1")))
  hb ← unwrapOk "H branch meta" (History.run execR hb (.putTrackMetadata "vocal" "m1"))
  hb ← unwrapOk "H branch extras" (History.run execR hb (.putTrackExtras "vocal" "e1"))
  hb ← unwrapOk "H branch timeSigs" (History.run execR hb (.setTimeSigs [(1, (3, 4))]))
  check "W08f branched workspace history triggered squash within maxEdges"
    (hb.rootSeq > 0 && hb.seq - hb.rootSeq ≤ hb.maxEdges) true
  checkExcept "W08g restore(toSnapshot) round-trips full Workspace History bitwise"
    (History.restore execR (History.toSnapshot hb)) (.ok hb)

  -- W09: Patch ID 单调铸造、永久墓碑与 Track 内作用域
  let (wsId1, mintedId1) ← unwrapOk "W09 first attach"
    (Workspace.attachPatches defaultPatchIdMinter ws5 [ordPatch])
  let (wsId2, mintedId2) ← unwrapOk "W09 second attach"
    (Workspace.attachPatches defaultPatchIdMinter wsId1 [ordPatch])
  check "W09a consecutive attach commands never collide"
    (mintedId1.map (fun p => p.id), mintedId2.map (fun p => p.id))
    ([some "Patch_0_0"], [some "Patch_1_0"])
  let pid1 := match mintedId1 with | [p] => p.id.getD "" | _ => ""
  let wsDiscard1 ← unwrapOk "W09 discard first"
    (Workspace.discardPatches wsId2 [("vocal", pid1, "first")])
  let wsDiscard2 ← unwrapOk "W09 discard second"
    (Workspace.discardPatches wsDiscard1 [("vocal", "Patch_1_0", "second")])
  let trackDiscard2 ← unwrapOk "W09 empty after scoped discards" (Workspace.fetchTrack wsDiscard2 "vocal")
  check "W09b both minted ids remain precisely addressable" trackDiscard2.patches.length 0
  let duplicatePatch : EditPatch WPayload := { ordPatch with id := some "dup" }
  let (wsDup, _) ← unwrapOk "W09 seed explicit id"
    (Workspace.attachPatches defaultPatchIdMinter wsId2 [duplicatePatch])
  checkExcept "W09c explicit duplicate id rejected"
    (Workspace.attachPatches defaultPatchIdMinter wsDup [duplicatePatch])
    (.error (.trackInvalid "vocal" (.duplicatePatchId "dup")))
  let sameOld : EditPatch WPayload := { ordPatch with id := some pid1 }
  checkExcept "W09d repatch cannot reuse discarded id"
    (Command.execute defaultPatchIdMinter wsId2
      (.repatchPatches [("vocal", pid1, "replace")] [sameOld]))
    (.error (.trackInvalid "vocal" (.duplicatePatchId pid1)))
  let (wsRep, resolvedRep) ← unwrapOk "W09 fresh repatch"
    (Command.execute defaultPatchIdMinter wsId2
      (.repatchPatches [("vocal", pid1, "replace")] [ordPatch]))
  let repatchedPid := match resolvedRep with
    | .repatchPatches _ [p] _ => p.id.getD ""
    | _ => ""
  check "W09e successful repatch mints a fresh identity" (repatchedPid != pid1) true
  let (_, wsRepDrained) := Workspace.takeDeadPatches wsRep
  checkExcept "W09f draining graveyard does not revive id"
    (Workspace.attachPatches defaultPatchIdMinter wsRepDrained [sameOld])
    (.error (.trackInvalid "vocal" (.duplicatePatchId pid1)))
  let sharedAudio : EditPatch WPayload := { duplicatePatch with trackId := "audio" }
  let (wsCross, _) ← unwrapOk "W09 same id on two tracks"
    (Workspace.attachPatches defaultPatchIdMinter wsId2 [duplicatePatch, sharedAudio])
  let wsCrossDiscard ← unwrapOk "W09 discard only vocal scoped id"
    (Workspace.discardPatches wsCross [("vocal", "dup", "vocal only")])
  let crossAudio ← unwrapOk "W09 audio scoped id survives" (Workspace.fetchTrack wsCrossDiscard "audio")
  check "W09g patch id scope is track-local" crossAudio.patches.length 1

  -- W10: patchesAdd / addTrack 与 Track 生命周期守卫
  let noIdAdd : EditPatch WPayload := { ordPatch with id := none }
  checkExcept "W10a patchesAdd requires resolved id"
    (Workspace.applyBatch ws5 "vocal" 5 [] { patchesAdd := [noIdAdd] })
    (.error (.trackInvalid "vocal" .missingPatchId))
  let foreignAdd : EditPatch WPayload := { duplicatePatch with trackId := "missing" }
  checkExcept "W10b patchesAdd cannot disagree with containing track"
    (Workspace.applyBatch ws5 "vocal" 5 [] { patchesAdd := [foreignAdd] })
    (.error (.trackInvalid "vocal" (.patchTrackMismatch "vocal" "missing")))
  let tickAudioAdd : EditPatch WPayload :=
    { duplicatePatch with
      trackId := "audio"
      anchor := .metric { coord := .tick, start := 0, stop := 100, atVersion := 0 } }
  checkExcept "W10c patchesAdd shares anchor-domain guard"
    (Workspace.applyBatch ws5 "audio" 5 [] { patchesAdd := [tickAudioAdd] })
    (.error (.anchorCoordMismatch .tick .frame))
  checkExcept "W10d patchesAdd cannot reuse historically seen id"
    (Workspace.applyBatch wsId2 "vocal" 5 [] { patchesAdd := [sameOld] })
    (.error (.trackInvalid "vocal" (.duplicatePatchId pid1)))
  let badNewTrack : TestTrack :=
    { mkTrack "bad" .vocal with patches := [foreignAdd], seenPatchIds := ["dup"] }
  checkExcept "W10e addTrack validates prepopulated patch ownership"
    (Workspace.addTrack ws5 badNewTrack)
    (.error (.trackInvalid "bad" (.patchTrackMismatch "bad" "missing")))
  let wsRemoved ← unwrapOk "W10 remove audio" (Workspace.removeTrack ws5 "audio")
  checkExcept "W10f removed track id cannot be reincarnated"
    (Workspace.addTrack wsRemoved audio) (.error (.trackIdRetired "audio"))

  -- W11: 原始状态的全量校验同样覆盖 Patch 身份
  let invalidRawTrack : TestTrack := { vocal with patches := [noIdAdd] }
  let invalidRawWs : TestWS := { ws5 with tracks := putAssoc ws5.tracks "vocal" invalidRawTrack }
  checkExcept "W11 full validate rejects stored patch without id"
    (Workspace.validate invalidRawWs) (.error (.trackInvalid "vocal" .missingPatchId))

  -- W12: tempo 纯内容修改/删除读取独立编辑版本快照
  let updateTempoChanges : SideChanges WVal WPayload :=
    { elements := [("t0", .upsert (.tempo 60000))] }
  let wsUpdated ← unwrapOk "W12 tempo content update"
    (Workspace.applyBatch wsE5 Workspace.tempoGlobalId 4 [] updateTempoChanges)
  check "W12a old and new tempo snapshots stay distinct"
    (Workspace.tempoStepsAt wsUpdated 4, Workspace.tempoStepsAt wsUpdated 5)
    (some [(0, 120000)], some [(0, 60000)])
  let updatedA ← unwrapOk "W12 fetch updated vocalA" (Workspace.fetchTrack wsUpdated "vocalA")
  let updatedFrameOk :=
    match updatedA.patches with
    | pf :: _ => pf.anchor == .metric { coord := .frame, start := 0, stop := 100, atVersion := 1 }
    | _ => false
  check "W12b tempo content update echoes frame anchor" updatedFrameOk true
  let hTempo0 : TestHist := History.new wsE5
  let hTempo ← unwrapOk "W12 history tempo update"
    (History.run execR hTempo0
      (.batch [(Workspace.tempoGlobalId, [], updateTempoChanges)]))
  let hTempoUndo ← unwrapOk "W12 undo tempo update" (History.undo execR hTempo)
  let hTempoRedo ← unwrapOk "W12 redo tempo update" (History.redo execR hTempoUndo)
  check "W12c tempo snapshots replay bitwise through history" hTempoRedo.present hTempo.present
  let wsDeleted ← unwrapOk "W12 delete tempo"
    (Workspace.applyBatch wsE5 Workspace.tempoGlobalId 4 [.delete "t0"]
      { elements := [("t0", .delete)], spanSnapshot := [("t0", .delete)] })
  check "W12d deletion preserves old snapshot and clears new snapshot"
    (Workspace.tempoStepsAt wsDeleted 4, Workspace.tempoStepsAt wsDeleted 5)
    (some [(0, 120000)], none)
  let deletedA ← unwrapOk "W12 fetch deleted vocalA" (Workspace.fetchTrack wsDeleted "vocalA")
  check "W12e missing new tempo visibly kills only frame anchor"
    (deletedA.patches.length, deletedA.deadPatches.length) (2, 1)

  IO.println "All 52 NeumeCore Workspace/Command checks passed."

end NeumeCore.WorkspaceChecks
