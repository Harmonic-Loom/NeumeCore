import NeumeCore.ResolveLaws

/-!
# NeumeCore.ResolveChecks

C3 可执行回归测试（镜像 `apps/coconut/test/coconut/resolve_test.exs` 全部核心场景）：
- `R01` 空工作区与空 patch 列表通过检查
- `R02` 静态 channel 正常裁决与端口折叠
- `R03` 静态 channel 底料漂移触发 `conflict` 一票否决
- `R04` 跨阶段无短路全量聚合（`transport` + `unknownChannel` + `projectionFailed` + 2× `conflict`）
- `R05` `:probe` 阶段跳过静态 digest 裁决（即使 `projection` 恒报错且内容漂移仍放行）
- `R06` `:probe` 阶段锚点死亡仍由 Transport 阶段捕获（写时进坟场 / 过期锚点检查期判死）
- `R07` Fanout 扇出多端口 + 同端口后写覆盖前写 + 端口键无重复
- `R08` 写时 `Workspace.applyBatches` 与检查期 `Resolve.runCheck` 端到端闭环（传输幂等）
-/

set_option autoImplicit false

namespace NeumeCore.ResolveChecks

open NeumeCore
open NeumeCore.Resolve

private abbrev NoteVal := String
private abbrev TestPayload := String
private abbrev TestBase := String
private abbrev TestErr := String
private abbrev TestPort := PortRef String String
private abbrev TestWs := Workspace NoteVal Unit Unit TestPayload
private abbrev TestTrack := Track NoteVal Unit Unit TestPayload
private abbrev TestPatch := EditPatch TestPayload
private abbrev TestChannel := ChannelSpec NoteVal Unit Unit TestPayload TestBase TestErr String String TestPayload
private abbrev TestRegistry := ChannelRegistry NoteVal Unit Unit TestPayload TestBase TestErr String String TestPayload
private abbrev TestVerdict := Verdict TestPayload TestErr String String TestPayload

private def digestFn (base : TestBase) : String := s!"sha:{base}"

private def mkVocalTrack (tid : TrackId) : TestTrack :=
  { id := tid, kind := .vocal, metadata := (), extras := () }

private def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def unwrapOk {ε α : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok v => pure v
  | .error e => throw (IO.Error.userError s!"{label}: unexpected error {repr e}")

/-- 静态歌词 channel：投影音符内容为底料，写入单端口 `(:synth, :lyric)`。 -/
private def lyricChannel : TestChannel :=
  { resolveStage := .static
    projection := fun ws patch =>
      match ws.fetchTrack patch.trackId with
      | .error _ => .error "unknown_track"
      | .ok track =>
          match patch.anchor with
          | .ordinal o =>
              match o.refs with
              | id :: _ =>
                  match lookupAssoc track.elementsById id with
                  | some (.content v) => .ok v
                  | _ => .error s!"missing_note:{id}"
              | [] => .error "empty_refs"
          | _ => .error "unsupported_anchor"
    target := fun _patch payload => [({ node := "synth", port := "lyric" }, payload)] }

/-- 每音符端口 channel：静态投影，端口随锚点 `note_id` 变化。 -/
private def notePitchChannel : TestChannel :=
  { resolveStage := .static
    projection := lyricChannel.projection
    target := fun patch payload =>
      match patch.anchor with
      | .ordinal o =>
          match o.refs with
          | id :: _ => [({ node := id, port := "pitch" }, payload)]
          | [] => []
      | _ => [] }

/-- Fanout channel：把单条 payload 扇出到两个端口。 -/
private def fanoutChannel : TestChannel :=
  { resolveStage := .static
    projection := lyricChannel.projection
    target := fun _patch payload =>
      [ ({ node := "synth", port := "lyric" }, payload)
      , ({ node := "synth", port := "energy" }, s!"energy:{payload}") ] }

/-- `:probe` 阶段 channel：projection 恒报错，验证 Resolve 绝不调用它。 -/
private def probeChannel : TestChannel :=
  { resolveStage := .probe
    projection := fun _ws _patch => .error "probe_stage_must_not_be_called"
    target := fun patch payload =>
      match patch.anchor with
      | .ordinal o =>
          match o.refs with
          | id :: _ => [({ node := id, port := "probe_pin" }, payload)]
          | [] => []
      | _ => [] }

/-- 故意触发 `projectionFailed` 的静态 channel。 -/
private def failingProjectionChannel : TestChannel :=
  { resolveStage := .static
    projection := fun _ws _patch => .error "projection_boom"
    target := fun _ _ => [] }

private def baseChannels : TestRegistry :=
  [ ("lyric", lyricChannel)
  , ("pitch", notePitchChannel)
  , ("fanout", fanoutChannel)
  , ("probe_pin", probeChannel)
  , ("broken", failingProjectionChannel) ]

private def insertNote (ws : TestWs) (tid : TrackId) (nid : ElemId)
    (afterId : Option ElemId) (start stop : Int) (lyric : NoteVal) : IO TestWs := do
  let ops := [Op.insert nid afterId]
  let changes : SideChanges NoteVal TestPayload :=
    { elements := [(nid, .upsert (.content lyric))]
      spanSnapshot := [(nid, .upsert ((start : Coord), (stop : Coord)))] }
  unwrapOk s!"insertNote {nid}" (Workspace.applyBatches ws ws.editVersion [(tid, ops, changes)])

private def rewriteNoteInPlace (ws : TestWs) (tid : TrackId) (nid : ElemId) (newLyric : NoteVal) :
    IO TestWs := do
  let track ← unwrapOk "fetchTrack" (ws.fetchTrack tid)
  let updated := { track with elementsById := putAssoc track.elementsById nid (.content newLyric) }
  pure (ws.putTrack updated)

private def mkOrdinalPatch (tid : TrackId) (channel : String) (nid : ElemId) (ver : Version)
    (base : TestBase) (payload : TestPayload) : TestPatch :=
  { id := none
    trackId := tid
    anchor := .ordinal { refs := [nid], adjacent := false, atVersion := ver }
    channel := channel
    baseDigest := digestFn base
    payload := payload }

private def attachOne (ws : TestWs) (idx : Nat) (p : TestPatch) :
    IO (TestWs × TestPatch) :=
  unwrapOk s!"attachPatch {idx}" (Workspace.attachPatch defaultPatchIdMinter ws.editVersion idx ws p)

private def baseWorkspace : IO TestWs := do
  let ws0 : TestWs := Workspace.empty "ws-resolve" () () 480 (some (100 : Coord))
  unwrapOk "add vocal" (Workspace.addTrack ws0 (mkVocalTrack "vocal"))

def run : IO Unit := do
  -- R01：空工作区 / 空 patch 列表通过检查，返回空干预与空幸存列表
  let ws0 ← baseWorkspace
  check "R01 empty workspace passes"
    (runCheck digestFn ws0 baseChannels)
    (.passed [] [])

  -- R02：静态 channel 正常裁决并折叠到目标端口
  let ws1 ← insertNote ws0 "vocal" "n1" none 0 480 "ra"
  let t1 ← unwrapOk "t1" (ws1.fetchTrack "vocal")
  let p1 := mkOrdinalPatch "vocal" "lyric" "n1" t1.space.version "ra" "ran"
  let (ws2, minted1) ← attachOne ws1 0 p1
  check "R02 static lyric patch resolves and folds"
    (runCheck digestFn ws2 baseChannels)
    (.passed [({ node := "synth", port := "lyric" }, "ran")] [minted1])

  -- R03：底料内容漂移触发 conflict 一票否决，不静默放行
  let ws3 ← rewriteNoteInPlace ws2 "vocal" "n1" "ri"
  check "R03 stale base digest vetoes with conflict"
    (runCheck digestFn ws3 baseChannels)
    (.failed
      [{ kind := .conflict (digestFn "ra") (digestFn "ri")
         trackId := "vocal"
         patch := minted1
         channel := "lyric" }])

  -- R04：跨阶段无短路全量聚合（1× transport + 2× conflict + 1× unknownChannel + 1× projectionFailed）
  let ws4a ← insertNote ws0 "vocal" "n1" none 0 480 "a"
  let ws4b ← insertNote ws4a "vocal" "n2" (some "n1") 480 960 "b"
  let t4 ← unwrapOk "t4" (ws4b.fetchTrack "vocal")
  let v4 := t4.space.version
  -- 构造 5 条不同失败模式的 patch（直接放入 track.patches 模拟未写时清理的过期锚 + 各类静态失败）
  let pStale : TestPatch :=
    { id := some "p_stale", trackId := "vocal"
      anchor := .ordinal { refs := ["ghost"], adjacent := false, atVersion := v4 }
      channel := "lyric", baseDigest := digestFn "a", payload := "x0" }
  let pConf1 : TestPatch :=
    { id := some "p_c1", trackId := "vocal"
      anchor := .ordinal { refs := ["n1"], adjacent := false, atVersion := v4 }
      channel := "lyric", baseDigest := digestFn "OLD1", payload := "x1" }
  let pUnk : TestPatch :=
    { id := some "p_unk", trackId := "vocal"
      anchor := .ordinal { refs := ["n1"], adjacent := false, atVersion := v4 }
      channel := "no_such_channel", baseDigest := digestFn "a", payload := "x2" }
  let pProj : TestPatch :=
    { id := some "p_proj", trackId := "vocal"
      anchor := .ordinal { refs := ["n2"], adjacent := false, atVersion := v4 }
      channel := "broken", baseDigest := digestFn "b", payload := "x3" }
  let pConf2 : TestPatch :=
    { id := some "p_c2", trackId := "vocal"
      anchor := .ordinal { refs := ["n2"], adjacent := false, atVersion := v4 }
      channel := "pitch", baseDigest := digestFn "OLD2", payload := "x4" }
  let ws4 := ws4b.putTrack { t4 with patches := [pStale, pConf1, pUnk, pProj, pConf2] }
  let r04 : TestVerdict := runCheck digestFn ws4 baseChannels
  match r04 with
  | .passed _ _ => throw (IO.Error.userError "R04 expected failed verdict")
  | .failed entries =>
      check "R04 aggregates all 5 failures without short-circuit" entries.length 5
      check "R04 entry kinds in deterministic stage order"
        (entries.map (fun (e : CheckEntry TestPayload TestErr) => (e.patch.id, e.channel)))
        [ (some "p_stale", "lyric")
        , (some "p_c1", "lyric")
        , (some "p_unk", "no_such_channel")
        , (some "p_proj", "broken")
        , (some "p_c2", "pitch") ]
      check "R04 first entry is transport error"
        (entries.head?.map (fun (e : CheckEntry TestPayload TestErr) => e.kind))
        (some (CheckEntryKind.transport (.transportError (.unknownRef "ghost"))))
      check "R04 unknown channel recorded"
        ((entries[2]?).map (fun (e : CheckEntry TestPayload TestErr) => e.kind))
        (some (CheckEntryKind.unknownChannel (ProjErr := TestErr)))
      check "R04 projection failed recorded"
        ((entries[3]?).map (fun (e : CheckEntry TestPayload TestErr) => e.kind))
        (some (CheckEntryKind.projectionFailed "projection_boom"))

  -- R05：:probe 阶段豁免静态 digest（projection 恒错、底料漂移仍通过并原样 fold）
  let ws5a ← insertNote ws0 "vocal" "n1" none 0 480 "la"
  let t5 ← unwrapOk "t5" (ws5a.fetchTrack "vocal")
  let pProbe := mkOrdinalPatch "vocal" "probe_pin" "n1" t5.space.version "opaque_engine_base" "dur:96"
  let (ws5b, mintedProbe) ← attachOne ws5a 0 pProbe
  check "R05 probe channel skips projection and passes"
    (runCheck digestFn ws5b baseChannels)
    (.passed [({ node := "n1", port := "probe_pin" }, "dur:96")] [mintedProbe])
  let ws5c ← rewriteNoteInPlace ws5b "vocal" "n1" "li_changed"
  check "R05 probe channel still passes after content drift"
    (runCheck digestFn ws5c baseChannels)
    (.passed [({ node := "n1", port := "probe_pin" }, "dur:96")] [mintedProbe])

  -- R06：:probe 阶段锚点在删除音符后依然死于写时 transport，检查期不再看见死 patch
  let delChanges : SideChanges NoteVal TestPayload :=
    { elements := [("n1", .delete)], spanSnapshot := [("n1", .delete)] }
  let ws6 ← unwrapOk "delete n1"
    (Workspace.applyBatches ws5b ws5b.editVersion [("vocal", [.delete "n1"], delChanges)])
  let t6 ← unwrapOk "t6" (ws6.fetchTrack "vocal")
  check "R06 write-time transport kills probe patch on deleted note"
    (t6.patches.length, t6.deadPatches.length) (0, 1)
  check "R06 post-delete check passes with empty survivors"
    (runCheck digestFn ws6 baseChannels)
    (.passed [] [])

  -- R07：Fanout 多端口扇出 + 同端口后写覆盖前写 + 端口键严格唯一
  let ws7a ← insertNote ws0 "vocal" "n1" none 0 480 "a"
  let ws7b ← insertNote ws7a "vocal" "n2" (some "n1") 480 960 "b"
  let t7 ← unwrapOk "t7" (ws7b.fetchTrack "vocal")
  let pFan := mkOrdinalPatch "vocal" "fanout" "n1" t7.space.version "a" "first"
  let pOver := mkOrdinalPatch "vocal" "lyric" "n2" t7.space.version "b" "second"
  let (ws7c, mFan) ← attachOne ws7b 0 pFan
  let (ws7d, mOver) ← attachOne ws7c 1 pOver
  let r07 : TestVerdict := runCheck digestFn ws7d baseChannels
  match r07 with
  | .failed e => throw (IO.Error.userError s!"R07 unexpected fail: {repr e}")
  | .passed inter surv =>
      check "R07 survivors count" surv.length 2
      check "R07 survivors preserved" surv [mFan, mOver]
      check "R07 later write overrides shared synth/lyric port"
        (lookupAssoc inter { node := "synth", port := "lyric" })
        (some "second")
      check "R07 fanout secondary port preserved"
        (lookupAssoc inter { node := "synth", port := "energy" })
        (some "energy:first")
      check "R07 folded port keys are unique"
        (uniqueKeysBool (inter.map Prod.fst)) true

  -- R08：写时 applyBatches（增新音符、不改 n1）后，检查期 transport 幂等且静态裁决通过
  let ws8a ← insertNote ws0 "vocal" "n1" none 0 480 "ra"
  let t8a ← unwrapOk "t8a" (ws8a.fetchTrack "vocal")
  let p8 := mkOrdinalPatch "vocal" "pitch" "n1" t8a.space.version "ra" "midi:60"
  let (ws8b, _) ← attachOne ws8a 0 p8
  -- 追加邻近音符 n2，触发写时 transport 把 p8 的 atVersion 推进到最新版本
  let ws8c ← insertNote ws8b "vocal" "n2" (some "n1") 480 960 "ru"
  let t8c ← unwrapOk "t8c" (ws8c.fetchTrack "vocal")
  let tr8 := transportAll (ProjErr := TestErr) ws8c
  check "R08 write-time transport aligns patch version"
    (t8c.patches.map (fun (p : TestPatch) =>
      match p.anchor with
      | .ordinal o => o.atVersion
      | .relative r => r.atVersion
      | .metric m => m.atVersion))
    [t8c.space.version]
  check "R08 check-time transport is zero-dead and idempotent"
    tr8 (t8c.patches, [])
  check "R08 runCheck passes and binds per-note pitch port"
    (runCheck digestFn ws8c baseChannels)
    (.passed [({ node := "n1", port := "pitch" }, "midi:60")] t8c.patches)

  -- R09：多轨（globals + vocal1 + vocal2）顺序遍历与端到端守恒
  let ws9a ← unwrapOk "add vocal2" (Workspace.addTrack ws0 (mkVocalTrack "vocal2"))
  let ws9b ← insertNote ws9a "vocal" "n1" none 0 480 "v1"
  let ws9c ← insertNote ws9b "vocal2" "m1" none 0 480 "v2"
  let tv1 ← unwrapOk "tv1" (ws9c.fetchTrack "vocal")
  let tv2 ← unwrapOk "tv2" (ws9c.fetchTrack "vocal2")
  let pv1 := mkOrdinalPatch "vocal" "pitch" "n1" tv1.space.version "v1" "p_v1"
  let pv2 := mkOrdinalPatch "vocal2" "pitch" "m1" tv2.space.version "v2" "p_v2"
  let (ws9d, mv1) ← attachOne ws9c 0 pv1
  let (ws9e, mv2) ← attachOne ws9d 1 pv2
  check "R09 totalPatches across tracks" (totalPatches ws9e) 2
  check "R09 multi-track check passes with per-note ports"
    (runCheck digestFn ws9e baseChannels)
    (.passed
      [ ({ node := "n1", port := "pitch" }, "p_v1")
      , ({ node := "m1", port := "pitch" }, "p_v2") ]
      [mv1, mv2])

  IO.println "All 22 NeumeCore Resolve checks passed."

end NeumeCore.ResolveChecks
