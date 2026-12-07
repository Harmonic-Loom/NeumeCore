import NeumeCore.Editing.WarpProvider

open NeumeCore

set_option autoImplicit false

namespace NeumeCore.WarpProviderChecks

private abbrev TestId := String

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

private def tickMetric (start stop : Coord) (atVersion : Version) : Anchor.Metric CoordDomain :=
  { coord := .tick, start := start, stop := stop, atVersion := atVersion }

private def frameMetric (start stop : Coord) (atVersion : Version) : Anchor.Metric CoordDomain :=
  { coord := .frame, start := start, stop := stop, atVersion := atVersion }

private def q (num den : Int) : Coord := Rat.divInt num den

def run : IO Unit := do
  let spans1 : TrackSpans TestId :=
    [(1, [("n1", (0, 480))])]
  let wp1 := WarpProvider.tick spans1

  -- 结构性操作与空批次返回 identity
  checkExcept "WP01 empty ops returns identity"
    (wp1 .tick (2, [])) (.ok .identity)
  checkExcept "WP02 insert returns identity"
    (wp1 .tick (2, [.insert "n2" (some "n1")])) (.ok .identity)
  checkExcept "WP03 move returns identity"
    (wp1 .tick (2, [.move "n1" none])) (.ok .identity)
  checkExcept "WP04 split returns identity"
    (wp1 .tick (2, [.split "n1" ["n1", "n2"]])) (.ok .identity)
  checkExcept "WP05 merge returns identity"
    (wp1 .tick (2, [.merge ["n1", "n2"] "n1"])) (.ok .identity)

  -- Retime 分段：周围保持恒等，自身区间线性映射
  let spansShrink : TrackSpans TestId :=
    [(1, [("n1", (480, 960))]), (2, [("n1", (480, 720))])]
  let wpShrink := WarpProvider.tick spansShrink
  match wpShrink .tick (2, [.retime "n1" (480, 960) (480, 720)]) with
  | .error e => throw (IO.Error.userError s!"WP06 failed: {repr e}")
  | .ok w =>
      check "WP06a shrink leaves prefix identity" (Warp.evalAt w 100) (some 100)
      check "WP06b shrink maps interior linearly" (Warp.evalAt w 700) (some 590)
      checkExcept "WP06c shrink maps interval" (Warp.mapInterval w 480 960)
        (.ok (.ok ((480 : Coord), 720)))

  -- 拖动批次 (Move + Retime)：只消费 Retime，空出/越过区不覆盖
  let wpDrag := WarpProvider.tick [(1, [("n1", (0, 480))]), (2, [("n1", (100, 580))])]
  match wpDrag .tick (2, [.move "n1" (some "n2"), .retime "n1" (0, 480) (100, 580)]) with
  | .error e => throw (IO.Error.userError s!"WP07 failed: {repr e}")
  | .ok w =>
      checkExcept "WP07a drag maps note span" (Warp.mapInterval w 0 480)
        (.ok (.ok ((100 : Coord), 580)))
      check "WP07b drag leaves vacated overrun undefined"
        (Warp.evalAt w 500) none

  -- 拖动遇到后续远端区间时，恒等段从水线 580 处截断恢复
  let wpDragResume := WarpProvider.tick [(1, [("n1", (0, 480)), ("n2", (600, 700))])]
  match wpDragResume .tick (2, [.retime "n1" (0, 480) (100, 580)]) with
  | .error e => throw (IO.Error.userError s!"WP07c failed: {repr e}")
  | .ok w =>
      check "WP07c drag watermark truncates vacated identity tail"
        (Warp.evalAt w 500) none
      check "WP07d drag resumes identity at watermark 580"
        (Warp.evalAt w 600) (some 600)

  -- 零长度目标 Retime 形成空洞，不生成退化段
  match wp1 .tick (2, [.retime "n1" (0, 480) (200, 200)]) with
  | .error e => throw (IO.Error.userError s!"WP08 failed: {repr e}")
  | .ok w =>
      check "WP08 zero-length target is hole" (Warp.evalAt w 100) none

  -- 重叠的旧定义域折叠为单个空洞；接触边界保持独立
  let wpOverlap := WarpProvider.tick [(1, [("n1", (0, 480)), ("n2", (240, 720))])]
  match wpOverlap .tick (2, [.retime "n1" (0, 480) (0, 240), .retime "n2" (240, 720) (480, 960)]) with
  | .error e => throw (IO.Error.userError s!"WP09 failed: {repr e}")
  | .ok w =>
      check "WP09a overlapping old domains collapse to hole" (Warp.evalAt w 300) none
      checkExcept "WP09b collapsed hole is undefined" (Warp.mapInterval w 0 240) (.ok .undefined)
      check "WP09c tail above watermark stays identity" (Warp.evalAt w 800) (some 800)

  -- 相同分段意图在批内自动去重
  let wpDup := WarpProvider.tick [(1, [("n1", (0, 480)), ("n2", (0, 480))])]
  match wpDup .tick (2, [.retime "n1" (0, 480) (0, 240), .retime "n2" (0, 480) (0, 240)]) with
  | .error e => throw (IO.Error.userError s!"WP10 failed: {repr e}")
  | .ok w =>
      check "WP10a identical intents dedup eval" (Warp.evalAt w 120) (some 60)
      checkExcept "WP10b identical intents dedup interval" (Warp.mapInterval w 0 480)
        (.ok (.ok ((0 : Coord), 240)))

  -- 非单调像碰撞：先占像区者保留，后碰撞的 Retime 段被丢弃为空洞，后续恒等段在水线处截断恢复
  let wpCollide := WarpProvider.tick [(1, [("n1", (0, 100)), ("n2", (200, 300)), ("n3", (300, 400))])]
  match wpCollide .tick (2, [.retime "n1" (0, 100) (0, 350), .retime "n2" (200, 300) (150, 250)]) with
  | .error e => throw (IO.Error.userError s!"WP11 failed: {repr e}")
  | .ok w =>
      checkExcept "WP11a earlier segment keeps image" (Warp.mapInterval w 0 100)
        (.ok (.ok ((0 : Coord), 350)))
      check "WP11b colliding gap is dropped under watermark" (Warp.evalAt w 150) none
      check "WP11c colliding later retime drops to hole" (Warp.evalAt w 250) none
      check "WP11d identity below watermark stays undefined" (Warp.evalAt w 320) none
      check "WP11e identity resumes at watermark 350" (Warp.evalAt w 380) (some 380)

  -- Delete 空洞：读取批次前快照、稀疏快照以及缺失 ID
  let wpDel := WarpProvider.tick [(1, [("n1", (480, 960))])]
  match wpDel .tick (2, [.delete "n1"]) with
  | .error e => throw (IO.Error.userError s!"WP12 failed: {repr e}")
  | .ok w =>
      check "WP12a deleted span is undefined" (Warp.evalAt w 700) none
      check "WP12b prefix stays identity" (Warp.evalAt w 100) (some 100)
      checkExcept "WP12c partial coverage clips" (Warp.mapInterval w 240 700)
        (.ok (.clip [((240 : Coord), 480)] [((480 : Coord), 700)]))

  checkExcept "WP13 delete missing id returns identity"
    (wp1 .tick (2, [.delete "ghost"])) (.ok .identity)

  -- v2 retimed n1, v3 deletes it -> hole must use v2's span
  let wpPreBatch := WarpProvider.tick [(1, [("n1", (0, 480))]), (2, [("n1", (100, 580))])]
  match wpPreBatch .tick (3, [.delete "n1"]) with
  | .error e => throw (IO.Error.userError s!"WP14 failed: {repr e}")
  | .ok w =>
      check "WP14a delete uses pre-batch snapshot v2" (Warp.evalAt w 300) none
      check "WP14b region vacated before v2 stays identity" (Warp.evalAt w 50) (some 50)

  -- 稀疏快照（v2 为 Move-only 无快照，v3 Delete 回退到 v1）
  let wpSparse := WarpProvider.tick [(1, [("n1", (0, 480)), ("n2", (480, 960))])]
  match wpSparse .tick (3, [.delete "n1"]) with
  | .error e => throw (IO.Error.userError s!"WP15 failed: {repr e}")
  | .ok w =>
      check "WP15a sparse snapshot finds v1 for n1" (Warp.evalAt w 100) none
      check "WP15b sparse snapshot preserves n2" (Warp.evalAt w 600) (some 600)

  -- domain 边界扩展覆盖远端存活 Metric 锚
  let wpBound := WarpProvider.tick [(1, [("n1", (0, 480))])] [tickMetric 4800 5000 1]
  match wpBound .tick (2, [.retime "n1" (0, 480) (0, 240)]) with
  | .error e => throw (IO.Error.userError s!"WP16 failed: {repr e}")
  | .ok w =>
      checkExcept "WP16 domain extends to live metric anchor"
        (Warp.mapInterval w 4800 5000) (.ok (.ok ((4800 : Coord), 5000)))

  -- forCoord / supportedCoords 分派与缺省 tempo 拒绝
  check "WP17 supportedCoords order" WarpProvider.supportedCoords [.frame, .tick]
  let wpTickDispatch := WarpProvider.forCoord .tick spans1
  checkExcept "WP18 tick-domain forCoord rejects frame without tempo context"
    (wpTickDispatch .frame (2, [.retime "n1" (0, 480) (0, 240)]))
    (.error .warpProviderRequired)
  let wpFrameDispatch := WarpProvider.forCoord .frame [(1, [("c1", (0, 100))]), (2, [("c1", (50, 150))])]
  match wpFrameDispatch .frame (2, [.retime "c1" (0, 100) (50, 150)]) with
  | .error e => throw (IO.Error.userError s!"WP19 failed: {repr e}")
  | .ok w =>
      check "WP19 native frame forCoord maps linearly" (Warp.evalAt w 60) (some 110)

  -- 与 Transport.transport 端到端串联：Retime + Delete 沿着日志折叠并裁剪 Metric 锚
  let space0 ← match Space.new (Id := TestId) ["n1", "n2"] with
    | .ok s => pure s
    | .error e => throw (IO.Error.userError s!"WP20 genesis failed: {repr e}")
  let space1 ← match Space.applyOp space0 (.retime "n1" (0, 480) (0, 240)) with
    | .ok s => pure s
    | .error e => throw (IO.Error.userError s!"WP20 step1 failed: {repr e}")
  let space2 ← match Space.applyOp space1 (.delete "n2") with
    | .ok s => pure s
    | .error e => throw (IO.Error.userError s!"WP20 step2 failed: {repr e}")
  let e2eSpans : TrackSpans TestId :=
    [(0, [("n1", (0, 480)), ("n2", (480, 960))]), (1, [("n1", (0, 240)), ("n2", (480, 960))])]
  let e2eAnchor : Anchor TestId CoordDomain := .metric (tickMetric 0 720 0)
  let e2eProvider := WarpProvider.forCoord .tick e2eSpans [tickMetric 0 720 0]
  checkExcept "WP20 end-to-end transport over WarpProvider"
    (Transport.transport e2eAnchor space2 e2eProvider)
    (.ok (.clip [tickMetric 0 240 2] [((480 : Coord), 720)]))

  -- B2：frame_over_tick (W_frame = T_new ∘ W_tick ∘ T_old⁻¹) 与 tempo_shift
  let baseCtx : WarpProvider.FrameContext := {
    tempoPairAt := fun _ => some ([(0, 120000)], [(0, 120000)])
    frameRate := 100
    tpqn := 480
  }
  let missingCtx : WarpProvider.FrameContext := { baseCtx with tempoPairAt := fun _ => none }
  let wpMissing := WarpProvider.frameOverTick spans1 [] missingCtx
  checkExcept "FT01 empty batch is identity without needing tempo"
    (wpMissing .frame (2, [])) (.ok .identity)
  checkExcept "FT02 missing tempo steps returns construction error"
    (wpMissing .frame (2, [.retime "n1" (0, 480) (0, 240)]))
    (.error (.constructionFailed .missingTempoEvents))

  let badStartCtx : WarpProvider.FrameContext :=
    { baseCtx with tempoPairAt := fun _ => some ([(480, 120000)], [(480, 120000)]) }
  checkExcept "FT03 tempo not starting at tick 0 is rejected"
    (WarpProvider.frameOverTick spans1 [] badStartCtx .frame (2, [.retime "n1" (0, 480) (0, 240)]))
    (.error (.constructionFailed .invalidTempoSteps))

  let nonPosRateCtx : WarpProvider.FrameContext := { baseCtx with frameRate := 0 }
  checkExcept "FT04 non-positive frameRate is rejected"
    (WarpProvider.frameOverTick spans1 [] nonPosRateCtx .frame (2, [.retime "n1" (0, 480) (0, 240)]))
    (.error (.constructionFailed .invalidFrameRate))

  -- 120 bpm, tpqn 480, 100 fps -> 480 ticks = 50 frames -> retime 240 ticks = 25 frames
  let ftSpans : TrackSpans TestId := [(1, [("n1", (0, 480))]), (2, [("n1", (0, 240))])]
  let wpFt1 := WarpProvider.forCoord .tick ftSpans [frameMetric 0 50 1] (some baseCtx)
  match wpFt1 .frame (2, [.retime "n1" (0, 480) (0, 240)]) with
  | .error e => throw (IO.Error.userError s!"FT05 failed: {repr e}")
  | .ok w =>
      checkExcept "FT05 frame anchor rides tick warp through tempo"
        (Warp.mapInterval w 0 50) (.ok (.ok ((0 : Coord), 25)))

  -- 多段 tempo 阶梯：[0,480) at 120 bpm (5/48 f/t), [480,∞) at 60 bpm (5/24 f/t)
  let twoSteps : List WarpProvider.TempoStep := [(0, 120000), (480, 60000)]
  let multiCtx : WarpProvider.FrameContext := {
    tempoPairAt := fun _ => some (twoSteps, twoSteps)
    frameRate := 100
    tpqn := 480
  }
  let wpFtMulti := WarpProvider.frameOverTick ftSpans [frameMetric 50 100 1] multiCtx
  match wpFtMulti .frame (2, [.retime "n1" (0, 480) (0, 240)]) with
  | .error e => throw (IO.Error.userError s!"FT06 failed: {repr e}")
  | .ok w =>
      checkExcept "FT06a multi-step left interval compresses"
        (Warp.mapInterval w 0 50) (.ok (.ok ((0 : Coord), 25)))
      checkExcept "FT06b multi-step right interval at jump uses arriving piece"
        (Warp.mapInterval w 50 100) (.ok (.ok ((50 : Coord), 100)))
      checkExcept "FT06c multi-step straddling interval exact rational"
        (Warp.mapInterval w 25 75) (.ok (.ok (q 25 2, 75)))

  -- 跨版本前后不同 tempo：120 bpm -> 60 bpm，同时音符 retime [0,480] -> [0,240]
  -- 50 frames (120 bpm) = 480 ticks -> 240 ticks -> 50 frames (60 bpm)? 240 * (5/24) = 50!
  let changeCtx : WarpProvider.FrameContext := {
    tempoPairAt := fun _ => some ([(0, 120000)], [(0, 60000)])
    frameRate := 100
    tpqn := 480
  }
  match WarpProvider.frameOverTick ftSpans [frameMetric 0 50 1] changeCtx .frame
      (2, [.retime "n1" (0, 480) (0, 240)]) with
  | .error e => throw (IO.Error.userError s!"FT07 failed: {repr e}")
  | .ok w =>
      checkExcept "FT07 tempo change 120->60 cancels 2x note shrink"
        (Warp.mapInterval w 0 50) (.ok (.ok ((0 : Coord), 50)))

  -- tempoShift：纯 tempo 编辑引起的回声映射 T_new ∘ T_old⁻¹
  checkExcept "FT08 equal tempo steps short-circuit to identity"
    (WarpProvider.tempoShift (some [(0, 120000)]) (some [(0, 120000)]) 100 480 [frameMetric 0 50 0])
    (.ok .identity)
  match WarpProvider.tempoShift (some [(0, 120000)]) (some [(0, 60000)]) 100 480 [frameMetric 0 50 0] with
  | .error e => throw (IO.Error.userError s!"FT09 failed: {repr e}")
  | .ok w =>
      checkExcept "FT09 tempoShift 120->60 doubles frame duration"
        (Warp.mapInterval w 0 50) (.ok (.ok ((0 : Coord), 100)))

  -- 分数帧率 30000/1001 fps（NTSC），验证精确有理数不落入浮点
  let ntsc := q 30000 1001
  match WarpProvider.tempoShift (some [(0, 120000)]) (some [(0, 60000)]) ntsc 480 [frameMetric 0 30 0] with
  | .error e => throw (IO.Error.userError s!"FT10 failed: {repr e}")
  | .ok w =>
      checkExcept "FT10 fractional NTSC frameRate stays exact"
        (Warp.mapInterval w 0 30) (.ok (.ok ((0 : Coord), 60)))

  IO.println "All 42 NeumeCore WarpProvider checks passed."

end NeumeCore.WarpProviderChecks
