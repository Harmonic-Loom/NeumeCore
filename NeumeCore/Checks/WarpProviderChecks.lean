import NeumeCore.Checks.Support
import NeumeCore.Editing.WarpProvider

open NeumeCore

set_option autoImplicit false

namespace NeumeCore.WarpProviderChecks

open NeumeCore.CheckSupport

private abbrev TestId := String

private def tickMetric (start stop : Coord) (atVersion : Version) : Anchor.Metric CoordDomain :=
  { coord := .tick, start := start, stop := stop, atVersion := atVersion }

private def frameMetric (start stop : Coord) (atVersion : Version) : Anchor.Metric CoordDomain :=
  { coord := .frame, start := start, stop := stop, atVersion := atVersion }

private def q (num den : Int) : Coord := Rat.divInt num den

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）：`FrameContext.tempoPairAt` 的常量实现。 -/
def fixtures : List String := ["FrameContext.tempoPairAt:const"]

/-- `FrameContext.tempoPairAt` 是函数；向量里以「常量 tempo 对 + fps + tpqn」的纯数据表示。 -/
private abbrev CtxData :=
  Option (List WarpProvider.TempoStep × List WarpProvider.TempoStep) × Coord × Nat

private def ctxOfData (d : CtxData) : WarpProvider.FrameContext :=
  { tempoPairAt := fun _ => d.1, frameRate := d.2.1, tpqn := d.2.2 }

private abbrev TickCall :=
  TrackSpans TestId × List (Anchor.Metric CoordDomain) × CoordDomain × Version ×
    List (Op TestId)

private def tickFn (t : TickCall) : Except WarpProviderError Warp :=
  let (spans, anchors, coord, version, ops) := t
  WarpProvider.tick spans anchors coord (version, ops)

private abbrev FrameOverTickCall :=
  TrackSpans TestId × List (Anchor.Metric CoordDomain) × CtxData × CoordDomain × Version ×
    List (Op TestId)

private def frameOverTickFn (t : FrameOverTickCall) : Except WarpProviderError Warp :=
  let (spans, anchors, ctx, coord, version, ops) := t
  WarpProvider.frameOverTick spans anchors (ctxOfData ctx) coord (version, ops)

private abbrev ForCoordCall :=
  CoordDomain × TrackSpans TestId × List (Anchor.Metric CoordDomain) × Option CtxData ×
    CoordDomain × Version × List (Op TestId)

private def forCoordFn (t : ForCoordCall) : Except WarpProviderError Warp :=
  let (coord, spans, anchors, ctx, reqCoord, version, ops) := t
  let frameCtx := ctx.map ctxOfData
  WarpProvider.forCoord coord spans anchors frameCtx reqCoord (version, ops)

private abbrev TempoShiftCall :=
  Option (List WarpProvider.TempoStep) × Option (List WarpProvider.TempoStep) × Coord × Nat ×
    List (Anchor.Metric CoordDomain)

private def tempoShiftFn (t : TempoShiftCall) : Except WarpConstructionError Warp :=
  let (old, new, fps, tpqn, anchors) := t
  WarpProvider.tempoShift old new fps tpqn anchors

private def evalAtStep (w : Warp) (x : Coord) : IO (Option Coord) :=
  step "NeumeCore.Warp.evalAt" (w, x) (fun (w, x) => Warp.evalAt w x)

private def mapIntervalStep (w : Warp) (start stop : Coord) :
    IO (Except IntervalError Coverage) :=
  step "NeumeCore.Warp.mapInterval" (w, start, stop)
    (fun (w, start, stop) => Warp.mapInterval w start stop)

def run : IO Unit := do
  let spans1 : TrackSpans TestId :=
    [(1, [("n1", (0, 480))])]
  let noAnchors : List (Anchor.Metric CoordDomain) := []

  -- 结构性操作与空批次返回 identity
  vec "WP01 empty ops returns identity" "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, ([] : List (Op TestId)))
    tickFn (.ok .identity)
  vec "WP02 insert returns identity" "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, [.insert "n2" (some "n1")])
    tickFn (.ok .identity)
  vec "WP03 move returns identity" "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, [.move "n1" none])
    tickFn (.ok .identity)
  vec "WP04 split returns identity" "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, [.split "n1" ["n1", "n2"]])
    tickFn (.ok .identity)
  vec "WP05 merge returns identity" "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, [.merge ["n1", "n2"] "n1"])
    tickFn (.ok .identity)

  -- Retime 分段：周围保持恒等，自身区间线性映射
  let spansShrink : TrackSpans TestId :=
    [(1, [("n1", (480, 960))]), (2, [("n1", (480, 720))])]
  let wpShrinkOut ← step "NeumeCore.WarpProvider.tick"
    (spansShrink, noAnchors, CoordDomain.tick, 2,
      [.retime "n1" (480, 960) (480, 720)])
    tickFn
  match wpShrinkOut with
  | .error e => throw (IO.Error.userError s!"WP06 failed: {repr e}")
  | .ok w =>
      let e06a ← evalAtStep w 100
      check "WP06a shrink leaves prefix identity" e06a (some 100)
      let e06b ← evalAtStep w 700
      check "WP06b shrink maps interior linearly" e06b (some 590)
      let m06c ← mapIntervalStep w 480 960
      check "WP06c shrink maps interval" m06c (.ok (.ok ((480 : Coord), 720)))

  -- 拖动批次 (Move + Retime)：只消费 Retime，空出/越过区不覆盖
  let wpDragOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 480))]), (2, [("n1", (100, 580))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 2,
      [.move "n1" (some "n2"), .retime "n1" (0, 480) (100, 580)])
    tickFn
  match wpDragOut with
  | .error e => throw (IO.Error.userError s!"WP07 failed: {repr e}")
  | .ok w =>
      let m07a ← mapIntervalStep w 0 480
      check "WP07a drag maps note span" m07a (.ok (.ok ((100 : Coord), 580)))
      let e07b ← evalAtStep w 500
      check "WP07b drag leaves vacated overrun undefined" e07b none

  -- 拖动遇到后续远端区间时，恒等段从水线 580 处截断恢复
  let wpDragResumeOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 480)), ("n2", (600, 700))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 2, [.retime "n1" (0, 480) (100, 580)])
    tickFn
  match wpDragResumeOut with
  | .error e => throw (IO.Error.userError s!"WP07c failed: {repr e}")
  | .ok w =>
      let e07c ← evalAtStep w 500
      check "WP07c drag watermark truncates vacated identity tail" e07c none
      let e07d ← evalAtStep w 600
      check "WP07d drag resumes identity at watermark 580" e07d (some 600)

  -- 零长度目标 Retime 形成空洞，不生成退化段
  let wp08Out ← step "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, [.retime "n1" (0, 480) (200, 200)])
    tickFn
  match wp08Out with
  | .error e => throw (IO.Error.userError s!"WP08 failed: {repr e}")
  | .ok w =>
      let e08 ← evalAtStep w 100
      check "WP08 zero-length target is hole" e08 none

  -- 重叠的旧定义域折叠为单个空洞；接触边界保持独立
  let wpOverlapOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 480)), ("n2", (240, 720))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 2,
      [.retime "n1" (0, 480) (0, 240), .retime "n2" (240, 720) (480, 960)])
    tickFn
  match wpOverlapOut with
  | .error e => throw (IO.Error.userError s!"WP09 failed: {repr e}")
  | .ok w =>
      let e09a ← evalAtStep w 300
      check "WP09a overlapping old domains collapse to hole" e09a none
      let m09b ← mapIntervalStep w 0 240
      check "WP09b collapsed hole is undefined" m09b (.ok .undefined)
      let e09c ← evalAtStep w 800
      check "WP09c tail above watermark stays identity" e09c (some 800)

  -- 相同分段意图在批内自动去重
  let wpDupOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 480)), ("n2", (0, 480))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 2,
      [.retime "n1" (0, 480) (0, 240), .retime "n2" (0, 480) (0, 240)])
    tickFn
  match wpDupOut with
  | .error e => throw (IO.Error.userError s!"WP10 failed: {repr e}")
  | .ok w =>
      let e10a ← evalAtStep w 120
      check "WP10a identical intents dedup eval" e10a (some 60)
      let m10b ← mapIntervalStep w 0 480
      check "WP10b identical intents dedup interval" m10b (.ok (.ok ((0 : Coord), 240)))

  -- 非单调像碰撞：先占像区者保留，后碰撞的 Retime 段被丢弃为空洞，后续恒等段在水线处截断恢复
  let wpCollideOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 100)), ("n2", (200, 300)), ("n3", (300, 400))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 2,
      [.retime "n1" (0, 100) (0, 350), .retime "n2" (200, 300) (150, 250)])
    tickFn
  match wpCollideOut with
  | .error e => throw (IO.Error.userError s!"WP11 failed: {repr e}")
  | .ok w =>
      let m11a ← mapIntervalStep w 0 100
      check "WP11a earlier segment keeps image" m11a (.ok (.ok ((0 : Coord), 350)))
      let e11b ← evalAtStep w 150
      check "WP11b colliding gap is dropped under watermark" e11b none
      let e11c ← evalAtStep w 250
      check "WP11c colliding later retime drops to hole" e11c none
      let e11d ← evalAtStep w 320
      check "WP11d identity below watermark stays undefined" e11d none
      let e11e ← evalAtStep w 380
      check "WP11e identity resumes at watermark 350" e11e (some 380)

  -- Delete 空洞：读取批次前快照、稀疏快照以及缺失 ID
  let wpDelOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (480, 960))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 2, [.delete "n1"])
    tickFn
  match wpDelOut with
  | .error e => throw (IO.Error.userError s!"WP12 failed: {repr e}")
  | .ok w =>
      let e12a ← evalAtStep w 700
      check "WP12a deleted span is undefined" e12a none
      let e12b ← evalAtStep w 100
      check "WP12b prefix stays identity" e12b (some 100)
      let m12c ← mapIntervalStep w 240 700
      check "WP12c partial coverage clips" m12c
        (.ok (.clip [((240 : Coord), 480)] [((480 : Coord), 700)]))

  vec "WP13 delete missing id returns identity" "NeumeCore.WarpProvider.tick"
    (spans1, noAnchors, CoordDomain.tick, 2, [.delete "ghost"])
    tickFn (.ok .identity)

  -- v2 retimed n1, v3 deletes it -> hole must use v2's span
  let wpPreBatchOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 480))]), (2, [("n1", (100, 580))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 3, [.delete "n1"])
    tickFn
  match wpPreBatchOut with
  | .error e => throw (IO.Error.userError s!"WP14 failed: {repr e}")
  | .ok w =>
      let e14a ← evalAtStep w 300
      check "WP14a delete uses pre-batch snapshot v2" e14a none
      let e14b ← evalAtStep w 50
      check "WP14b region vacated before v2 stays identity" e14b (some 50)

  -- 稀疏快照（v2 为 Move-only 无快照，v3 Delete 回退到 v1）
  let wpSparseOut ← step "NeumeCore.WarpProvider.tick"
    (([(1, [("n1", (0, 480)), ("n2", (480, 960))])] : TrackSpans TestId),
      noAnchors, CoordDomain.tick, 3, [.delete "n1"])
    tickFn
  match wpSparseOut with
  | .error e => throw (IO.Error.userError s!"WP15 failed: {repr e}")
  | .ok w =>
      let e15a ← evalAtStep w 100
      check "WP15a sparse snapshot finds v1 for n1" e15a none
      let e15b ← evalAtStep w 600
      check "WP15b sparse snapshot preserves n2" e15b (some 600)

  -- domain 边界扩展覆盖远端存活 Metric 锚
  let wpBoundOut ← step "NeumeCore.WarpProvider.tick"
    (spans1, [tickMetric 4800 5000 1], CoordDomain.tick, 2,
      [.retime "n1" (0, 480) (0, 240)])
    tickFn
  match wpBoundOut with
  | .error e => throw (IO.Error.userError s!"WP16 failed: {repr e}")
  | .ok w =>
      let m16 ← mapIntervalStep w 4800 5000
      check "WP16 domain extends to live metric anchor" m16
        (.ok (.ok ((4800 : Coord), 5000)))

  -- forCoord / supportedCoords 分派与缺省 tempo 拒绝
  vec "WP17 supportedCoords order" "NeumeCore.WarpProvider.supportedCoords" ()
    (fun (_ : Unit) => WarpProvider.supportedCoords) [.frame, .tick]
  vec "WP18 tick-domain forCoord rejects frame without tempo context"
    "NeumeCore.WarpProvider.forCoord"
    (CoordDomain.tick, spans1, noAnchors, (none : Option CtxData), CoordDomain.frame, 2,
      [.retime "n1" (0, 480) (0, 240)])
    forCoordFn (.error .warpProviderRequired)
  let wpFrameDispatchOut ← step "NeumeCore.WarpProvider.forCoord"
    (CoordDomain.frame,
      ([(1, [("c1", (0, 100))]), (2, [("c1", (50, 150))])] : TrackSpans TestId),
      noAnchors, (none : Option CtxData), CoordDomain.frame, 2,
      [.retime "c1" (0, 100) (50, 150)])
    forCoordFn
  match wpFrameDispatchOut with
  | .error e => throw (IO.Error.userError s!"WP19 failed: {repr e}")
  | .ok w =>
      let e19 ← evalAtStep w 60
      check "WP19 native frame forCoord maps linearly" e19 (some 110)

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
  let e2eAnchors : List (Anchor.Metric CoordDomain) := [tickMetric 0 720 0]
  vec "WP20 end-to-end transport over WarpProvider" "NeumeCore.Transport.transport"
    (e2eAnchor, space2, e2eSpans, e2eAnchors)
    (fun (anchor, space, spans, anchors) =>
      Transport.transport anchor space (WarpProvider.forCoord .tick spans anchors))
    (.ok (.clip [tickMetric 0 240 2] [((480 : Coord), 720)]))

  -- B2：frame_over_tick (W_frame = T_new ∘ W_tick ∘ T_old⁻¹) 与 tempo_shift
  let baseCtxData : CtxData :=
    (some ([(0, 120000)], [(0, 120000)]), (100 : Coord), 480)
  let missingCtxData : CtxData := (none, (100 : Coord), 480)
  vec "FT01 empty batch is identity without needing tempo"
    "NeumeCore.WarpProvider.frameOverTick"
    (spans1, noAnchors, missingCtxData, CoordDomain.frame, 2, ([] : List (Op TestId)))
    frameOverTickFn (.ok .identity)
  vec "FT02 missing tempo steps returns construction error"
    "NeumeCore.WarpProvider.frameOverTick"
    (spans1, noAnchors, missingCtxData, CoordDomain.frame, 2,
      [.retime "n1" (0, 480) (0, 240)])
    frameOverTickFn (.error (.constructionFailed .missingTempoEvents))

  let badStartCtxData : CtxData :=
    (some ([(480, 120000)], [(480, 120000)]), (100 : Coord), 480)
  vec "FT03 tempo not starting at tick 0 is rejected"
    "NeumeCore.WarpProvider.frameOverTick"
    (spans1, noAnchors, badStartCtxData, CoordDomain.frame, 2,
      [.retime "n1" (0, 480) (0, 240)])
    frameOverTickFn (.error (.constructionFailed .invalidTempoSteps))

  let nonPosRateCtxData : CtxData :=
    (some ([(0, 120000)], [(0, 120000)]), (0 : Coord), 480)
  vec "FT04 non-positive frameRate is rejected"
    "NeumeCore.WarpProvider.frameOverTick"
    (spans1, noAnchors, nonPosRateCtxData, CoordDomain.frame, 2,
      [.retime "n1" (0, 480) (0, 240)])
    frameOverTickFn (.error (.constructionFailed .invalidFrameRate))

  -- 120 bpm, tpqn 480, 100 fps -> 480 ticks = 50 frames -> retime 240 ticks = 25 frames
  let ftSpans : TrackSpans TestId := [(1, [("n1", (0, 480))]), (2, [("n1", (0, 240))])]
  let wpFt1Out ← step "NeumeCore.WarpProvider.forCoord"
    (CoordDomain.tick, ftSpans, [frameMetric 0 50 1], some baseCtxData,
      CoordDomain.frame, 2, [.retime "n1" (0, 480) (0, 240)])
    forCoordFn
  match wpFt1Out with
  | .error e => throw (IO.Error.userError s!"FT05 failed: {repr e}")
  | .ok w =>
      let m05 ← mapIntervalStep w 0 50
      check "FT05 frame anchor rides tick warp through tempo" m05
        (.ok (.ok ((0 : Coord), 25)))

  -- 多段 tempo 阶梯：[0,480) at 120 bpm (5/48 f/t), [480,∞) at 60 bpm (5/24 f/t)
  let twoSteps : List WarpProvider.TempoStep := [(0, 120000), (480, 60000)]
  let multiCtxData : CtxData := (some (twoSteps, twoSteps), (100 : Coord), 480)
  let wpFtMultiOut ← step "NeumeCore.WarpProvider.frameOverTick"
    (ftSpans, [frameMetric 50 100 1], multiCtxData, CoordDomain.frame, 2,
      [.retime "n1" (0, 480) (0, 240)])
    frameOverTickFn
  match wpFtMultiOut with
  | .error e => throw (IO.Error.userError s!"FT06 failed: {repr e}")
  | .ok w =>
      let m06a ← mapIntervalStep w 0 50
      check "FT06a multi-step left interval compresses" m06a
        (.ok (.ok ((0 : Coord), 25)))
      let m06b ← mapIntervalStep w 50 100
      check "FT06b multi-step right interval at jump uses arriving piece" m06b
        (.ok (.ok ((50 : Coord), 100)))
      let m06c ← mapIntervalStep w 25 75
      check "FT06c multi-step straddling interval exact rational" m06c
        (.ok (.ok (q 25 2, 75)))

  -- 跨版本前后不同 tempo：120 bpm -> 60 bpm，同时音符 retime [0,480] -> [0,240]
  -- 50 frames (120 bpm) = 480 ticks -> 240 ticks -> 50 frames (60 bpm)? 240 * (5/24) = 50!
  let changeCtxData : CtxData :=
    (some ([(0, 120000)], [(0, 60000)]), (100 : Coord), 480)
  let ftChangeOut ← step "NeumeCore.WarpProvider.frameOverTick"
    (ftSpans, [frameMetric 0 50 1], changeCtxData, CoordDomain.frame, 2,
      [.retime "n1" (0, 480) (0, 240)])
    frameOverTickFn
  match ftChangeOut with
  | .error e => throw (IO.Error.userError s!"FT07 failed: {repr e}")
  | .ok w =>
      let m07 ← mapIntervalStep w 0 50
      check "FT07 tempo change 120->60 cancels 2x note shrink" m07
        (.ok (.ok ((0 : Coord), 50)))

  -- tempoShift：纯 tempo 编辑引起的回声映射 T_new ∘ T_old⁻¹
  vec "FT08 equal tempo steps short-circuit to identity"
    "NeumeCore.WarpProvider.tempoShift"
    (some [(0, 120000)], some [(0, 120000)], (100 : Coord), 480, [frameMetric 0 50 0])
    tempoShiftFn (.ok .identity)
  let ft09Out ← step "NeumeCore.WarpProvider.tempoShift"
    (some [(0, 120000)], some [(0, 60000)], (100 : Coord), 480, [frameMetric 0 50 0])
    tempoShiftFn
  match ft09Out with
  | .error e => throw (IO.Error.userError s!"FT09 failed: {repr e}")
  | .ok w =>
      let m09 ← mapIntervalStep w 0 50
      check "FT09 tempoShift 120->60 doubles frame duration" m09
        (.ok (.ok ((0 : Coord), 100)))

  -- 分数帧率 30000/1001 fps（NTSC），验证精确有理数不落入浮点
  let ntsc := q 30000 1001
  let ft10Out ← step "NeumeCore.WarpProvider.tempoShift"
    (some [(0, 120000)], some [(0, 60000)], ntsc, 480, [frameMetric 0 30 0])
    tempoShiftFn
  match ft10Out with
  | .error e => throw (IO.Error.userError s!"FT10 failed: {repr e}")
  | .ok w =>
      let m10 ← mapIntervalStep w 0 30
      check "FT10 fractional NTSC frameRate stays exact" m10
        (.ok (.ok ((0 : Coord), 60)))

  IO.println s!"All {← suiteCount} NeumeCore WarpProvider checks passed."

end NeumeCore.WarpProviderChecks
