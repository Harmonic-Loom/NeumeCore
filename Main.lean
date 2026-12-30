import NeumeCore.Checks.Support
import NeumeCore
import NeumeCore.Checks.TemporalChecks
import NeumeCore.Checks.WarpProviderChecks
import NeumeCore.Checks.HistoryChecks
import NeumeCore.Checks.WorkspaceChecks
import NeumeCore.Checks.ResolveChecks
import NeumeCore.Checks.SyllableChecks
import NeumeCore.Checks.PhonologyRefChecks
import NeumeCore.Checks.PitchChecks
import NeumeCore.Checks.PinChecks
import NeumeCore.Checks.PinLifecycleChecks
import NeumeCore.Checks.PinTransferChecks
import NeumeCore.Checks.CurveChannelChecks
import NeumeCore.Checks.PinBindingChecks
import NeumeCore.Checks.AnchorChecks
import NeumeCore.Checks.GenerationGraphChecks
import NeumeCore.Checks.GridAnchorChecks
import NeumeCore.Checks.OutputChecks
import NeumeCore.Checks.WindowingChecks
import NeumeCore.Checks.RuntimeSpecChecks
import NeumeCore.Checks.GesturesChecks
import NeumeCore.Checks.GenericChecks

open NeumeCore.CheckSupport
open NeumeCore

-- 仅用于测试：调用处均使用已知非零分母，直接构造 Rat，避免逐处解包 Except。
private def q (num den : Int) : Coord := Rat.divInt num den

private def piece (oldStart oldStop newStart newStop : Int) : Piece :=
  { oldStart := (oldStart : Rat)
    oldStop := (oldStop : Rat)
    newStart := (newStart : Rat)
    newStop := (newStop : Rat) }

private def warpA := Warp.pieces [piece 0 2 0 4]
private def warpB := Warp.pieces [piece 2 6 10 18]
private def warpJ := Warp.pieces [piece 0 1 0 2, piece 1 3 5 7]
private def warpG := Warp.pieces [piece 0 1 10 11, piece 2 3 20 21]
private def warpT0 := Warp.pieces [piece 0 1 0 1]
private def warpU := Warp.pieces [piece 1 2 10 20]

/-- 基础坐标与 Warp 检查。 -/
def runCoordWarp : IO Unit := do
  -- Coord：规范值与精确算术。
  vec "C01 positive denominator" "Rat.divInt" ((6, -8) : Int × Int)
    (fun (n, d) => Rat.divInt n d) (q (-3) 4)
  vec "C02 canonical zero" "Rat.divInt" ((0, -7) : Int × Int)
    (fun (n, d) => Rat.divInt n d) (q 0 1)
  vec "C03 negative denominator" "Rat.divInt" ((4, -6) : Int × Int)
    (fun (n, d) => Rat.divInt n d) (q (-2) 3)
  vec "C04 zero denominator rejected" "NeumeCore.Coord.ofFraction" ((1, 0) : Int × Int)
    (fun (n, d) => Coord.ofFraction n d) (.error .zeroDenominator)
  vec "C05 checked fraction normalizes" "NeumeCore.Coord.ofFraction" ((6, -8) : Int × Int)
    (fun (n, d) => Coord.ofFraction n d) (.ok (q (-3) 4))
  vec "C08 exact addition" "Rat.add" (q 1 6, q 1 3) (fun (a, b) => a + b) (q 1 2)
  vec "C09 exact multiplication" "Rat.mul" (q 2 3, q 9 4) (fun (a, b) => a * b) (q 3 2)
  vec "C10 exact division" "Rat.div" (q 2 3, q (-4) 5) (fun (a, b) => a / b) (q (-5) 6)
  vec "C12 integer wire form" "NeumeCore.Coord.wire" (q (-4) 1) Coord.wire "-4"
  vec "C13 fraction wire form" "NeumeCore.Coord.wire" (q 6 (-8)) Coord.wire "-3/4"

  -- evalAt：偏映射、共享端点首段获胜。
  vec "A01 identity" "NeumeCore.Warp.evalAt" ((Warp.identity, q 2 (-4)) : Warp × Coord)
    (fun (w, x) => Warp.evalAt w x) (some (q (-1) 2))
  vec "A02 shared endpoint uses first piece" "NeumeCore.Warp.evalAt" ((warpJ, 1) : Warp × Coord)
    (fun (w, x) => Warp.evalAt w x) (some 2)
  vec "A03 second piece interpolation" "NeumeCore.Warp.evalAt" (warpJ, q 3 2)
    (fun (w, x) => Warp.evalAt w x) (some (q 11 2))
  vec "A04 first piece interpolation" "NeumeCore.Warp.evalAt" (warpJ, q 1 3)
    (fun (w, x) => Warp.evalAt w x) (some (q 2 3))
  vec "A05 deleted region" "NeumeCore.Warp.evalAt" (warpG, q 3 2)
    (fun (w, x) => Warp.evalAt w x) none
  vec "A06 outside all pieces" "NeumeCore.Warp.evalAt" ((warpJ, 4) : Warp × Coord)
    (fun (w, x) => Warp.evalAt w x) none

  -- compose：第二参数先作用，严格交集丢弃孤立相切点。
  vec "K01 partial composition" "NeumeCore.Warp.compose" (warpB, warpA)
    (fun (outer, inner) => Warp.compose outer inner)
    (.pieces [piece 1 2 10 14])
  let composedBA ← step "NeumeCore.Warp.compose" (warpB, warpA)
    (fun (outer, inner) => Warp.compose outer inner)
  let composedEval ← step "NeumeCore.Warp.evalAt" (composedBA, q 3 2)
    (fun (w, x) => Warp.evalAt w x)
  check "K02 composed evaluation" composedEval (some 12)
  vec "K03 reverse composition is empty" "NeumeCore.Warp.compose" (warpA, warpB)
    (fun (outer, inner) => Warp.compose outer inner) (.pieces [])
  vec "K04 zero-length tangent is dropped" "NeumeCore.Warp.compose" (warpU, warpT0)
    (fun (outer, inner) => Warp.compose outer inner) (.pieces [])
  let tangent ← step "NeumeCore.Warp.compose" (warpU, warpT0)
    (fun (outer, inner) => Warp.compose outer inner)
  let tangentEval ← step "NeumeCore.Warp.evalAt" ((tangent, 1) : Warp × Coord)
    (fun (w, x) => Warp.evalAt w x)
  check "K05 tangent point stays undefined" tangentEval none
  vec "K06 left identity" "NeumeCore.Warp.compose" ((Warp.identity, warpJ) : Warp × Warp)
    (fun (outer, inner) => Warp.compose outer inner) warpJ
  vec "K07 right identity" "NeumeCore.Warp.compose" ((warpJ, Warp.identity) : Warp × Warp)
    (fun (outer, inner) => Warp.compose outer inner) warpJ

  -- invert：只交换已有定义域和像，不填补空隙。
  vec "V01 inversion" "NeumeCore.Warp.invert" warpJ Warp.invert
    (.pieces [piece 0 2 0 1, piece 5 7 1 3])
  let inverted ← step "NeumeCore.Warp.invert" warpJ Warp.invert
  let invertedEval ← step "NeumeCore.Warp.evalAt" (inverted, q 3 2)
    (fun (w, x) => Warp.evalAt w x)
  check "V02 inverse interpolation" invertedEval (some (q 3 4))
  vec "V03 inverse image gap" "NeumeCore.Warp.evalAt" ((inverted, 3) : Warp × Coord)
    (fun (w, x) => Warp.evalAt w x) none
  vec "V04 involution on sorted pieces" "NeumeCore.Warp.invert" inverted Warp.invert warpJ
  vec "V05 identity inversion" "NeumeCore.Warp.invert" Warp.identity Warp.invert .identity
  vec "V06 identity validity" "NeumeCore.Warp.Valid" Warp.identity
    (fun w => decide (Warp.Valid w)) true
  vec "V07 shared endpoints are valid" "NeumeCore.Warp.Valid" warpJ
    (fun w => decide (Warp.Valid w)) true
  vec "V08 overlapping raw pieces are invalid" "NeumeCore.Warp.Valid"
    (Warp.pieces [piece 0 2 0 2, piece 1 3 2 4]) (fun w => decide (Warp.Valid w)) false
  vec "V09 unsorted raw pieces are invalid" "NeumeCore.Warp.Valid"
    (Warp.pieces [piece 2 3 2 3, piece 0 1 0 1]) (fun w => decide (Warp.Valid w)) false
  vec "V10 non-monotone raw pieces are invalid" "NeumeCore.Warp.Valid"
    (Warp.pieces [piece 0 1 0 2, piece 1 2 1 2]) (fun w => decide (Warp.Valid w)) false

  -- mapInterval：点与非点区间的边界约定不同。
  vec "M01 point interval uses first piece" "NeumeCore.Warp.mapInterval"
    ((warpJ, 1, 1) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.ok ((2 : Coord), 2)))
  vec "M02 arriving piece at jump" "NeumeCore.Warp.mapInterval"
    ((warpJ, 1, 3) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.ok ((5 : Coord), 7)))
  vec "M03 full old-axis coverage across jump" "NeumeCore.Warp.mapInterval"
    ((warpJ, 0, 3) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.ok ((0 : Coord), 7)))
  vec "M04 trailing uncovered region" "NeumeCore.Warp.mapInterval"
    ((warpJ, 0, 4) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.clip [((0 : Coord), 2), (5, 7)] [((3 : Coord), 4)]))
  vec "M05 endpoint-only contact is not coverage" "NeumeCore.Warp.mapInterval"
    ((warpJ, -1, 0) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok .undefined)
  vec "M06 deleted middle region" "NeumeCore.Warp.mapInterval"
    ((warpG, 0, 3) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.clip [((10 : Coord), 11), (20, 21)] [((1 : Coord), 2)]))
  vec "M07 fractional clip" "NeumeCore.Warp.mapInterval"
    (warpG, q 1 2, q 5 2) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.clip [((q 21 2), 11), (20, q 41 2)] [((1 : Coord), 2)]))
  vec "M08 two endpoint contacts are still undefined" "NeumeCore.Warp.mapInterval"
    ((warpG, 1, 2) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok .undefined)
  vec "M09 identity interval" "NeumeCore.Warp.mapInterval"
    (Warp.identity, q 2 (-4), q 6 4) (fun (w, a, b) => Warp.mapInterval w a b)
    (.ok (.ok (q (-1) 2, q 3 2)))
  vec "M10 reversed interval" "NeumeCore.Warp.mapInterval"
    ((warpJ, 2, 1) : Warp × Coord × Coord) (fun (w, a, b) => Warp.mapInterval w a b)
    (.error .invalidInterval)

  -- 装配器的合法性门禁。
  vec "S01 non-increasing segment" "NeumeCore.Warp.fromSpan"
    ((((0 : Coord), (1 : Coord)), ((0 : Coord), (0 : Coord))) : Interval × Interval)
    (fun (oldSpan, newSpan) => Warp.fromSpan oldSpan newSpan) (.error .invalidSegment)
  vec "S02 overlapping old domains" "NeumeCore.Warp.fromSegments"
    [(((0 : Coord), 2), (0, 2)), ((1, 3), (2, 4))] Warp.fromSegments
    (.error .segmentsOverlap)
  vec "S03 non-monotone images" "NeumeCore.Warp.fromSegments"
    [(((0 : Coord), 1), (0, 2)), ((1, 2), (1, 2))] Warp.fromSegments
    (.error .nonMonotone)

  IO.println s!"All {← suiteCount} NeumeCore Coord/Warp checks passed."

private def usage : String :=
  "usage: neume_core [--emit-vectors <path>] [--quiet]\n" ++
  "  --emit-vectors <path>  run every check and write conformance vectors as JSON\n" ++
  "  --quiet                suppress per-check ✓ lines"

private def suite (name : String) (fixtures : List String := []) (act : IO Unit) : IO Unit :=
  NeumeCore.Conformance.withSuite name fixtures act

def main (args : List String) : IO Unit := do
  let mut emit : Option String := none
  let mut quiet := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--emit-vectors" :: path :: tail =>
        emit := some path
        rest := tail
    | ["--emit-vectors"] =>
        throw (IO.userError s!"neume_core: --emit-vectors needs a path\n{usage}")
    | "--quiet" :: tail =>
        quiet := true
        rest := tail
    | "--help" :: _ =>
        IO.println usage
        return
    | arg :: _ =>
        throw (IO.userError s!"neume_core: unknown argument '{arg}'\n{usage}")
    | [] => rest := []
  NeumeCore.Conformance.configure emit.isSome quiet
  suite "CoordWarp" [] runCoordWarp
  suite "Temporal" NeumeCore.TemporalChecks.fixtures NeumeCore.TemporalChecks.run
  suite "WarpProvider" NeumeCore.WarpProviderChecks.fixtures NeumeCore.WarpProviderChecks.run
  suite "History" NeumeCore.HistoryChecks.fixtures NeumeCore.HistoryChecks.run
  suite "Workspace" NeumeCore.WorkspaceChecks.fixtures NeumeCore.WorkspaceChecks.run
  suite "Resolve" NeumeCore.ResolveChecks.fixtures NeumeCore.ResolveChecks.run
  suite "Syllable" NeumeCore.SyllableChecks.fixtures NeumeCore.SyllableChecks.run
  suite "PhonologyRef" NeumeCore.PhonologyRefChecks.fixtures NeumeCore.PhonologyRefChecks.run
  suite "Pitch" NeumeCore.PitchChecks.fixtures NeumeCore.PitchChecks.run
  suite "Pin" NeumeCore.PinChecks.fixtures NeumeCore.PinChecks.run
  suite "PinLifecycle" NeumeCore.PinLifecycleChecks.fixtures NeumeCore.PinLifecycleChecks.run
  suite "PinTransfer" NeumeCore.PinTransferChecks.fixtures NeumeCore.PinTransferChecks.run
  suite "CurveChannel" NeumeCore.CurveChannelChecks.fixtures NeumeCore.CurveChannelChecks.run
  suite "PinBinding" NeumeCore.PinBindingChecks.fixtures NeumeCore.PinBindingChecks.run
  suite "Anchor" NeumeCore.AnchorChecks.fixtures NeumeCore.AnchorChecks.run
  suite "GridAnchor" NeumeCore.Instances.GridAnchorChecks.fixtures
    NeumeCore.Instances.GridAnchorChecks.run
  suite "Output" NeumeCore.OutputChecks.fixtures NeumeCore.OutputChecks.run
  suite "Windowing" NeumeCore.WindowingChecks.fixtures NeumeCore.WindowingChecks.run
  suite "RuntimeSpec" NeumeCore.RuntimeSpecChecks.fixtures NeumeCore.RuntimeSpecChecks.run
  suite "Gestures" NeumeCore.GesturesChecks.fixtures NeumeCore.GesturesChecks.run
  suite "Generic" NeumeCore.GenericChecks.fixtures NeumeCore.GenericChecks.run
  suite "GenerationGraph" ["defaultPatchIdMinter"] NeumeCore.GenerationGraphChecks.run
  IO.println s!"All {← NeumeCore.Conformance.totalCount} NeumeCore checks passed."
  match emit with
  | some path =>
      NeumeCore.Conformance.exportVectors path
      IO.println s!"conformance {← NeumeCore.Conformance.stats} -> {path}"
  | none => pure ()
