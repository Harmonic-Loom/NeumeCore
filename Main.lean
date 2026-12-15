import NeumeCore
import NeumeCore.Checks.TemporalChecks
import NeumeCore.Checks.WarpProviderChecks
import NeumeCore.Checks.HistoryChecks
import NeumeCore.Checks.WorkspaceChecks
import NeumeCore.Checks.ResolveChecks
import NeumeCore.Checks.SyllableChecks
import NeumeCore.Checks.PhonologyRefChecks
import NeumeCore.Checks.PinChecks
import NeumeCore.Checks.PinLifecycleChecks
import NeumeCore.Checks.PitchTransferChecks
import NeumeCore.Checks.OutputChecks
import NeumeCore.Checks.WindowingChecks
import NeumeCore.Checks.RuntimeSpecChecks
import NeumeCore.Checks.GesturesChecks
import NeumeCore.Checks.GenericChecks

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

def main : IO Unit := do
  -- Coord：规范值与精确算术。
  check "C01 positive denominator" (q 6 (-8)) (q (-3) 4)
  check "C02 canonical zero" (q 0 (-7)) (q 0 1)
  check "C03 negative denominator" (q 4 (-6)) (q (-2) 3)
  checkExcept "C04 zero denominator rejected" (Coord.ofFraction 1 0) (.error .zeroDenominator)
  checkExcept "C05 checked fraction normalizes" (Coord.ofFraction 6 (-8)) (.ok (q (-3) 4))
  check "C08 exact addition" (q 1 6 + q 1 3) (q 1 2)
  check "C09 exact multiplication" (q 2 3 * q 9 4) (q 3 2)
  check "C10 exact division" (q 2 3 / q (-4) 5) (q (-5) 6)
  check "C12 integer wire form" (Coord.wire (q (-4) 1)) "-4"
  check "C13 fraction wire form" (Coord.wire (q 6 (-8))) "-3/4"

  -- evalAt：偏映射、共享端点首段获胜。
  check "A01 identity" (Warp.evalAt .identity (q 2 (-4))) (some (q (-1) 2))
  check "A02 shared endpoint uses first piece" (Warp.evalAt warpJ 1) (some 2)
  check "A03 second piece interpolation" (Warp.evalAt warpJ (q 3 2)) (some (q 11 2))
  check "A04 first piece interpolation" (Warp.evalAt warpJ (q 1 3)) (some (q 2 3))
  check "A05 deleted region" (Warp.evalAt warpG (q 3 2)) none
  check "A06 outside all pieces" (Warp.evalAt warpJ 4) none

  -- compose：第二参数先作用，严格交集丢弃孤立相切点。
  check "K01 partial composition" (Warp.compose warpB warpA)
    (.pieces [piece 1 2 10 14])
  check "K02 composed evaluation" (Warp.evalAt (Warp.compose warpB warpA) (q 3 2)) (some 12)
  check "K03 reverse composition is empty" (Warp.compose warpA warpB) (.pieces [])
  check "K04 zero-length tangent is dropped" (Warp.compose warpU warpT0) (.pieces [])
  check "K05 tangent point stays undefined"
    (Warp.evalAt (Warp.compose warpU warpT0) 1) none
  check "K06 left identity" (Warp.compose .identity warpJ) warpJ
  check "K07 right identity" (Warp.compose warpJ .identity) warpJ

  -- invert：只交换已有定义域和像，不填补空隙。
  check "V01 inversion" (Warp.invert warpJ)
    (.pieces [piece 0 2 0 1, piece 5 7 1 3])
  check "V02 inverse interpolation" (Warp.evalAt (Warp.invert warpJ) (q 3 2)) (some (q 3 4))
  check "V03 inverse image gap" (Warp.evalAt (Warp.invert warpJ) 3) none
  check "V04 involution on sorted pieces" (Warp.invert (Warp.invert warpJ)) warpJ
  check "V05 identity inversion" (Warp.invert .identity) .identity
  check "V06 identity validity" (decide (Warp.Valid .identity)) true
  check "V07 shared endpoints are valid" (decide (Warp.Valid warpJ)) true
  check "V08 overlapping raw pieces are invalid"
    (decide (Warp.Valid (.pieces [piece 0 2 0 2, piece 1 3 2 4]))) false
  check "V09 unsorted raw pieces are invalid"
    (decide (Warp.Valid (.pieces [piece 2 3 2 3, piece 0 1 0 1]))) false
  check "V10 non-monotone raw pieces are invalid"
    (decide (Warp.Valid (.pieces [piece 0 1 0 2, piece 1 2 1 2]))) false

  -- mapInterval：点与非点区间的边界约定不同。
  checkExcept "M01 point interval uses first piece" (Warp.mapInterval warpJ 1 1)
    (.ok (.ok ((2 : Coord), 2)))
  checkExcept "M02 arriving piece at jump" (Warp.mapInterval warpJ 1 3)
    (.ok (.ok ((5 : Coord), 7)))
  checkExcept "M03 full old-axis coverage across jump" (Warp.mapInterval warpJ 0 3)
    (.ok (.ok ((0 : Coord), 7)))
  checkExcept "M04 trailing uncovered region" (Warp.mapInterval warpJ 0 4)
    (.ok (.clip [((0 : Coord), 2), (5, 7)] [((3 : Coord), 4)]))
  checkExcept "M05 endpoint-only contact is not coverage" (Warp.mapInterval warpJ (-1) 0)
    (.ok .undefined)
  checkExcept "M06 deleted middle region" (Warp.mapInterval warpG 0 3)
    (.ok (.clip [((10 : Coord), 11), (20, 21)] [((1 : Coord), 2)]))
  checkExcept "M07 fractional clip" (Warp.mapInterval warpG (q 1 2) (q 5 2))
    (.ok (.clip [((q 21 2), 11), (20, q 41 2)] [((1 : Coord), 2)]))
  checkExcept "M08 two endpoint contacts are still undefined" (Warp.mapInterval warpG 1 2)
    (.ok .undefined)
  checkExcept "M09 identity interval" (Warp.mapInterval .identity (q 2 (-4)) (q 6 4))
    (.ok (.ok (q (-1) 2, q 3 2)))
  checkExcept "M10 reversed interval" (Warp.mapInterval warpJ 2 1)
    (.error .invalidInterval)

  -- 装配器的合法性门禁。
  checkExcept "S01 non-increasing segment"
    (Warp.fromSpan ((0 : Coord), 1) (0, 0)) (.error .invalidSegment)
  checkExcept "S02 overlapping old domains"
    (Warp.fromSegments [(((0 : Coord), 2), (0, 2)), ((1, 3), (2, 4))])
    (.error .segmentsOverlap)
  checkExcept "S03 non-monotone images"
    (Warp.fromSegments [(((0 : Coord), 1), (0, 2)), ((1, 2), (1, 2))])
    (.error .nonMonotone)

  IO.println "All 46 NeumeCore Coord/Warp checks passed."
  NeumeCore.TemporalChecks.run
  NeumeCore.WarpProviderChecks.run
  NeumeCore.HistoryChecks.run
  NeumeCore.WorkspaceChecks.run
  NeumeCore.ResolveChecks.run
  NeumeCore.SyllableChecks.run
  NeumeCore.PhonologyRefChecks.run
  NeumeCore.PinChecks.run
  NeumeCore.PinLifecycleChecks.run
  NeumeCore.PitchTransferChecks.run
  NeumeCore.OutputChecks.run
  NeumeCore.WindowingChecks.run
  NeumeCore.RuntimeSpecChecks.run
  NeumeCore.GesturesChecks.run
  NeumeCore.GenericChecks.run
  IO.println "All 534 NeumeCore checks passed."
