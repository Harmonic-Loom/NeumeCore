import NeumeCore.Temporal.Transport
import NeumeCore.Temporal.Theorems

namespace NeumeCore

/-- 零分母坐标在公开构造边界被拒绝。 -/
theorem Coord.ofFraction_zero (num : Int) :
    Coord.ofFraction num 0 = .error .zeroDenominator := rfl

/-- 非零分母总能构造一个规范化 Rat。 -/
theorem Coord.ofFraction_nonzero (num den : Int) (h : den ≠ 0) :
    ∃ coord, Coord.ofFraction num den = .ok coord := by
  simp [Coord.ofFraction, h]

/-- 恒等 Warp 合法。 -/
theorem Warp.valid_identity : Warp.Valid .identity := by trivial

/-- 空分段 Warp 合法；它不同于恒等 Warp，对所有点均无定义。 -/
theorem Warp.valid_empty : Warp.Valid (.pieces []) := rfl

/-- 空批次是严格无操作，不增加版本也不追加日志。 -/
theorem Space.applyBatch_empty {Id : Type} [DecidableEq Id] (space : Space Id) :
    Space.applyBatch space [] = .ok space := rfl

/-- 单操作入口就是单元素批次。 -/
theorem Space.applyOp_eq_applyBatch {Id : Type} [DecidableEq Id]
    (space : Space Id) (op : Op Id) :
    Space.applyOp space op = Space.applyBatch space [op] := rfl

/-- 未来版本在日志截断判断之前被拒绝。 -/
theorem Space.logFrom_future {Id : Type} (space : Space Id) (fromVersion : Version)
    (h : space.version < fromVersion) :
    Space.logFrom space fromVersion = .error (.futureVersion fromVersion) := by
  simp [Space.logFrom, h]

/-- 对空日志空间，从 head 读取得到空日志。 -/
theorem Space.logFrom_empty_head {Id : Type} (space : Space Id)
    (hLog : space.log = []) (hBase : space.baseVersion = 0) :
    Space.logFrom space space.version = .ok [] := by
  simp [Space.logFrom, hLog, hBase]

/-- 宿主不存在时，Relative projection 是显式 unknownId。 -/
theorem Anchor.project_unknown {Id CoordTag : Type} (anchor : Anchor.Relative Id)
    (coord : CoordTag) (spanOf : Id → Option Interval)
    (h : spanOf anchor.ref = none) :
    Anchor.project anchor coord spanOf = .error (.unknownId anchor.ref) := by
  simp [Anchor.project, h]

/--
合法 Relative 偏移投影为起点平移；宿主 stop 任意且不影响结果。
点区间由 fromOffset = toOffset 包含在本定理内。
-/
theorem Anchor.project_valid {Id CoordTag : Type} (anchor : Anchor.Relative Id)
    (coord : CoordTag) (spanOf : Id → Option Interval) (hostStart hostStop : Coord)
    (hSpan : spanOf anchor.ref = some (hostStart, hostStop))
    (hOrder : anchor.fromOffset ≤ anchor.toOffset) :
    Anchor.project anchor coord spanOf = .ok {
      coord := coord
      start := hostStart + anchor.fromOffset
      stop := hostStart + anchor.toOffset
      atVersion := anchor.atVersion
    } := by
  have notReversed : ¬ hostStart + anchor.toOffset < hostStart + anchor.fromOffset := by
    exact Rat.not_lt.mpr (Rat.add_le_add_left.mpr hOrder)
  simp [Anchor.project, hSpan, notReversed]

/-- 空日志上从 head 折叠 Warp 得到恒等映射，provider 不会被调用。 -/
theorem Transport.foldWarp_empty_head {Id CoordTag ProviderError : Type} [DecidableEq Id]
    (coord : CoordTag) (space : Space Id)
    (provider : Transport.WarpProvider Id CoordTag ProviderError)
    (hLog : space.log = []) (hBase : space.baseVersion = 0) :
    Transport.foldWarp coord space space.version provider = .ok .identity := by
  simp [Transport.foldWarp, Space.logFrom, hLog, hBase, Transport.foldWarp.loop]

/--
两条日志的一般折叠律：provider 先给 entry 1 的 w1，再给 entry 2 的 w2，
结果是 w2 ∘ w1，即 `Warp.compose w2 w1`。
-/
theorem Transport.foldWarp_two_entries {Id CoordTag ProviderError : Type} [DecidableEq Id]
    (coord : CoordTag) (ops1 ops2 : List (Op Id)) (w1 w2 : Warp) :
    let space : Space Id := {
      ids := []
      version := 2
      log := [(1, ops1), (2, ops2)]
      baseVersion := 0
      seen := []
    }
    let provider : Transport.WarpProvider Id CoordTag ProviderError := fun _ entry =>
      if entry.1 = 1 then .ok w1 else .ok w2
    Transport.foldWarp coord space 0 provider = .ok (Warp.compose w2 w1) := by
  simp [Transport.foldWarp, Space.logFrom, Transport.foldWarp.loop, Warp.compose_identity_right]

/-- Metric 在无 provider 入口立即失败；即使区间倒置也不改变这个优先级。 -/
theorem Transport.metric_requires_provider {Id CoordTag : Type} [DecidableEq Id]
    (anchor : Anchor.Metric CoordTag) (space : Space Id) :
    Transport.transportNoProvider (.metric anchor) space = .error .warpProviderRequired := rfl

end NeumeCore
