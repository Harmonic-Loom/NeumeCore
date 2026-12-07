import NeumeCore.Temporal.Types

namespace NeumeCore

/--
身份锚：refs 合取存活；adjacent 表示这些引用共同命名的相邻边界。
refs 保留原始列表语义：不主动拒绝空列表或去重；adjacent 下重复引用通常因下标不连续而消失。
-/
structure Anchor.Ordinal (Id : Type) where
  refs : List Id
  adjacent : Bool := false
  atVersion : Version := 0
  deriving Repr, DecidableEq

/-- 坐标区间锚；点区间合法，start > stop 由 Transport 拒绝。 -/
structure Anchor.Metric (CoordTag : Type) where
  coord : CoordTag
  start : Coord
  stop : Coord
  atVersion : Version := 0
  deriving Repr, DecidableEq

/-- 相对锚：先运输宿主身份，使用时再从宿主 start 加绝对偏移；偏移不随宿主伸缩。 -/
structure Anchor.Relative (Id : Type) where
  ref : Id
  fromOffset : Coord
  toOffset : Coord
  atVersion : Version := 0
  deriving Repr, DecidableEq

/-- 封闭的锚代数；新增形状意味着新的内核语义，而不是用户回调。 -/
inductive Anchor (Id CoordTag : Type) where
  | ordinal (value : Anchor.Ordinal Id)
  | metric (value : Anchor.Metric CoordTag)
  | relative (value : Anchor.Relative Id)
  deriving Repr, DecidableEq

/-- Relative projection 的错误；Coord 已在类型层排除浮点和非规范输入。 -/
inductive Anchor.ProjectError (Id : Type) where
  | unknownId (id : Id)
  | invalidInterval
  deriving Repr, DecidableEq

/--
把 Relative 投影为绝对 Metric。宿主 stop 不参与投影；负偏移、越过宿主末端和点区间均合法。
只有投影后的 start > stop 才是 invalidInterval。
-/
def Anchor.project {Id CoordTag : Type} (anchor : Anchor.Relative Id) (coord : CoordTag)
    (spanOf : Id → Option Interval) : Except (Anchor.ProjectError Id) (Anchor.Metric CoordTag) :=
  match spanOf anchor.ref with
  | none => .error (.unknownId anchor.ref)
  | some (start, _stop) =>
      let projectedStart := start + anchor.fromOffset
      let projectedStop := start + anchor.toOffset
      if projectedStop < projectedStart then
        .error .invalidInterval
      else
        .ok {
          coord := coord
          start := projectedStart
          stop := projectedStop
          atVersion := anchor.atVersion
        }

end NeumeCore
