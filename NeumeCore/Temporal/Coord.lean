/-- 精确坐标：Lean 的 `Rat` 保证约分与正分母，对应 `Tamale.Coord` 的规范值。 -/
abbrev NeumeCore.Coord := Rat

/-- 坐标构造的封闭错误集。 -/
inductive NeumeCore.CoordError where
  | zeroDenominator
  deriving Repr, DecidableEq

namespace NeumeCore.Coord

/-- 从分子、分母构造坐标；零分母在公开边界显式报错。 -/
def ofFraction (num den : Int) : Except NeumeCore.CoordError Coord :=
  if den = 0 then
    .error .zeroDenominator
  else
    .ok (Rat.divInt num den)

/-- 统一的文本形式：整数或 `"num/den"`；这不是 Tamale JSON 的整数/字符串联合编码。 -/
def wire (x : Coord) : String :=
  if x.den == 1 then toString x.num else s!"{x.num}/{x.den}"

end NeumeCore.Coord
