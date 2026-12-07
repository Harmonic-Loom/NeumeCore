import NeumeCore.Temporal.Coord

namespace NeumeCore

/-- 线性身份空间的版本号；每个非空成功批次递增一。 -/
abbrev Version := Nat

/-- 闭区间；具体是否允许点区间由使用它的操作决定。 -/
abbrev Interval := Coord × Coord

end NeumeCore
