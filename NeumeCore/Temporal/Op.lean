import NeumeCore.Temporal.Types

namespace NeumeCore

/--
身份空间中的一阶编辑意图。`afterId = none` 表示放到序列最前端；
`some id` 表示紧跟在指定元素之后。Split 首子继承父 ID，Merge 的 into 必须是首项。
-/
inductive Op (Id : Type) where
  | insert (id : Id) (afterId : Option Id)
  | delete (id : Id)
  | split (id : Id) (children : List Id)
  | merge (ids : List Id) (into : Id)
  | move (id : Id) (afterId : Option Id)
  | retime (id : Id) (oldSpan newSpan : Interval)
  deriving Repr, DecidableEq

end NeumeCore
