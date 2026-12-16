import NeumeCore.Checks.Conformance.Json

/-
# NeumeCore.Checks.Conformance.Recorder

conformance vector 记录器：把检查套件里的内核调用与断言记录成可导出的向量。

## 三个组合子

- `step op args f`：执行一次内核调用 `f args`，记录 `(op, args, result)`。
  `args` 必须是纯数据；宿主回调（digest、probe、exec 等）不放进 `args`，
  而是在套件级 `fixtures` 里按名字登记。
- `vec name op args f expected`：`step` + 断言，向量带 `op` 与 `args`，可直接回放。
- `check name actual expected` / `checkBool name passed`：断言，向量只带 `expect`，
  并把上一次断言以来累积的 `step` 作为 `steps` 一并写入。

导出关闭时三者只做原来的事（打印 `✓` 或抛错），不触发任何编码。

## 向量级别

| level | 含义 |
| --- | --- |
| `op` | 单次内核调用：`{op, args, expect}` |
| `trace` | 状态演化脚本：`{steps: [{op, args, result}], expect}` |
| `assert` | 兜底级别，只有期望值：`{expect}`，场景见对应 `*Checks.lean`；当前套件导出为 0 条 |

同一套件内的向量按执行顺序排列，`trace` 的状态跨向量延续。
-/
set_option autoImplicit false

namespace NeumeCore.Conformance

/-- 一次被记录的内核调用。 -/
structure Step where
  op : String
  args : Json
  result : Json

/-- 一条 conformance vector。 -/
structure Vector where
  suite : String
  fixtures : List String
  id : String
  name : String
  level : String
  op : Option String := none
  args : Option Json := none
  steps : List Step := []
  expect : Json

initialize recording : IO.Ref Bool ← IO.mkRef false
initialize quietMode : IO.Ref Bool ← IO.mkRef false
initialize currentSuite : IO.Ref String ← IO.mkRef ""
initialize currentFixtures : IO.Ref (List String) ← IO.mkRef []
initialize pendingSteps : IO.Ref (Array Step) ← IO.mkRef #[]
initialize recorded : IO.Ref (Array Vector) ← IO.mkRef #[]
initialize usedIds : IO.Ref (Array String) ← IO.mkRef #[]
initialize suiteChecks : IO.Ref Nat ← IO.mkRef 0
initialize totalChecks : IO.Ref Nat ← IO.mkRef 0

/-- 打开或关闭向量记录；`quiet` 只影响 `✓` 输出。 -/
def configure (enabled : Bool) (quiet : Bool := false) : IO Unit := do
  recording.set enabled
  quietMode.set quiet

/-- 当前套件已记录的断言数。 -/
def suiteCount : IO Nat := suiteChecks.get

/-- 本次运行已记录的断言总数。 -/
def totalCount : IO Nat := totalChecks.get

/-- 标记一个套件：记录其名字与宿主回调（fixtures），并重置套件计数。 -/
def withSuite {α : Type} (name : String) (fixtures : List String := []) (act : IO α) : IO α := do
  currentSuite.set name
  currentFixtures.set fixtures
  usedIds.set #[]
  suiteChecks.set 0
  act

/-- 形如 `C01` / `D01a` / `H11` 的首 token 视为 id，其余为描述。 -/
private def isIdToken (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.all Char.isAlphanum && cs.any Char.isDigit && cs.any Char.isAlpha

/-- 把检查名拆成 `(id, 描述)`；首 token 不是 id 形状时整体作为 id。 -/
def splitName (name : String) : String × String :=
  match name.splitOn " " with
  | id :: rest => if isIdToken id then (id, String.intercalate " " rest) else (name, "")
  | [] => (name, "")

/-- 套件内 id 重复时依次追加 `b`、`c`……，保证 `(suite, id)` 唯一。 -/
private def freshId (base : String) (used : Array String) : String :=
  let rec go : List String → String
    | [] => s!"{base}_{used.size}"
    | s :: rest => if used.contains (base ++ s) then go rest else base ++ s
  go ["b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n"]

/-- 用 `Repr` 文本编码一个值；解析失败必须吵闹。 -/
def encode {α : Type} [Repr α] (what : String) (x : α) : IO Json := do
  let text := reprStr x
  match parseRepr text with
  | .ok j => pure j
  | .error err =>
      throw (IO.userError s!"conformance: cannot encode {what}: {err}\n  repr: {text.take 240}")

private def pass (name : String) : IO Unit := do
  unless (← quietMode.get) do
    IO.println s!"✓ {name}"

/-- 每次断言计一次数；计数与实际是否开启导出无关。 -/
private def countCheck : IO Unit := do
  suiteChecks.modify (· + 1)
  totalChecks.modify (· + 1)

/-- 结束一条向量：吸收待定的 `step` 并登记。 -/
private def flush (name : String) (op : Option (String × Json)) (expect : Json) : IO Unit := do
  let (base, desc) := splitName name
  let used := (← usedIds.get)
  let id := if used.contains base then freshId base used else base
  usedIds.modify (·.push id)
  let steps := (← pendingSteps.get).toList
  pendingSteps.set #[]
  let level :=
    if !steps.isEmpty then "trace"
    else if op.isSome then "op"
    else "assert"
  let v : Vector :=
    { suite := (← currentSuite.get)
      fixtures := (← currentFixtures.get)
      id := id
      name := desc
      level := level
      op := op.map Prod.fst
      args := op.map Prod.snd
      steps := steps
      expect := expect }
  recorded.modify (·.push v)

/-- 记录一次内核调用：`args` 是纯数据，`f args` 是实际执行的调用。 -/
def step {α β : Type} [Repr α] [Repr β] (op : String) (args : α) (f : α → β) : IO β := do
  let result := f args
  if (← recording.get) then
    let argsJson ← encode s!"{op} args" args
    let resultJson ← encode s!"{op} result" result
    pendingSteps.modify (·.push { op := op, args := argsJson, result := resultJson })
  pure result

/-- 断言 `actual = expected`；导出开启时记录 `expect` 与待定 `step`。 -/
def check {α : Type} [Repr α] [DecidableEq α] (name : String) (actual expected : α) : IO Unit := do
  if (← recording.get) then
    flush name none (← encode name expected)
  countCheck
  if actual = expected then
    pass name
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

/-- 单次内核调用的向量：`f args` 必须等于 `expected`。 -/
def vec {α β : Type} [Repr α] [Repr β] [DecidableEq β]
    (name : String) (op : String) (args : α) (f : α → β) (expected : β) : IO Unit := do
  let actual := f args
  if (← recording.get) then
    let argsJson ← encode s!"{op} args" args
    flush name (some (op, argsJson)) (← encode name expected)
  countCheck
  if actual = expected then
    pass name
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

/-- 布尔断言：用于无法写成等式的场景（例如"全部节点重放距离 < 间隔"）。 -/
def checkBool (name : String) (passed : Bool) : IO Unit := do
  if (← recording.get) then
    flush name none (.bool true)
  countCheck
  if passed then
    pass name
  else
    throw (IO.userError name)

/-- 把一条向量渲染为单行 JSON。 -/
def renderVector (v : Vector) : String :=
  let fields : List (String × Json) :=
    [("suite", .str v.suite), ("id", .str v.id), ("name", .str v.name), ("level", .str v.level)] ++
    (if v.fixtures.isEmpty then [] else [("fixtures", .arr (v.fixtures.map Json.str))]) ++
    (match v.op with | some op => [("op", .str op)] | none => []) ++
    (match v.args with | some a => [("args", a)] | none => []) ++
    (if v.steps.isEmpty then []
      else [("steps", .arr (v.steps.map fun s =>
        Json.obj [("op", .str s.op), ("args", s.args), ("result", s.result)]))]) ++
    [("expect", v.expect)]
  (Json.obj fields).render

/-- 把本次运行记录的全部向量写入 `path`（每条向量一行，整体是合法 JSON）。 -/
def exportVectors (path : String) : IO Unit := do
  let vs := (← recorded.get).toList
  let h ← IO.FS.Handle.mk path .write
  h.putStr ("{\"format\":\"neumecore-conformance/1\",\"count\":" ++ toString vs.length ++ ",\"vectors\":[\n")
  let mut first := true
  for v in vs do
    unless first do h.putStr ",\n"
    first := false
    h.putStr (renderVector v)
  h.putStr "\n]}\n"
  h.flush

/-- 按级别统计本次记录的向量。 -/
def stats : IO String := do
  let vs ← recorded.get
  let count (level : String) : Nat := (vs.filter (fun v => v.level == level)).size
  pure s!"vectors: {vs.size} (op {count "op"}, trace {count "trace"}, assert {count "assert"})"

end NeumeCore.Conformance
