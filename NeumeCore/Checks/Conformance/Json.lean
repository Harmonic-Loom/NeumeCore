/-
# NeumeCore.Checks.Conformance.Json

零依赖 JSON 值、文本渲染与 `Repr` 文本解析器，供 conformance vector 导出使用。

本文件属于检查设施，不进入 `import NeumeCore` 的纯内核，也不引入任何外部依赖：
JSON 值是封闭代数类型，渲染与解析都是普通递归函数。导出格式因此只依赖
`lean-toolchain` 锁定的 `Repr` 输出，不为每种内核类型手写编码器。

## 编码约定

| Lean 值 | JSON |
| --- | --- |
| `Nat` / `Int` | number |
| `String` / `Char` | string |
| `Bool` | `true` / `false` |
| `none` / `some x` | `null` / `x` |
| `Except.ok x` / `Except.error e` | `{"ok": x}` / `{"error": e}` |
| `List` / `Array` / `Prod` | array |
| structure | object（字段名即键） |
| 其它构造子 | `{"$tag": 名称}` 或 `{"$tag": 名称, "$args": [...]}` |
| 非整数 `Coord`（`Rat`） | `{"num": n, "den": d}`；整数坐标直接是 number |

`$` 前缀的键为保留字；结构字段名以 `$` 开头时解析报错。
-/
set_option autoImplicit false

namespace NeumeCore.Conformance

/-- 导出使用的最小 JSON 值。 -/
inductive Json where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr

namespace Json

private def pushStr (acc : Array Char) (s : String) : Array Char :=
  s.toList.foldl Array.push acc

private def hex4 (n : Nat) : String :=
  let digits := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (4 - digits.length) '0') ++ digits

/-- JSON 字符串字面量（含引号与转义）。 -/
def escapeString (s : String) : String := Id.run do
  let mut acc : Array Char := #['"']
  for c in s.toList do
    if c == '"' then acc := pushStr acc "\\\""
    else if c == '\\' then acc := pushStr acc "\\\\"
    else if c == '\n' then acc := pushStr acc "\\n"
    else if c == '\t' then acc := pushStr acc "\\t"
    else if c == '\r' then acc := pushStr acc "\\r"
    else if c.toNat < 0x20 then acc := pushStr acc ("\\u" ++ hex4 c.toNat)
    else acc := acc.push c
  return String.ofList (acc.push '"').toList

mutual

  /-- 把值追加到字符累加器；线性时间，不做字符串反复拼接。 -/
  def renderInto (j : Json) (acc0 : Array Char) : Array Char :=
    match j with
    | .null => pushStr acc0 "null"
    | .bool b => pushStr acc0 (if b then "true" else "false")
    | .int i => pushStr acc0 (toString i)
    | .str s => pushStr acc0 (escapeString s)
    | .arr xs =>
        let acc := pushStr acc0 "["
        let acc := renderList xs acc
        pushStr acc "]"
    | .obj kvs =>
        let acc := pushStr acc0 "{"
        let acc := renderFields kvs acc
        pushStr acc "}"

  /-- 渲染数组元素，元素之间以 `,` 分隔。 -/
  def renderList : List Json → Array Char → Array Char
    | [], acc => acc
    | [x], acc => renderInto x acc
    | x :: y :: rest, acc =>
        let acc := renderInto x acc
        let acc := pushStr acc ","
        renderList (y :: rest) acc

  /-- 渲染对象字段，字段之间以 `,` 分隔。 -/
  def renderFields : List (String × Json) → Array Char → Array Char
    | [], acc => acc
    | [(k, v)], acc =>
        let acc := pushStr acc (escapeString k)
        let acc := pushStr acc ":"
        renderInto v acc
    | (k, v) :: rest, acc =>
        let acc := pushStr acc (escapeString k)
        let acc := pushStr acc ":"
        let acc := renderInto v acc
        let acc := pushStr acc ","
        renderFields rest acc

end

/-- 紧凑单行渲染。 -/
def render (j : Json) : String :=
  String.ofList (renderInto j #[]).toList

end Json

/-! ## `Repr` 文本解析 -/

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\t' || c == '\r'

private def skipWs (cs : Array Char) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | fuel + 1, j =>
        match cs[j]? with
        | some c => if isWs c then go fuel (j + 1) else j
        | none => j
  go (cs.size - i + 1) i

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.'

private def isValueStart (c : Char) : Bool :=
  isIdentChar c || c == '(' || c == '[' || c == '{' || c == '#' || c == '"' || c == '\'' || c == '-'

private def readWhile (p : Char → Bool) (cs : Array Char) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | fuel + 1, j =>
        match cs[j]? with
        | some c => if p c then go fuel (j + 1) else j
        | none => j
  go (cs.size - i + 1) i

private def sliceStr (cs : Array Char) (i j : Nat) : String :=
  String.ofList (cs.extract i j).toList

private def readInt (cs : Array Char) (i : Nat) : Except String (Int × Nat) :=
  let start := if cs[i]? == some '-' then i + 1 else i
  let stop := readWhile Char.isDigit cs start
  if stop == start then
    .error s!"expected digits at {i}"
  else
    let text := sliceStr cs i stop
    match text.toInt? with
    | some n => .ok (n, stop)
    | none => .error s!"bad integer '{text}' at {i}"

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def readHex (cs : Array Char) (i : Nat) (digits : Nat) : Option (Nat × Nat) := Id.run do
  let mut value := 0
  let mut j := i
  for _ in List.range digits do
    match cs[j]? with
    | some c =>
        match hexDigit? c with
        | some d => value := value * 16 + d; j := j + 1
        | none => return none
    | none => return none
  return some (value, j)

private def readEscaped (cs : Array Char) (i : Nat) : Except String (Char × Nat) :=
  match cs[i + 1]? with
  | none => .error s!"unterminated escape at {i}"
  | some c =>
      if c == 'n' then .ok ('\n', i + 2)
      else if c == 't' then .ok ('\t', i + 2)
      else if c == 'r' then .ok ('\r', i + 2)
      else if c == '\\' then .ok ('\\', i + 2)
      else if c == '"' then .ok ('"', i + 2)
      else if c == '\'' then .ok ('\'', i + 2)
      else if c == 'x' then
        match readHex cs (i + 2) 2 with
        | some (n, j) => .ok (Char.ofNat n, j)
        | none => .error s!"bad \\x escape at {i}"
      else if c == 'u' then
        match readHex cs (i + 2) 4 with
        | some (n, j) => .ok (Char.ofNat n, j)
        | none => .error s!"bad \\u escape at {i}"
      else .ok (c, i + 2)

/-- 读取以 `quote` 包围的字面量（字符串或字符），`cs[i]` 必须是起始引号。 -/
private def readQuoted (quote : Char) (cs : Array Char) (i : Nat) : Except String (String × Nat) :=
  let rec go : Nat → Nat → List Char → Except String (String × Nat)
    | 0, _, _ => .error s!"fuel exhausted in literal at {i}"
    | fuel + 1, j, acc =>
        match cs[j]? with
        | none => .error s!"unterminated literal at {i}"
        | some c =>
            if c == quote then .ok (String.ofList acc.reverse, j + 1)
            else if c == '\\' then
              match readEscaped cs j with
              | .ok (e, k) => go fuel k (e :: acc)
              | .error err => .error err
            else go fuel (j + 1) (c :: acc)
  go (cs.size - i + 1) (i + 1) []

/-- 读取结构字段名及其后的 `:=`，返回字段名与 `:=` 之后的位置。 -/
private def readFieldName (cs : Array Char) (i : Nat) : Except String (String × Nat) :=
  let start := skipWs cs i
  let stop := readWhile isIdentChar cs start
  if stop == start then
    .error s!"expected field name at {start}"
  else
    let colon := skipWs cs stop
    if cs[colon]? == some ':' && cs[colon + 1]? == some '=' then
      .ok (sliceStr cs start stop, colon + 2)
    else
      .error s!"expected ':=' at {colon}"

private def ratJson (num : Int) (den : Int) : Json :=
  if den == 1 then .int num else .obj [("num", .int num), ("den", .int den)]

/-- 构造子到 JSON 的规范化：`Option` / `Except` 走惯用形状，其余保留标签与参数。 -/
private def ctorJson (name : String) (args : List Json) : Json :=
  match name, args with
  | "none", [] => .null
  | "some", [x] => x
  | "Except.ok", [x] => .obj [("ok", x)]
  | "Except.error", [e] => .obj [("error", e)]
  | _, [] => .obj [("$tag", .str name)]
  | _, _ => .obj [("$tag", .str name), ("$args", .arr args)]

mutual

  /-- 解析一个值；`fuel` 让互递归在结构上终止。 -/
  private def parseValue (fuel : Nat) (cs : Array Char) (i0 : Nat) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let i := skipWs cs i0
        match cs[i]? with
        | none => .error s!"unexpected end of input at {i}"
        | some c =>
            if c == '(' then
              if cs[i + 1]? == some ')' then .ok (.null, i + 2) else parseParen fuel' cs i
            else if c == '[' then parseList fuel' cs (i + 1) ']'
            else if c == '#' then
              if cs[i + 1]? == some '[' then parseList fuel' cs (i + 2) ']'
              else .error s!"expected '[' after '#' at {i}"
            else if c == '{' then parseStruct fuel' cs (i + 1)
            else if c == '"' then
              match readQuoted '"' cs i with
              | .ok (s, j) => .ok (.str s, j)
              | .error err => .error err
            else if c == '\'' then
              match readQuoted '\'' cs i with
              | .ok (s, j) => .ok (.str s, j)
              | .error err => .error err
            else if c == '-' || c.isDigit then
              match readInt cs i with
              | .ok (n, j) => .ok (.int n, j)
              | .error err => .error err
            else if isIdentChar c then parseCtor fuel' cs i
            else .error s!"unexpected character '{c}' at {i}"

  /-- 解析 `( ... )`：有理数标注、括号分组或元组（单元 `()` 由 `parseValue` 直接处理）。 -/
  private def parseParen (fuel : Nat) (cs : Array Char) (i : Nat) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let inner := skipWs cs (i + 1)
        match readInt cs inner with
        | .ok (num, j1) =>
            let colon := skipWs cs j1
            if cs[colon]? == some ':' then
              let nameStart := skipWs cs (colon + 1)
              let nameStop := readWhile isIdentChar cs nameStart
              if sliceStr cs nameStart nameStop == "Rat" && cs[nameStop]? == some ')' then
                let after := skipWs cs (nameStop + 1)
                if cs[after]? == some '/' then
                  match readInt cs (after + 1) with
                  | .ok (den, j2) =>
                      if den ≤ 0 then .error s!"non-positive denominator at {after}"
                      else .ok (ratJson num den, j2)
                  | .error err => .error err
                else .ok (.int num, nameStop + 1)
              else parseTuple fuel' cs i
            else parseTuple fuel' cs i
        | .error _ => parseTuple fuel' cs i

  /-- 解析括号分组或元组；`cs[i]` 必须是 `(`。 -/
  private def parseTuple (fuel : Nat) (cs : Array Char) (i : Nat) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        match parseValue fuel' cs (i + 1) with
        | .error err => .error err
        | .ok (first, j) =>
            let j := skipWs cs j
            match cs[j]? with
            | some ')' => .ok (first, j + 1)
            | some ',' => parseTupleMore fuel' cs (j + 1) [first]
            | _ => .error s!"expected ',' or ')' at {j}"

  /-- 继续解析元组的后续元素；`acc` 为逆序的已解析元素。 -/
  private def parseTupleMore (fuel : Nat) (cs : Array Char) (i : Nat) (acc : List Json) :
      Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        match parseValue fuel' cs i with
        | .error err => .error err
        | .ok (v, j) =>
            let j := skipWs cs j
            match cs[j]? with
            | some ',' => parseTupleMore fuel' cs (j + 1) (v :: acc)
            | some ')' => .ok (.arr (v :: acc).reverse, j + 1)
            | _ => .error s!"expected ',' or ')' at {j}"

  /-- 解析列表或数组；`cs[i]` 必须是 `(` 之后、`close` 之前的位置。 -/
  private def parseList (fuel : Nat) (cs : Array Char) (i : Nat) (close : Char) :
      Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let i := skipWs cs i
        if cs[i]? == some close then
          .ok (.arr [], i + 1)
        else
          match parseValue fuel' cs i with
          | .error err => .error err
          | .ok (v, j) => parseListMore fuel' cs j close [v]

  /-- 继续解析列表元素；`acc` 为逆序的已解析元素。 -/
  private def parseListMore (fuel : Nat) (cs : Array Char) (i : Nat) (close : Char)
      (acc : List Json) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let i := skipWs cs i
        match cs[i]? with
        | some ',' =>
            match parseValue fuel' cs (i + 1) with
            | .error err => .error err
            | .ok (v, j) => parseListMore fuel' cs j close (v :: acc)
        | some c =>
            if c == close then .ok (.arr acc.reverse, i + 1)
            else .error s!"expected ',' or '{close}' at {i}"
        | none => .error s!"unterminated list at {i}"

  /-- 解析结构；`cs[i]` 必须是 `{` 之后的位置。 -/
  private def parseStruct (fuel : Nat) (cs : Array Char) (i : Nat) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let i := skipWs cs i
        if cs[i]? == some '}' then
          .ok (.obj [], i + 1)
        else
          match readFieldName cs i with
          | .error err => .error err
          | .ok (name, j) =>
              if name.startsWith "$" then .error s!"reserved field name '{name}' at {i}"
              else
                match parseValue fuel' cs j with
                | .error err => .error err
                | .ok (v, k) => parseStructMore fuel' cs k [(name, v)]

  /-- 继续解析结构字段；`acc` 为逆序的已解析字段。 -/
  private def parseStructMore (fuel : Nat) (cs : Array Char) (i : Nat)
      (acc : List (String × Json)) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let i := skipWs cs i
        match cs[i]? with
        | some ',' =>
            match readFieldName cs (i + 1) with
            | .error err => .error err
            | .ok (name, j) =>
                if name.startsWith "$" then .error s!"reserved field name '{name}' at {i}"
                else
                  match parseValue fuel' cs j with
                  | .error err => .error err
                  | .ok (v, k) => parseStructMore fuel' cs k ((name, v) :: acc)
        | some '}' => .ok (.obj acc.reverse, i + 1)
        | _ => .error s!"expected ',' or '}}' at {i}"

  /-- 解析构造子应用：标识符后跟零个或多个参数值。 -/
  private def parseCtor (fuel : Nat) (cs : Array Char) (i : Nat) : Except String (Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let stop := readWhile isIdentChar cs i
        let name := sliceStr cs i stop
        match parseCtorArgs fuel' cs stop [] with
        | .error err => .error err
        | .ok (args, j) => .ok (ctorJson name args, j)

  /-- 继续解析构造子参数；`acc` 为逆序的已解析参数。 -/
  private def parseCtorArgs (fuel : Nat) (cs : Array Char) (i : Nat) (acc : List Json) :
      Except String (List Json × Nat) :=
    match fuel with
    | 0 => .error "fuel exhausted"
    | fuel' + 1 =>
        let i := skipWs cs i
        match cs[i]? with
        | some c =>
            if isValueStart c then
              match parseValue fuel' cs i with
              | .error err => .error err
              | .ok (v, j) => parseCtorArgs fuel' cs j (v :: acc)
            else .ok (acc.reverse, i)
        | none => .ok (acc.reverse, i)

end

/-- 把 `reprStr` 的输出解析为 JSON；输入必须是单个完整值。 -/
def parseRepr (text : String) : Except String Json :=
  let cs := text.toList.toArray
  match parseValue (2 * cs.size + 32) cs 0 with
  | .error err => .error err
  | .ok (j, i) =>
      let i := skipWs cs i
      if i == cs.size then .ok j
      else .error s!"trailing input at {i}: '{sliceStr cs i (min (i + 40) cs.size)}'"

end NeumeCore.Conformance
