import NeumeCore.Generic.Anchor
import NeumeCore.Generic.Intervention
import NeumeCore.Generic.PinBinding
import NeumeCore.Temporal.Coord

/-!
# 二维特征通道锚点（第五轮盲测实例）

这是第一个非 SVS 的完整锚点实例：二维有理数矩阵、2×2 选区、半径 1 的上下文邻域，
逐格绝对值容差与有证据的整格平移。它只依赖 `Generic/Anchor` 和 `Generic/PinBinding`，
不引用任何 SVS 类型。

`GridCapture.reference` 是**捕获时**原始生成区域（含邻域）的完整副本。后续修改用户可见的输出
不会改写该副本；每次求值都把当前观测与这份原始参考比较，因此连续接受不会累积漂移。
-/

set_option autoImplicit false

namespace NeumeCore.Instances.GridAnchor

open NeumeCore.Generic.Anchor
open NeumeCore.Generic.PinBinding

/-- 二维有理数网格，按行保存。 -/
abbrev Grid := List (List Coord)

/-- 网格坐标（行、列）。 -/
abbrev Cell := Nat × Nat

/-- 以左上角及尺寸描述的闭开矩形。 -/
structure Rect where
  row : Nat
  col : Nat
  height : Nat
  width : Nat
  deriving Repr, DecidableEq

namespace Rect

/-- 以本实例声明的方式扩张上下文邻域；越界时不裁剪，直接拒绝捕获。 -/
def expand (rect : Rect) (radius : Nat) : Option Rect :=
  if radius ≤ rect.row ∧ radius ≤ rect.col then
    some
      { row := rect.row - radius
        col := rect.col - radius
        height := rect.height + 2 * radius
        width := rect.width + 2 * radius }
  else
    none

end Rect

/-- 整数格平移证据；只有宿主显式给出的候选才会进入判定。 -/
structure Alignment where
  rowShift : Int
  colShift : Int
  deriving Repr, DecidableEq

def shiftNat (value : Nat) (delta : Int) : Option Nat :=
  let shifted : Int := (value : Int) + delta
  if 0 ≤ shifted then some shifted.toNat else none

namespace Rect

def shift (rect : Rect) (alignment : Alignment) : Option Rect := do
  let row ← shiftNat rect.row alignment.rowShift
  let col ← shiftNat rect.col alignment.colShift
  return { rect with row := row, col := col }

end Rect

/-- 从网格中切出子块；尺寸不完整（越界/短行）返回 `none`，不补零。 -/
def sliceRows (grid : Grid) (rect : Rect) : Option Grid :=
  let rows := ((grid.drop rect.row).take rect.height).map fun row =>
    (row.drop rect.col).take rect.width
  if rows.length == rect.height && rows.all (fun row => row.length == rect.width) then
    some rows
  else
    none

/-- 逐格绝对差不超过非负容差。 -/
def closeEnough (tolerance left right : Coord) : Bool :=
  decide (left - right ≤ tolerance ∧ right - left ≤ tolerance)

/-- 形状必须一致，且每个格子的绝对差不超过容差。 -/
def acceptsGrid (tolerance : Coord) (expected observed : Grid) : Bool :=
  expected.length == observed.length &&
    (expected.zip observed).all fun (expectedRow, observedRow) =>
      expectedRow.length == observedRow.length &&
        (expectedRow.zip observedRow).all fun (left, right) =>
          closeEnough tolerance left right

/-- 持久化的不可变捕获：原始生成邻域、选区及策略参数，不含函数或会话。 -/
structure GridCapture where
  selection : Rect
  support : Rect
  reference : Grid
  tolerance : Coord
  radius : Nat
  deriving Repr, DecidableEq

/-- 捕获校验：正容差、非空选区、support 恰为 selection 扩张 radius，且参考形状正确。 -/
def GridCapture.wellFormed (capture : GridCapture) : Except String Unit := do
  if capture.tolerance < 0 then throw "negative tolerance"
  if capture.selection.height = 0 || capture.selection.width = 0 then throw "empty selection"
  if capture.support.row + capture.radius ≠ capture.selection.row then
    throw "support is not expanded around selection (row)"
  if capture.support.col + capture.radius ≠ capture.selection.col then
    throw "support is not expanded around selection (col)"
  if capture.support.height ≠ capture.selection.height + 2 * capture.radius then
    throw "support is not expanded around selection (height)"
  if capture.support.width ≠ capture.selection.width + 2 * capture.radius then
    throw "support is not expanded around selection (width)"
  if capture.reference.length ≠ capture.support.height then throw "reference height mismatch"
  if !capture.reference.all (fun row => row.length == capture.support.width) then
    throw "reference width mismatch"

/-- 在给定网格上捕获一个选区的原始邻域；不在捕获时修改网格。 -/
def capture (grid : Grid) (selection : Rect) (radius : Nat) (tolerance : Coord) :
    Option GridCapture :=
  if tolerance < 0 then none
  else if selection.height == 0 || selection.width == 0 then none
  else
    match selection.expand radius with
    | none => none
    | some support =>
        match sliceRows grid support with
        | none => none
        | some reference =>
            some { selection := selection, support := support, reference := reference,
                    tolerance := tolerance, radius := radius }

/-- 求值上下文只提供本次可见的生成结果与本次对齐候选；没有进程全局状态。 -/
structure GridContext where
  grid : Grid
  alignments : Option (List Alignment) := none
  deriving Repr, DecidableEq

inductive GridError where
  | resolution (reason : Generic.Anchor.Error)
  | alignmentUnavailable
  deriving Repr, DecidableEq

inductive GridRejection where
  | shapeMismatch (expectedHeight expectedWidth actualHeight actualWidth : Nat)
  deriving Repr, DecidableEq

abbrev GridEvidence := Evidence Cell Grid GridRejection

abbrev GridOutcome := Except GridError GridEvidence

/-- 保存的选区在原始捕获邻域中的对应块（邻域在四周各多 radius 行/列）。 -/
def GridCapture.selectionReference (capture : GridCapture) : Grid :=
  let block := ((capture.reference.drop capture.radius).take capture.selection.height).map
    fun row => (row.drop capture.radius).take capture.selection.width
  block

private structure Candidate where
  position : Cell
  supportValues : Grid
  selectionMatches : Bool
  supportMatches : Bool

private def candidates (capture : GridCapture) (context : GridContext)
    (alignments : List Alignment) : List Candidate :=
  alignments.filterMap fun alignment =>
    match capture.support.shift alignment, capture.selection.shift alignment with
    | some support, some selection =>
        match sliceRows context.grid support, sliceRows context.grid selection with
        | some observedSupport, some observedSelection =>
            some
              { position := (selection.row, selection.col)
                supportValues := observedSupport
                selectionMatches :=
                  acceptsGrid capture.tolerance capture.selectionReference observedSelection
                supportMatches :=
                  acceptsGrid capture.tolerance capture.reference observedSupport }
        | _, _ => none
    | _, _ => none

private def dedupPositions (items : List Candidate) : List Candidate :=
  items.foldl (fun kept item =>
    if kept.any (fun existing => existing.position = item.position) then kept
    else kept ++ [item]) []

/--
实例判定。先按宿主给出的对齐候选求各项位置，再比较捕获时参考：
* 恰好一个位置完整通过（选区与邻域均在容差内）→ `.matched`（位置相同即 accepted，否则 transported）；
* 多个不同位置同时通过 → `.ambiguous`，不按候选列表顺序挑选；
* 无完整通过但候选在界内 → `.changed`，携带原始参考与当前邻域完整证据；
* 无本次对齐证据 → `alignmentUnavailable`（与解释器解析失败分开）；
* 没有可用候选位置 → `.missing`。
-/
def judge (capture : GridCapture) (context : GridContext) : GridOutcome :=
  let original : Cell := (capture.selection.row, capture.selection.col)
  match context.alignments with
  | none => .error .alignmentUnavailable
  | some [] => .error .alignmentUnavailable
  | some alignments =>
      let evaluated := candidates capture context alignments
      if evaluated.isEmpty then
        .ok (.missing original)
      else
        let matched := dedupPositions
          (evaluated.filter fun item => item.selectionMatches && item.supportMatches)
        match matched with
        | [one] =>
            .ok (.matched original one.position capture.reference one.supportValues)
        | first :: second :: rest =>
            .ok (.ambiguous first.position second.position (rest.map (fun item => item.position)))
        | [] =>
            let selected := evaluated.filter fun item => item.selectionMatches
            match selected.head?, evaluated.head? with
            | some item, _ =>
                .ok (.changed item.position capture.reference item.supportValues)
            | none, some item =>
                .ok (.changed item.position capture.reference item.supportValues)
            | none, none => .ok (.missing original)

/-- 二维通道的解释器：按版本和捕获类型注册，不接收通道名或模型类型特判。 -/
def interpreter :
    Generic.Anchor.Interpreter GridCapture GridContext GridOutcome where
  key := "example.grid2d.absoluteMaxV1"
  version := 1
  validate := GridCapture.wellFormed
  evaluate := fun capture context => judge capture context

def registry :
    List (Generic.Anchor.Interpreter GridCapture GridContext GridOutcome) :=
  [interpreter]

def saved (capture : GridCapture) : Generic.Anchor.Description GridCapture :=
  { interpreter := interpreter.key, version := interpreter.version, capture := capture }

/-- 通过指定解释器表求值；空表用于故意移除解释器的恢复场景。 -/
def evaluateWith
    (registry : List (Generic.Anchor.Interpreter GridCapture GridContext GridOutcome))
    (description : Generic.Anchor.Description GridCapture) (context : GridContext) :
    GridOutcome :=
  match Generic.Anchor.bind registry description with
  | .error reason => .error (.resolution reason)
  | .ok closure => closure.run context

def evaluate (description : Generic.Anchor.Description GridCapture) (context : GridContext) :
    GridOutcome :=
  evaluateWith registry description context

/-- 本实例声明的计算读取集合：原始生成网格和本次对齐证据；创作引用不是输入。 -/
def readDependencies (description : Generic.Anchor.Description GridCapture) : List String :=
  [description.interpreter, s!"version:{description.version}", "generated-grid", "alignment-evidence"]

structure GridIntent where
  height : Nat
  width : Nat
  delta : Coord
  deriving Repr, DecidableEq

inductive InterventionError where
  | anchor (reason : GridError)
  | blocked (evidence : GridEvidence)
  deriving Repr, DecidableEq

def renderDelta (description : Generic.Anchor.Description GridCapture) (intent : GridIntent)
    (context : GridContext) : Except InterventionError Grid := do
  let evidence ← (evaluate description context).mapError InterventionError.anchor
  let selection := description.capture.selection
  let interpret := fun (_original current : Cell) (edit : GridIntent) =>
    if edit.height != selection.height || edit.width != selection.width then
      Except.error (GridRejection.shapeMismatch selection.height selection.width edit.height edit.width)
    else
      Except.ok (context.grid.zipIdx.map fun (row, index) =>
        if index < current.1 || index ≥ current.1 + edit.height then row
        else row.zipIdx.map fun (value, column) =>
          if current.2 ≤ column && column < current.2 + edit.width then value + edit.delta else value)
  (Generic.Intervention.realize evidence intent interpret).mapError InterventionError.blocked

end NeumeCore.Instances.GridAnchor
