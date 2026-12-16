import NeumeCore.Checks.Support
import NeumeCore.Generic.Intervention
import NeumeCore.Instances.GridAnchor
import NeumeCore.Editing.History

set_option autoImplicit false

namespace NeumeCore.Instances.GridAnchorChecks

open NeumeCore.CheckSupport
open NeumeCore.Instances.GridAnchor

private def check (name : String) (passed : Bool) : IO Unit :=
  NeumeCore.CheckSupport.checkBool name passed

private def same {α : Type} [DecidableEq α] (left right : α) : Bool :=
  decide (left = right)

infixl:50 " ==? " => same

private def okOr {α E : Type} (what : String) : Except E α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError what)

private def identityAlignment : Alignment := { rowShift := 0, colShift := 0 }

private def withIdentity (grid : Grid) : GridContext :=
  { grid := grid, alignments := some [identityAlignment] }

private def setCell (grid : Grid) (row col : Nat) (value : Coord) : Grid :=
  grid.set row ((grid.getD row []).set col value)

private def smallGrid : Grid :=
  [[10, 11, 12, 13],
   [14, 20, 21, 15],
   [16, 22, 23, 17],
   [18, 19, 24, 25]]

private def smallSelection : Rect :=
  { row := 1, col := 1, height := 2, width := 2 }

private def row6 (row : Nat) : List Coord :=
  (List.range 6).map fun col => ((row * 10 + col : Nat) : Coord)

private def grid6 : Grid := (List.range 6).map row6

private def selection6 : Rect :=
  { row := 2, col := 2, height := 2, width := 2 }

private def uniformGrid : Grid :=
  List.replicate 6 (List.replicate 6 (10 : Coord))

private inductive GridCommand where
  | capture (selection : Rect) (radius : Nat) (tolerance : Coord)
  | generate (grid : Grid)
  | cite (reference : String)
  deriving Repr, DecidableEq

private structure GridState where
  intent : Option GridIntent := none
  grid : Grid := []
  anchor : Option (Generic.Anchor.Description GridCapture) := none
  generation : Nat := 0
  citations : List String := []
  deriving Repr, DecidableEq

private def gridExec (state : GridState) :
    GridCommand → Except String (GridState × GridCommand)
  | .capture selection radius tolerance =>
      match GridAnchor.capture state.grid selection radius tolerance with
      | none => .error "capture failed"
      | some captured =>
          .ok ({ state with
                  anchor := some (GridAnchor.saved captured)
                  generation := state.generation + 1 },
              .capture selection radius tolerance)
  | .generate grid =>
      .ok ({ state with grid := grid, generation := state.generation + 1 }, .generate grid)
  | .cite reference =>
      .ok ({ state with citations := reference :: state.citations }, .cite reference)

private def stateContext (state : GridState) : GridContext := withIdentity state.grid

private def stateEvaluation (state : GridState) : Option GridOutcome :=
  state.anchor.map fun description => GridAnchor.evaluate description (stateContext state)

private def evalGrid (description : Generic.Anchor.Description GridCapture)
    (context : GridContext) : IO GridOutcome :=
  step "NeumeCore.Instances.GridAnchor.evaluate" (description, context)
    (fun (description, context) => GridAnchor.evaluate description context)

private def evalGridWith (registry : String)
    (description : Generic.Anchor.Description GridCapture) (context : GridContext) :
    IO GridOutcome :=
  step "NeumeCore.Instances.GridAnchor.evaluateWith" (registry, description, context)
    (fun (registry, description, context) =>
      match registry with
      | "empty" => GridAnchor.evaluateWith [] description context
      | _ => GridAnchor.evaluateWith GridAnchor.registry description context)

private def renderDeltaStep (description : Generic.Anchor.Description GridCapture)
    (intent : GridIntent) (context : GridContext) :
    IO (Except InterventionError Grid) :=
  step "NeumeCore.Instances.GridAnchor.renderDelta" (description, intent, context)
    (fun (description, intent, context) => GridAnchor.renderDelta description intent context)

private def runStep (h : History GridState GridCommand) (cmd : GridCommand)
    (pin : Option NodeId) (label : Option String) :
    IO (Except (HistoryError String) (History GridState GridCommand)) :=
  step "NeumeCore.History.run" (h, cmd, pin, label)
    (fun (h, cmd, pin, label) => History.run gridExec h cmd pin label)

private def undoStep (h : History GridState GridCommand) :
    IO (Except (HistoryError String) (History GridState GridCommand)) :=
  step "NeumeCore.History.undo" h (fun h => History.undo gridExec h)

private def redoStep (h : History GridState GridCommand) :
    IO (Except (HistoryError String) (History GridState GridCommand)) :=
  step "NeumeCore.History.redo" h (fun h => History.redo gridExec h)

private def restoreStep (snapshot : HistorySnapshot GridState GridCommand) :
    IO (Except (HistoryError String) (History GridState GridCommand)) :=
  step "NeumeCore.History.restore" snapshot (fun snapshot => History.restore gridExec snapshot)

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  let some captured := GridAnchor.capture smallGrid smallSelection 1 0
    | throw (IO.userError "cannot capture 4x4 fixture")
  let description := GridAnchor.saved captured
  let g01 ← evalGrid description (withIdentity smallGrid)
  check "G2D01 capture is the original 4x4 neighborhood and baseline accepts in place"
    (captured.reference ==? smallGrid &&
     captured.support ==? ({ row := 0, col := 0, height := 4, width := 4 } : Rect) &&
     g01 ==?
       .ok (.matched (1, 1) (1, 1) smallGrid smallGrid))

  -- 支持集外变化：6x6 网格，中心选区扩张后的支持集只覆盖 1..4 行/列。
  let some largeCapture := GridAnchor.capture grid6 selection6 1 0
    | throw (IO.userError "cannot capture 6x6 fixture")
  let largeBaseline ← evalGrid (GridAnchor.saved largeCapture) (withIdentity grid6)
  let outsideChanged := setCell grid6 0 5 999
  let outsideResult ← evalGrid (GridAnchor.saved largeCapture) (withIdentity outsideChanged)
  check "G2D02 a change outside the captured support leaves the evidence accepted"
    (match largeBaseline, outsideResult with
     | .ok (.matched original1 position1 expected1 observed1),
       .ok (.matched original2 position2 expected2 observed2) =>
         original1 ==? (2, 2) && position1 ==? (2, 2) &&
         original2 ==? (2, 2) && position2 ==? (2, 2) &&
         expected1 ==? observed1 && expected2 ==? observed2 &&
         expected1 ==? expected2
     | _, _ => false)

  -- 选区未变，邻域超出容差：完整报告参考/当前邻域，不调用 SVS 构造器。
  let neighborChanged := setCell smallGrid 0 0 999
  let neighborResult ← evalGrid description (withIdentity neighborChanged)
  check "G2D03 an unchanged selection with a changed neighborhood reports both supports"
    (match neighborResult with
     | .ok (.changed position expected observed) =>
         position ==? (1, 1) && expected ==? captured.reference &&
         observed ==? neighborChanged && !same expected observed
     | _ => false)

  -- 容差 1：捕获值 10，连续观测 11（通过）与 12（相对原始 10 拒绝）。
  let oneCell : Rect := { row := 0, col := 0, height := 1, width := 1 }
  let some toleranceCapture := GridAnchor.capture [[10]] oneCell 0 1
    | throw (IO.userError "cannot capture tolerance fixture")
  let toleranceDescription := GridAnchor.saved toleranceCapture
  let observed11 ← evalGrid toleranceDescription (withIdentity [[11]])
  check "G2D04 tolerance 1 accepts 11 against captured 10"
    (observed11 ==? .ok (.matched (0, 0) (0, 0) [[10]] [[11]]))
  let observed12 ← evalGrid toleranceDescription (withIdentity [[12]])
  let observed11Again ← evalGrid toleranceDescription (withIdentity [[11]])
  check "G2D05 consecutive observation 12 is rejected against the captured 10, not 11"
    (match observed12 with
     | .ok (.changed position expected observed) =>
         position ==? (0, 0) && expected ==? [[10]] && observed ==? [[12]] &&
         observed11Again ==? .ok (.matched (0, 0) (0, 0) [[10]] [[11]])
     | _ => false)

  -- 只接受有证据的整格平移；两个等价候选必须报告歧义。
  let some uniformCapture := GridAnchor.capture uniformGrid selection6 1 0
    | throw (IO.userError "cannot capture uniform fixture")
  let uniformDescription := GridAnchor.saved uniformCapture
  let shiftRight : Alignment := { rowShift := 0, colShift := 1 }
  let shiftDown : Alignment := { rowShift := 1, colShift := 0 }
  let uniqueShiftContext : GridContext :=
    { grid := uniformGrid, alignments := some [shiftRight] }
  let uniqueShift ← evalGrid uniformDescription uniqueShiftContext
  let .ok shifted := uniqueShift | throw (IO.userError "missing shift evidence")
  let locate := fun original current : Cell => (original, current)
  check "G2D06 unique evidenced translation returns the mapped position"
    (uniqueShift ==?
      .ok (.matched (2, 2) (2, 3) uniformCapture.reference uniformCapture.reference) &&
      Generic.Intervention.onMatch shifted locate ==? .ok ((2, 2), (2, 3)) &&
      Generic.Intervention.realize shifted (7 : Nat) (fun _ current delta => .ok (current, delta)) ==?
        .ok ((2, 3), 7))
  let ambiguousContext : GridContext :=
    { grid := uniformGrid, alignments := some [shiftRight, shiftDown] }
  let ambiguousOutcome ← evalGrid uniformDescription ambiguousContext
  let .ok ambiguous := ambiguousOutcome
    | throw (IO.userError "missing ambiguity evidence")
  check "G2D07 two equivalent successful candidates are ambiguous, not list-order selected"
    (ambiguous ==? .ambiguous (2, 3) (3, 2) [] &&
      Generic.Intervention.onMatch ambiguous locate ==? .error ambiguous &&
      Generic.Intervention.realize ambiguous (7 : Nat) (fun _ current delta => .ok (current, delta)) ==?
        .error ambiguous)
  let g08 ← evalGrid uniformDescription { grid := uniformGrid, alignments := none }
  check "G2D08 missing per-render alignment evidence is distinct from resolver failure"
    (g08 ==? .error .alignmentUnavailable)

  -- 解析失败：缺解释器、版本不支持、捕获非法可区分，且都不等于领域证据变化。
  let g09 ← evalGridWith "empty" uniformDescription uniqueShiftContext
  check "G2D09 removing the interpreter reports resolution failure, not a changed grid"
    (g09 ==?
      .error (.resolution (.missingInterpreter "example.grid2d.absoluteMaxV1")))
  let newerVersion : Generic.Anchor.Description GridCapture :=
    { uniformDescription with version := 2 }
  let g10 ← evalGrid newerVersion uniqueShiftContext
  check "G2D10 unsupported version does not fall back to the registered version"
    (g10 ==?
      .error (.resolution (.unsupportedVersion "example.grid2d.absoluteMaxV1" 2)))
  let invalidCapture : Generic.Anchor.Description GridCapture :=
    { uniformDescription with capture := { uniformCapture with tolerance := -1 } }
  let g11 ← evalGrid invalidCapture uniqueShiftContext
  check "G2D11 invalid capture is rejected before evidence is produced"
    (g11 ==?
      .error (.resolution
        (.invalidCapture "example.grid2d.absoluteMaxV1" 1 "negative tolerance")))

  -- 5E 端到端：生成 → 捕获 → 修改 → 再生成 → 判定 → 快照恢复 → 重访。
  let initial : GridState := { grid := smallGrid }
  let h0 : History GridState GridCommand := History.new initial 2 16
  let r12 ← runStep h0 (.capture smallSelection 1 0) none (some "capture")
  let h1 ← okOr "history capture" r12
  check "G2D12 capture inside history stores only data and evaluates the original generation"
    (match h1.present.anchor, stateEvaluation h1.present with
     | some stored, some (.ok (.matched original position _ _)) =>
         stored.capture.reference ==? smallGrid &&
         original ==? (1, 1) && position ==? (1, 1) &&
         stateEvaluation h1.present ==?
           some (.ok (.matched (1, 1) (1, 1) smallGrid smallGrid))
     | _, _ => false)

  let modifiedGrid := setCell smallGrid 0 0 999
  let r13 ← runStep h1 (.generate modifiedGrid) none (some "modify")
  let h2 ← okOr "history regenerate modified" r13
  check "G2D13 regeneration after modification does not rewrite the captured reference"
    (match h2.present.anchor, stateEvaluation h2.present with
     | some stored, some (.ok (.changed position expected observed)) =>
         stored.capture.reference ==? smallGrid && h2.present.grid ==? modifiedGrid &&
         position ==? (1, 1) && expected ==? smallGrid && observed ==? modifiedGrid
     | _, _ => false)

  let snapshot := History.toSnapshot h2
  let r14 ← restoreStep snapshot
  let restored ← okOr "history restore" r14
  check "G2D14 snapshot restore and revisit preserve the anchor and the same evidence"
    (History.toSnapshot restored ==? snapshot &&
     restored.present.anchor ==? h2.present.anchor &&
     stateEvaluation restored.present ==? stateEvaluation h2.present)

  let restoredAnchor := restored.present.anchor
  let missingInterpreterResult ←
    match restoredAnchor with
    | none => pure none
    | some stored => do
        let result ← evalGridWith "empty" stored (stateContext restored.present)
        pure (some result)
  check "G2D15 missing interpreter after restore is a resolution failure and does not refresh the anchor"
    (missingInterpreterResult ==?
       some (.error (.resolution
         (.missingInterpreter "example.grid2d.absoluteMaxV1"))) &&
     restored.present.anchor ==? h2.present.anchor)

  let missingAlignmentResult ←
    match restoredAnchor with
    | none => pure none
    | some stored => do
        let result ← evalGrid stored
          { grid := restored.present.grid, alignments := none }
        pure (some result)
  check "G2D16 missing alignment after restore reports alignmentUnavailable and keeps the anchor"
    (missingAlignmentResult ==? some (.error .alignmentUnavailable) &&
     restored.present.anchor ==? h2.present.anchor)

  let r17 ← runStep h2 (.cite "creator-reference") none (some "cite")
  let h3 ← okOr "history cite" r17
  check "G2D17 adding a creation citation changes neither evidence nor declared computation inputs"
    (h3.present.citations ==? ["creator-reference"] &&
     h3.present.anchor ==? h2.present.anchor &&
     stateEvaluation h3.present ==? stateEvaluation h2.present &&
     match h3.present.anchor with
     | some stored =>
         GridAnchor.readDependencies stored ==?
           ["example.grid2d.absoluteMaxV1", "version:1", "generated-grid", "alignment-evidence"]
     | none => false)

  let u18 ← undoStep h2
  let undone ← okOr "history undo" u18
  let r18 ← redoStep undone
  let redone ← okOr "history redo" r18
  check "G2D18 undo/redo of the generated state revisits the same anchor evidence"
    (redone.present.anchor ==? h2.present.anchor &&
     stateEvaluation redone.present ==? stateEvaluation h2.present)

  let edit : GridIntent := ⟨1, 1, 3⟩
  let applySingle (value : Nat) :=
    renderDeltaStep toleranceDescription edit (withIdentity [[value]])
  let g19a ← applySingle 11
  let g19b ← applySingle 10
  check "G2D19 delta uses regenerated values, not the captured reference"
    (g19a ==? .ok [[14]] && g19b ==? .ok [[13]])
  let g20a ← applySingle 12
  let g20b ← applySingle 10
  check "G2D20 change blocks the edit until the original support returns"
    (g20a ==? .error (.blocked (.changed (0, 0) [[10]] [[12]])) && g20b ==? .ok [[13]])
  let zeros : Grid := List.replicate 4 (List.replicate 5 0)
  let rect : Rect := ⟨1, 1, 2, 2⟩
  let some square := GridAnchor.capture zeros rect 0 0 | throw (IO.userError "square")
  let stored := GridAnchor.saved square
  let delta : GridIntent := ⟨2, 2, 4⟩
  let moved : GridContext := ⟨zeros, some [shiftRight]⟩
  let g21 ← renderDeltaStep stored delta moved
  check "G2D21 only the translated rectangle receives the delta"
    (g21 ==? .ok
      [[0,0,0,0,0], [0,0,4,4,0], [0,0,4,4,0], [0,0,0,0,0]])
  let g22 ← renderDeltaStep stored { edit with width := 3 } moved
  check "G2D22 incompatible intent rejects at the transported cell"
    (g22 ==?
      .error (.blocked (.rejected (1,2) (.shapeMismatch 2 2 1 3))))
  let g23 ← renderDeltaStep stored edit ⟨zeros, some [shiftRight, shiftDown]⟩
  check "G2D23 ambiguity blocks both candidates before interpretation"
    (g23 ==?
      .error (.blocked (.ambiguous (1,2) (2,1) [])))
  let before : GridState := { grid := zeros, anchor := some stored, intent := some delta }
  let r24 ← runStep (History.new before 10 4)
    (.capture { rect with col := 2 } 0 0) none (some "rebind")
  let rebound ← okOr "rebind" r24
  let u24 ← undoStep rebound
  let previous ← okOr "undo rebind" u24
  let d24 ← redoStep previous
  let again ← okOr "redo rebind" d24
  let renderState := fun (state : GridState) => do
    let anchor ← state.anchor
    let intent ← state.intent
    (GridAnchor.renderDelta anchor intent (stateContext state)).toOption
  check "G2D24 explicit rebind is one undoable edge and retains the intent"
    (rebound.seq == 1 && rebound.present.intent ==? some delta && previous.present ==? before &&
      again.present ==? rebound.present && renderState again.present ==? (GridAnchor.renderDelta stored delta moved).toOption &&
      renderState previous.present ==? some [[0,0,0,0,0], [0,4,4,0,0], [0,4,4,0,0], [0,0,0,0,0]])

end NeumeCore.Instances.GridAnchorChecks
