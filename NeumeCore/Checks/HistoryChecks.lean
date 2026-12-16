import NeumeCore.Checks.Support
import NeumeCore.Editing.History
import NeumeCore.Editing.HistoryLaws
import NeumeCore.Editing.OperationArchive

/-!
# NeumeCore.HistoryChecks

针对 `NeumeCore.History` 的可执行测试矩阵（在上游实现的历史与持久化测试之上加强）：
- 构造门禁、线性 undo/redo 与边界错误；
- 写时 ID 铸造（post-resolution command）在 undo/redo 中的精确重放一致性；
- 分支树与 Vim `g-`/`g+` 全局 seq 传送清扫；
- 分叉点与周期性 checkpoint 及重放距离 `< checkpointInterval` 验证；
- version pin 乐观锁（写后过期与 undo 后过期）；
- 线性 `squash` 与多 frontier 根并发提升 `squash`；
- `toSnapshot` / `restore` 逐位往返与 8 类畸形快照拦截（含非 `rootSeq` frontier 缺 checkpoint 与环路父链）；
- 100 步确定性伪随机分叉/回退/压缩压力回路（每步全量校验 §12.3 与 §12.6 不变量）。
-/

set_option autoImplicit false

namespace NeumeCore.HistoryChecks

open NeumeCore.CheckSupport

open NeumeCore
open NeumeCore.History

private abbrev ToyState := List String

private inductive ToyCmd where
  | push (item : Option String)
  | pop
  | fail
  deriving Repr, DecidableEq

private inductive ToyErr where
  | emptyPop
  | forcedFail
  deriving Repr, DecidableEq

/-- 带 ID 铸造（`push none` 解析为 `push (some "mint_<len>")`）的测试执行器，满足 `ReplayConsistent`。 -/
private def toyExec (s : ToyState) : ToyCmd → Except ToyErr (ToyState × ToyCmd)
  | .push (some id) => .ok (s ++ [id], .push (some id))
  | .push none =>
      let minted := s!"mint_{s.length}"
      .ok (s ++ [minted], .push (some minted))
  | .pop =>
      match s.reverse with
      | [] => .error .emptyPop
      | _ :: restRev => .ok (restRev.reverse, .pop)
  | .fail => .error .forcedFail

private def pushItem (h : History ToyState ToyCmd) (id : String) : IO (History ToyState ToyCmd) := do
  unwrapOk s!"push {id}"
    (← step "NeumeCore.History.run" ((h, ToyCmd.push (some id)) : History ToyState ToyCmd × ToyCmd)
      (fun (h, cmd) => History.run toyExec h cmd))

private def undoOk (h : History ToyState ToyCmd) : IO (History ToyState ToyCmd) := do
  unwrapOk "undo" (← step "NeumeCore.History.undo" h (fun h => History.undo toyExec h))

private def redoOk (h : History ToyState ToyCmd) : IO (History ToyState ToyCmd) := do
  unwrapOk "redo" (← step "NeumeCore.History.redo" h (fun h => History.redo toyExec h))

/-- 重放距离界检查：任一存活节点越界即抛错（循环内即时失败），全部通过时返回 `true`。 -/
private def checkReplayBound (label : String) (h : History ToyState ToyCmd) : IO Bool := do
  for offset in List.range (h.seq + 1 - h.rootSeq) do
    let k := h.rootSeq + offset
    let d? ← step "NeumeCore.History.replayStepsAt"
      ((h.nodes, k) : NodeMap ToyState ToyCmd × NodeId)
      (fun (nodes, k) => History.replayStepsAt nodes k)
    match d? with
    | some d =>
        if d ≥ h.checkpointInterval then
          throw (IO.Error.userError
            s!"{label}: node {k} replaySteps={d} ≥ interval={h.checkpointInterval}")
    | none =>
        throw (IO.Error.userError s!"{label}: node {k} replayStepsAt returned none")
  return true

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["toyExec", "add"]

def run : IO Unit := do
  let add := fun (state delta : Nat) => Except.ok (ε := String) (state + delta, delta)
  let initial ← step "NeumeCore.History.new" ((10, 8, 2) : Nat × Nat × Nat)
    (fun (ws, interval, maxEdges) => History.new (C := Nat) ws interval maxEdges)
  let archive : Editing.OperationArchive Nat Nat := {}
  let .ok firstEdit ← step "NeumeCore.History.run"
      ((initial, 2, none, some "increase") : History Nat Nat × Nat × Option NodeId × Option String)
      (fun (h, cmd, pin, label) => History.run add h cmd pin label)
    | throw (IO.userError "archive first edit")
  let firstArchive ← step "NeumeCore.Editing.OperationArchive.record"
    ((archive, initial, firstEdit, 2, some "increase") :
      Editing.OperationArchive Nat Nat × History Nat Nat × History Nat Nat × Nat × Option String)
    (fun (a, before, after, cmd, label) => a.record before after cmd label)
  let .ok secondEdit ← step "NeumeCore.History.run"
      ((firstEdit, 3, none, some "increase") : History Nat Nat × Nat × Option NodeId × Option String)
      (fun (h, cmd, pin, label) => History.run add h cmd pin label)
    | throw (IO.userError "archive second edit")
  let secondArchive ← step "NeumeCore.Editing.OperationArchive.record"
    ((firstArchive, firstEdit, secondEdit, 3, some "increase") :
      Editing.OperationArchive Nat Nat × History Nat Nat × History Nat Nat × Nat × Option String)
    (fun (a, before, after, cmd, label) => a.record before after cmd label)
  let .ok thirdEdit ← step "NeumeCore.History.run"
      ((secondEdit, 4) : History Nat Nat × Nat)
      (fun (h, cmd) => History.run add h cmd)
    | throw (IO.userError "archive third edit")
  let fullArchive ← step "NeumeCore.Editing.OperationArchive.record"
    ((secondArchive, secondEdit, thirdEdit, 4, none) :
      Editing.OperationArchive Nat Nat × History Nat Nat × History Nat Nat × Nat × Option String)
    (fun (a, before, after, cmd, label) => a.record before after cmd label)
  let revisitInitial ← step "NeumeCore.Editing.OperationArchive.revisit"
    ((fullArchive, thirdEdit, initial.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId)
    (fun (a, h, k) => a.revisit add h k)
  let revisitFirst ← step "NeumeCore.Editing.OperationArchive.revisit"
    ((fullArchive, thirdEdit, firstEdit.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId)
    (fun (a, h, k) => a.revisit add h k)
  checkBool "History archive revisits pruned states independently of SVS"
    (thirdEdit.rootSeq > initial.cursor &&
     revisitInitial.toOption == some 10 &&
     revisitFirst.toOption == some 12 && thirdEdit.present == 19)
  let namedIncrease ← step "NeumeCore.Editing.OperationArchive.named"
    ((fullArchive, "increase") : Editing.OperationArchive Nat Nat × String)
    (fun (a, label) => a.named label)
  let descendsInitial ← step "NeumeCore.Editing.OperationArchive.descendsFrom"
    ((fullArchive, thirdEdit, initial.cursor, thirdEdit.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId × NodeId)
    (fun (a, h, ancestor, node) => a.descendsFrom h ancestor node)
  let descendsBackward ← step "NeumeCore.Editing.OperationArchive.descendsFrom"
    ((fullArchive, thirdEdit, thirdEdit.cursor, initial.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId × NodeId)
    (fun (a, h, ancestor, node) => a.descendsFrom h ancestor node)
  checkBool "History archive preserves repeated labels and ancestry"
    (namedIncrease == [secondEdit.cursor, firstEdit.cursor] &&
     descendsInitial && !descendsBackward)
  let .ok joined ← step "NeumeCore.History.undo" secondEdit (fun h => History.undo add h)
    | throw (IO.userError "join existing branch")
  let .ok fork ← step "NeumeCore.History.run" ((joined, 9) : History Nat Nat × Nat)
      (fun (h, cmd) => History.run add h cmd)
    | throw (IO.userError "fork after joining")
  let joinedArchive ← step "NeumeCore.Editing.OperationArchive.record"
    ((archive, joined, fork, 9, none) :
      Editing.OperationArchive Nat Nat × History Nat Nat × History Nat Nat × Nat × Option String)
    (fun (a, before, after, cmd, label) => a.record before after cmd label)
  let forkNode ← step "NeumeCore.History.lookupNode"
    ((fork.nodes, joined.cursor) : NodeMap Nat Nat × NodeId)
    (fun (nodes, k) => History.lookupNode nodes k)
  let archiveNode ← step "NeumeCore.History.lookupNode"
    ((joinedArchive.nodes, secondEdit.cursor) : NodeMap Nat Nat × NodeId)
    (fun (nodes, k) => History.lookupNode nodes k)
  let revisitSecond ← step "NeumeCore.Editing.OperationArchive.revisit"
    ((joinedArchive, fork, secondEdit.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId)
    (fun (a, h, k) => a.revisit add h k)
  let revisitJoined ← step "NeumeCore.Editing.OperationArchive.revisit"
    ((joinedArchive, fork, joined.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId)
    (fun (a, h, k) => a.revisit add h k)
  let revisitFork ← step "NeumeCore.Editing.OperationArchive.revisit"
    ((joinedArchive, fork, fork.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId)
    (fun (a, h, k) => a.revisit add h k)
  let revisitBaseline ← step "NeumeCore.Editing.OperationArchive.revisit"
    ((joinedArchive, fork, initial.cursor) :
      Editing.OperationArchive Nat Nat × History Nat Nat × NodeId)
    (fun (a, h, k) => a.revisit add h k)
  checkBool "History mid-session fork preserves the unarchived sibling through squash"
    (fork.rootSeq == secondEdit.cursor && forkNode.isNone && archiveNode.isNone &&
     revisitSecond.toOption == some 15 && revisitJoined.toOption == some 12 &&
     revisitFork.toOption == some 21 && revisitBaseline.toOption.isNone)
  -- H01: 构造参数门禁
  vec "H01a newChecked rejects interval=0" "NeumeCore.History.newChecked"
    ((([] : ToyState), 0, 5) : ToyState × Nat × Nat)
    (fun (ws, interval, maxEdges) =>
      History.newChecked (C := ToyCmd) (E := ToyErr) ws interval maxEdges)
    (.error (.invalidCheckpointInterval 0))
  vec "H01b newChecked rejects maxEdges=0" "NeumeCore.History.newChecked"
    ((([] : ToyState), 2, 0) : ToyState × Nat × Nat)
    (fun (ws, interval, maxEdges) =>
      History.newChecked (C := ToyCmd) (E := ToyErr) ws interval maxEdges)
    (.error (.invalidMaxEdges 0))
  let h0 ← step "NeumeCore.History.new" (([] : ToyState), 3, 10)
    (fun (ws, interval, maxEdges) => History.new (C := ToyCmd) ws interval maxEdges)
  vec "H01c initial cursor and present" "NeumeCore.History.current" h0 History.current ([], 0)

  -- H02: 线性写入 → undo → redo → undo 精确往返与边界错误
  let h1 ← pushItem h0 "n1"
  let h2 ← pushItem h1 "n2"
  let h2u ← undoOk h2
  let h2ur ← redoOk h2u
  check "H02a undo→redo bitwise round-trip" h2ur h2
  let h2root ← undoOk (← undoOk h2ur)
  check "H02b undo back to root state" h2root.present []
  vec "H02c undo at root errors" "NeumeCore.History.undo" h2root
    (fun h => History.undo toyExec h) (.error .nothingToUndo)
  let h2tip ← redoOk (← redoOk h2root)
  check "H02d redo back to tip" h2tip.present ["n1", "n2"]
  vec "H02e redo at tip errors" "NeumeCore.History.redo" h2tip
    (fun h => History.redo toyExec h) (.error .nothingToRedo)

  -- H03: 写时铸造 ID 在 undo/redo 重放后保持同一已解析命令
  let hm1 ← unwrapOk "mint push"
    (← step "NeumeCore.History.run" ((h1, ToyCmd.push none) : History ToyState ToyCmd × ToyCmd)
      (fun (h, cmd) => History.run toyExec h cmd))
  check "H03a minted id recorded in present" hm1.present ["n1", "mint_1"]
  let hmBack ← redoOk (← undoOk hm1)
  check "H03b undo→redo replays exact minted id" hmBack.present ["n1", "mint_1"]

  -- H04: 分叉树与 Vim g-/g+ 全局 seq 传送清扫（镜像 history_test.exs:86-132）
  let hb0 ← step "NeumeCore.History.new" (([] : ToyState), 3, 50)
    (fun (ws, interval, maxEdges) => History.new (C := ToyCmd) ws interval maxEdges)
  let mut hb : History ToyState ToyCmd := hb0
  for id in ["n1", "n2", "n3", "n4", "n5"] do
    hb ← pushItem hb id
  hb ← undoOk hb
  hb ← undoOk hb
  hb ← pushItem hb "n6"
  hb ← pushItem hb "n7"
  vec "H04a branch tip cannot redo" "NeumeCore.History.redo" hb
    (fun h => History.redo toyExec h) (.error .nothingToRedo)
  let hbTip ← step "NeumeCore.History.current" hb History.current
  check "H04b branch tip state" hbTip.1 ["n1", "n2", "n3", "n6", "n7"]
  let (hbRoot, trace) ← unwrapOk "full undoSweep"
    (← step "NeumeCore.History.undoSweep"
      ((hb, hb.seq - hb.rootSeq) : History ToyState ToyCmd × Nat)
      (fun (h, n) => History.undoSweep toyExec h n))
  let expectedTrace : List (NodeId × ToyState) :=
    [ (7, ["n1", "n2", "n3", "n6", "n7"]),
      (6, ["n1", "n2", "n3", "n6"]),
      (5, ["n1", "n2", "n3", "n4", "n5"]),
      (4, ["n1", "n2", "n3", "n4"]),
      (3, ["n1", "n2", "n3"]),
      (2, ["n1", "n2"]),
      (1, ["n1"]),
      (0, []) ]
  check "H04c g- sweep teleports across fork in exact seq order" trace expectedTrace
  let hbSnap ← step "NeumeCore.History.toSnapshot" hb History.toSnapshot
  check "H04d g- sweep visits nodes.length states" trace.length hbSnap.nodes.length
  vec "H04e g- sweep stops at root" "NeumeCore.History.undo" hbRoot
    (fun h => History.undo toyExec h) (.error .nothingToUndo)

  -- H05: 分叉点自动补 checkpoint、周期 checkpoint 与重放距离严格 < interval
  let hf0 ← step "NeumeCore.History.new" (([] : ToyState), 4, 50)
    (fun (ws, interval, maxEdges) => History.new (C := ToyCmd) ws interval maxEdges)
  let mut hf : History ToyState ToyCmd := hf0
  hf ← pushItem hf "a"
  hf ← pushItem hf "b"
  hf ← pushItem hf "c"
  -- 此时节点 2 无 checkpoint（2 % 4 ≠ 0）；undo 到节点 2 后分叉写入节点 4
  hf ← undoOk hf
  hf ← pushItem hf "d"
  let node2 ← step "NeumeCore.History.lookupNode"
    ((hf.nodes, 2) : NodeMap ToyState ToyCmd × NodeId)
    (fun (nodes, k) => History.lookupNode nodes k)
  let node2HasCp :=
    match node2 with
    | some n => n.checkpoint.isSome
    | none => false
  check "H05a fork point receives checkpoint" node2HasCp true
  let node4 ← step "NeumeCore.History.lookupNode"
    ((hf.nodes, 4) : NodeMap ToyState ToyCmd × NodeId)
    (fun (nodes, k) => History.lookupNode nodes k)
  let node4HasCp :=
    match node4 with
    | some n => n.checkpoint.isSome
    | none => false
  check "H05b periodic node receives checkpoint" node4HasCp true
  checkBool "H05c replayStepsAt strictly < checkpointInterval for all live nodes"
    (← checkReplayBound "H05c" hf)

  -- H06: version pin 乐观锁与执行失败不脏写
  let stalePin := h1.cursor
  vec "H06a stale pin rejected after newer write" "NeumeCore.History.run"
    ((h2, ToyCmd.push (some "n3"), some stalePin) :
      History ToyState ToyCmd × ToyCmd × Option NodeId)
    (fun (h, cmd, pin) => History.run toyExec h cmd pin)
    (.error (.stalePin stalePin h2.cursor))
  let pinBeforeUndo := h2.cursor
  vec "H06b pin from before undo is stale" "NeumeCore.History.run"
    ((h2u, ToyCmd.push (some "n3"), some pinBeforeUndo) :
      History ToyState ToyCmd × ToyCmd × Option NodeId)
    (fun (h, cmd, pin) => History.run toyExec h cmd pin)
    (.error (.stalePin pinBeforeUndo h2u.cursor))
  let h6c ← step "NeumeCore.History.run"
    ((h2u, ToyCmd.push (some "n3"), some h2u.cursor) :
      History ToyState ToyCmd × ToyCmd × Option NodeId)
    (fun (h, cmd, pin) => History.run toyExec h cmd pin)
  check "H06c current pin accepted" (h6c.map (·.present)) (.ok ["n1", "n3"])
  vec "H06d exec failure surfaces execFailed" "NeumeCore.History.run"
    ((h2, ToyCmd.fail) : History ToyState ToyCmd × ToyCmd)
    (fun (h, cmd) => History.run toyExec h cmd)
    (.error (.execFailed .forcedFail))

  -- H07: 线性 squash（镜像 history_test.exs:309-327：interval=2, maxEdges=5, 12 writes）
  let hs0 ← step "NeumeCore.History.new" (([] : ToyState), 2, 5)
    (fun (ws, interval, maxEdges) => History.new (C := ToyCmd) ws interval maxEdges)
  let mut hs : History ToyState ToyCmd := hs0
  for i in List.range 12 do
    hs ← pushItem hs s!"s{i + 1}"
  check "H07a linear squash seq and rootSeq" (hs.seq, hs.rootSeq) (12, 8)
  let hsCurrent ← step "NeumeCore.History.current" hs History.current
  check "H07b linear squash present length" hsCurrent.1.length 12
  vec "H07c dropped node 0 returns unknownNode" "NeumeCore.History.stateAt"
    ((hs, 0) : History ToyState ToyCmd × NodeId)
    (fun (h, k) => History.stateAt toyExec h k) (.error (.unknownNode 0))
  let (hsRoot, hsTrace) ← unwrapOk "H07d unwind"
    (← step "NeumeCore.History.undoSweep"
      ((hs, hs.seq - hs.rootSeq) : History ToyState ToyCmd × Nat)
      (fun (h, n) => History.undoSweep toyExec h n))
  check "H07d unwind stops at squash frontier with 8 items"
    (hsRoot.cursor, hsRoot.present.length, hsTrace.length) (8, 8, 5)
  checkBool "H07e replay bound preserved after linear squash" (← checkReplayBound "H07e" hs)

  -- H08: 多 frontier 根 squash（分叉臂跨裁剪线，同时产生 2 个以上 frontier 根）
  -- interval=10, maxEdges=4：
  -- 0 -> 1(a) -> 2(b) -> 3(c) -> 4(d)
  -- undo 到 1，分叉出 5(e)；此时 0..5 共 6 个节点 > maxEdges=4 → 触发 squash！
  -- newBase = 5 - 4 + 1 = 2：
  --   节点 2 的父节点是 1 < 2 → frontier 根 #1！
  --   节点 5 的父节点是 1 < 2 → frontier 根 #2！
  let hmf0 ← step "NeumeCore.History.new" (([] : ToyState), 10, 4)
    (fun (ws, interval, maxEdges) => History.new (C := ToyCmd) ws interval maxEdges)
  let mut hmf : History ToyState ToyCmd := hmf0
  for id in ["a", "b", "c", "d"] do
    hmf ← pushItem hmf id
  -- 当前 seq=4, rootSeq=0；undo 3 次回到 cursor=1
  hmf ← undoOk (← undoOk (← undoOk hmf))
  check "H08a positioned at node 1 before fork-squash" (hmf.cursor, hmf.present) (1, ["a"])
  hmf ← pushItem hmf "e"
  check "H08b multi-frontier squash window" (hmf.rootSeq, hmf.cursor, hmf.seq) (2, 5, 5)
  let isPromotedRoot (nodes : NodeMap ToyState ToyCmd) (k : NodeId) (ws : ToyState) : IO Bool := do
    let node ← step "NeumeCore.History.lookupNode"
      ((nodes, k) : NodeMap ToyState ToyCmd × NodeId)
      (fun (nodes, k) => History.lookupNode nodes k)
    return match node with
      | some n => n.parent == none && n.record == none && n.checkpoint == some ws
      | none => false
  check "H08c node 2 promoted to frontier root" (← isPromotedRoot hmf.nodes 2 ["a", "b"]) true
  check "H08d node 5 promoted to frontier root" (← isPromotedRoot hmf.nodes 5 ["a", "e"]) true
  vec "H08e old trunk node 4 still materializes faithfully" "NeumeCore.History.stateAt"
    ((hmf, 4) : History ToyState ToyCmd × NodeId)
    (fun (h, k) => History.stateAt toyExec h k) (.ok ["a", "b", "c", "d"])
  vec "H08f dropped fork parent 1 is unknownNode" "NeumeCore.History.stateAt"
    ((hmf, 1) : History ToyState ToyCmd × NodeId)
    (fun (h, k) => History.stateAt toyExec h k) (.error (.unknownNode 1))

  -- H09: toSnapshot → restore 逐位往返（含多 frontier 压缩历史）
  let snap ← step "NeumeCore.History.toSnapshot" hmf History.toSnapshot
  vec "H09a restore multi-frontier snapshot matches bitwise" "NeumeCore.History.restore"
    snap (fun s => History.restore toyExec s) (.ok hmf)
  let snapB ← step "NeumeCore.History.toSnapshot" hb History.toSnapshot
  vec "H09b restore branched history matches bitwise" "NeumeCore.History.restore"
    snapB (fun s => History.restore toyExec s) (.ok hb)

  -- H10: restore 拦截 8 类畸形快照（含非 rootSeq frontier 缺 checkpoint 与环路父链）
  vec "H10a reject cursor > seq" "NeumeCore.History.restore"
    ({ snap with cursor := snap.seq + 1 })
    (fun s => History.restore toyExec s)
    (.error (.invalidWindow snap.rootSeq (snap.seq + 1) snap.seq))
  let missingMiddle : NodeMap ToyState ToyCmd :=
    snap.nodes.filter (fun entry => entry.1 != 3)
  vec "H10b reject non-dense window" "NeumeCore.History.restore"
    ({ snap with nodes := missingMiddle })
    (fun s => History.restore toyExec s)
    (.error (.nonDenseWindow snap.rootSeq snap.seq))
  let dropCp (k : NodeId) (nodes : NodeMap ToyState ToyCmd) : IO (NodeMap ToyState ToyCmd) := do
    let node ← step "NeumeCore.History.lookupNode"
      ((nodes, k) : NodeMap ToyState ToyCmd × NodeId)
      (fun (nodes, k) => History.lookupNode nodes k)
    match node with
    | some n =>
        step "NeumeCore.History.putNode"
          ((nodes, k, { n with checkpoint := none }) :
            NodeMap ToyState ToyCmd × NodeId × TreeNode ToyState ToyCmd)
          (fun (nodes, k, node) => History.putNode nodes k node)
    | none => pure nodes
  let nodesNoRootCp ← dropCp snap.rootSeq snap.nodes
  vec "H10c reject rootSeq missing checkpoint" "NeumeCore.History.restore"
    ({ snap with nodes := nodesNoRootCp })
    (fun s => History.restore toyExec s)
    (.error (.missingRootCheckpoint snap.rootSeq))
  let nodesNoCp5 ← dropCp 5 snap.nodes
  vec "H10d reject non-rootSeq frontier root missing checkpoint" "NeumeCore.History.restore"
    ({ snap with nodes := nodesNoCp5 })
    (fun s => History.restore toyExec s)
    (.error (.missingRootCheckpoint 5))
  let selfLoop : NodeMap ToyState ToyCmd ← do
    let node ← step "NeumeCore.History.lookupNode"
      ((snap.nodes, 4) : NodeMap ToyState ToyCmd × NodeId)
      (fun (nodes, k) => History.lookupNode nodes k)
    match node with
    | some n =>
        step "NeumeCore.History.putNode"
          ((snap.nodes, 4, { n with parent := some 4 }) :
            NodeMap ToyState ToyCmd × NodeId × TreeNode ToyState ToyCmd)
          (fun (nodes, k, node) => History.putNode nodes k node)
    | none => pure snap.nodes
  vec "H10e reject cyclic parent (parent >= k)" "NeumeCore.History.restore"
    ({ snap with nodes := selfLoop })
    (fun s => History.restore toyExec s)
    (.error (.invalidParent 4 4))
  let dupNodes : NodeMap ToyState ToyCmd :=
    match snap.nodes with
    | hd :: tl => hd :: hd :: tl
    | [] => []
  vec "H10f reject duplicate node id" "NeumeCore.History.restore"
    ({ snap with nodes := dupNodes })
    (fun s => History.restore toyExec s)
    (.error (.duplicateNodeId 2))
  let missingRec : NodeMap ToyState ToyCmd ← do
    let node ← step "NeumeCore.History.lookupNode"
      ((snap.nodes, 4) : NodeMap ToyState ToyCmd × NodeId)
      (fun (nodes, k) => History.lookupNode nodes k)
    match node with
    | some n =>
        step "NeumeCore.History.putNode"
          ((snap.nodes, 4, { n with record := none }) :
            NodeMap ToyState ToyCmd × NodeId × TreeNode ToyState ToyCmd)
          (fun (nodes, k, node) => History.putNode nodes k node)
    | none => pure snap.nodes
  vec "H10g reject non-root missing record" "NeumeCore.History.restore"
    ({ snap with nodes := missingRec })
    (fun s => History.restore toyExec s)
    (.error (.missingEdgeRecord 4))
  let strayRootRec : NodeMap ToyState ToyCmd ← do
    let node ← step "NeumeCore.History.lookupNode"
      ((snap.nodes, 2) : NodeMap ToyState ToyCmd × NodeId)
      (fun (nodes, k) => History.lookupNode nodes k)
    match node with
    | some n =>
        step "NeumeCore.History.putNode"
          ((snap.nodes, 2, { n with record := some .pop }) :
            NodeMap ToyState ToyCmd × NodeId × TreeNode ToyState ToyCmd)
          (fun (nodes, k, node) => History.putNode nodes k node)
    | none => pure snap.nodes
  vec "H10h reject root carrying stray record" "NeumeCore.History.restore"
    ({ snap with nodes := strayRootRec })
    (fun s => History.restore toyExec s)
    (.error (.invalidRootRecord 2))

  -- H11: 100 步确定性伪随机分叉/回退/压缩压力回路（镜像 history_test.exs §12.6）
  let hStress0 ← step "NeumeCore.History.new" (([] : ToyState), 3, 7)
    (fun (ws, interval, maxEdges) => History.new (C := ToyCmd) ws interval maxEdges)
  let mut hStress : History ToyState ToyCmd := hStress0
  let mut seed : Nat := 1234567
  for step in List.range 100 do
    seed := (seed * 1103515245 + 12345) % 2147483648
    let choice := seed % 10
    if choice < 4 then
      hStress ← pushItem hStress s!"r{step}"
    else if choice = 4 then
      match (← NeumeCore.CheckSupport.step "NeumeCore.History.run"
          ((hStress, ToyCmd.push none) : History ToyState ToyCmd × ToyCmd)
          (fun (h, cmd) => History.run toyExec h cmd)) with
      | .ok hNext => hStress := hNext
      | .error e => throw (IO.Error.userError s!"H11 mint failed: {repr e}")
    else if choice = 5 then
      match (← NeumeCore.CheckSupport.step "NeumeCore.History.run"
          ((hStress, ToyCmd.pop) : History ToyState ToyCmd × ToyCmd)
          (fun (h, cmd) => History.run toyExec h cmd)) with
      | .ok hNext => hStress := hNext
      | .error (.execFailed .emptyPop) => pure ()
      | .error e => throw (IO.Error.userError s!"H11 pop failed: {repr e}")
    else if choice < 8 then
      match (← NeumeCore.CheckSupport.step "NeumeCore.History.undo" hStress
          (fun h => History.undo toyExec h)) with
      | .ok hNext => hStress := hNext
      | .error .nothingToUndo => pure ()
      | .error e => throw (IO.Error.userError s!"H11 undo failed: {repr e}")
    else
      match (← NeumeCore.CheckSupport.step "NeumeCore.History.redo" hStress
          (fun h => History.redo toyExec h)) with
      | .ok hNext => hStress := hNext
      | .error .nothingToRedo => pure ()
      | .error e => throw (IO.Error.userError s!"H11 redo failed: {repr e}")
    -- 每步断言：重放等价、节点计数、replaySteps 界、restore 逐位一致
    match History.stateAt toyExec hStress hStress.cursor with
    | .ok ws =>
        if ws != hStress.present then
          throw (IO.Error.userError s!"H11 step {step}: replay mismatch")
    | .error e =>
        throw (IO.Error.userError s!"H11 step {step}: replay error {repr e}")
    if hStress.nodes.length != hStress.seq - hStress.rootSeq + 1 then
      throw (IO.Error.userError s!"H11 step {step}: node count mismatch")
    let _ ← checkReplayBound s!"H11 step {step}" hStress
    match History.restore toyExec (History.toSnapshot hStress) with
    | .ok hRestored =>
        if hRestored != hStress then
          throw (IO.Error.userError s!"H11 step {step}: restore mismatch")
    | .error e =>
        throw (IO.Error.userError s!"H11 step {step}: restore error {repr e}")
  -- 终态完整 g- 清扫
  let mut hTip := hStress
  while hTip.cursor < hTip.seq do
    hTip ← redoOk hTip
  let (hEnd, finalTrace) ← unwrapOk "H11 final sweep"
    (← step "NeumeCore.History.undoSweep"
      ((hTip, hTip.seq - hTip.rootSeq) : History ToyState ToyCmd × Nat)
      (fun (h, n) => History.undoSweep toyExec h n))
  check "H11 100-step random branch/squash stress walk & full sweep"
    (hEnd.cursor == hTip.rootSeq && finalTrace.length == hTip.nodes.length) true

  IO.println s!"All {← suiteCount} NeumeCore History checks passed."

end NeumeCore.HistoryChecks
