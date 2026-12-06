/-!
# NeumeCore.History

泛型分支历史引擎（镜像 `Coconut.Edit.History`，对应设计文档 §12）。

设计要点：
- 与具体 `Workspace` / `Command` 解耦，对状态类型 `S` 与命令类型 `C` 参数化；
  仅通过执行函数 `exec : S → C → Except E (S × C)` 驱动写入与重放（§12.4 纪律 1 & 3）。
- 树节点按单调递增的 `NodeId`（创建序号 `seq`）编号；游标导航采用全局 `seq` 序
  （Vim `g-` / `g+` 语义，§12.2），`undo`/`redo` 跨分叉点传送，不重不漏访问窗口内全部状态。
- 稀疏 checkpoint 策略（§12.3）：根节点必有 checkpoint；每 `checkpointInterval` 号必写；
  非末端写入（分叉）时为分叉点补 checkpoint。由此保证任意节点到最近 checkpoint 的重放边数
  严格小于 `checkpointInterval`。
- 年龄窗口压缩 `squash`（§12.3）：保留最新 `maxEdges` 个节点（稠密后缀），先为所有父节点
  跌出窗口的 frontier 节点物化 checkpoint 并提升为新根，再裁掉旧节点。
- 持久化恢复 `restore`：不存 `present`，校验窗口稠密性、键唯一性、全树无环性与全部根/frontier
  checkpoint 后，经同一 `materializeAt` 路径重算 `present`。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 历史节点身份：单调递增的创建序号（即 version pin，§12.2）。 -/
abbrev NodeId := Nat

/-- 历史树中的单个节点。根节点（初始根或 squash 产生的 frontier 根）满足 `parent = none`、`record = none`。 -/
structure TreeNode (S C : Type) where
  parent : Option NodeId
  record : Option C
  checkpoint : Option S
  label : Option String := none
  deriving Repr, DecidableEq

/-- 节点映射表（以 `NodeId` 为键的关联表，兼顾零依赖可执行性与归纳证明友好性）。 -/
abbrev NodeMap (S C : Type) := List (NodeId × TreeNode S C)

/-- 泛型历史引擎错误集合。 -/
inductive HistoryError (E : Type) where
  | invalidCheckpointInterval (interval : Nat)
  | invalidMaxEdges (maxEdges : Nat)
  | unknownNode (nodeId : NodeId)
  | nothingToUndo
  | nothingToRedo
  | stalePin (pin : NodeId) (current : NodeId)
  | execFailed (err : E)
  | invalidWindow (rootSeq cursor seq : NodeId)
  | nonDenseWindow (rootSeq seq : NodeId)
  | duplicateNodeId (nodeId : NodeId)
  | missingRootCheckpoint (nodeId : NodeId)
  | invalidRootRecord (nodeId : NodeId)
  | invalidParent (nodeId parent : NodeId)
  | missingEdgeRecord (nodeId : NodeId)
  | materializeFailed (nodeId : NodeId)
  deriving Repr, DecidableEq

/-- 泛型分支历史状态机。 -/
structure History (S C : Type) where
  nodes : NodeMap S C
  cursor : NodeId
  seq : NodeId
  rootSeq : NodeId
  present : S
  checkpointInterval : Nat
  maxEdges : Nat
  deriving Repr, DecidableEq

/-- 可持久化的历史快照（不含派生字段 `present`，对应 `Coconut.Pickle.History`）。 -/
structure HistorySnapshot (S C : Type) where
  nodes : NodeMap S C
  cursor : NodeId
  seq : NodeId
  rootSeq : NodeId
  checkpointInterval : Nat
  maxEdges : Nat
  deriving Repr, DecidableEq

namespace History

def defaultCheckpointInterval : Nat := 100
def defaultMaxEdges : Nat := 5000

-- ============================================================
-- NodeMap 基本操作
-- ============================================================

/-- 按 `NodeId` 查找节点。 -/
def lookupNode {S C : Type} : NodeMap S C → NodeId → Option (TreeNode S C)
  | [], _ => none
  | (id, node) :: rest, k => if id = k then some node else lookupNode rest k

/-- 写入或原地更新指定 `NodeId` 对应的节点，不引入重复键。 -/
def putNode {S C : Type} : NodeMap S C → NodeId → TreeNode S C → NodeMap S C
  | [], k, v => [(k, v)]
  | (id, node) :: rest, k, v =>
      if id = k then (k, v) :: rest
      else (id, node) :: putNode rest k v

/-- 丢弃所有序号严格小于 `base` 的节点。 -/
def dropBefore {S C : Type} (nodes : NodeMap S C) (base : NodeId) : NodeMap S C :=
  nodes.filter (fun entry => decide (base ≤ entry.1))

-- ============================================================
-- 构造与查询
-- ============================================================

/-- 将初始状态包装为一棵全新历史的根节点（0 号节点持有 checkpoint）。 -/
def new {S C : Type} (ws : S)
    (checkpointInterval : Nat := defaultCheckpointInterval)
    (maxEdges : Nat := defaultMaxEdges) : History S C :=
  { nodes := [(0, { parent := none, record := none, checkpoint := some ws, label := none })]
    cursor := 0
    seq := 0
    rootSeq := 0
    present := ws
    checkpointInterval := checkpointInterval
    maxEdges := maxEdges }

/-- 带参数门禁的构造入口：拒绝非正的 `checkpointInterval` 或 `maxEdges`。 -/
def newChecked {S C E : Type} (ws : S)
    (checkpointInterval : Nat := defaultCheckpointInterval)
    (maxEdges : Nat := defaultMaxEdges) : Except (HistoryError E) (History S C) :=
  if checkpointInterval = 0 then
    .error (.invalidCheckpointInterval checkpointInterval)
  else if maxEdges = 0 then
    .error (.invalidMaxEdges maxEdges)
  else
    .ok (new ws checkpointInterval maxEdges)

/-- 当前状态与当前游标节点 id（即 version pin）。 -/
def current {S C : Type} (h : History S C) : S × NodeId :=
  (h.present, h.cursor)

/-- 剥离派生的 `present` 字段，得到可持久化快照。 -/
def toSnapshot {S C : Type} (h : History S C) : HistorySnapshot S C :=
  { nodes := h.nodes
    cursor := h.cursor
    seq := h.seq
    rootSeq := h.rootSeq
    checkpointInterval := h.checkpointInterval
    maxEdges := h.maxEdges }

-- ============================================================
-- 物化与重放距离（良基递归，不依赖 fuel）
-- ============================================================

/--
从 `k` 沿父链回溯到最近的 checkpoint，再沿原路径经同一 `exec` 折叠回 `k`。
因为良构历史中每条非根边满足 `parent < k`，按 `k` 良基递归天然终止；
对畸形环路（`parent ≥ k`）或缺失字段显式返回 `none`。
-/
def materializeAt {S C E : Type} (exec : S → C → Except E (S × C))
    (nodes : NodeMap S C) (k : NodeId) : Option S :=
  match lookupNode nodes k with
  | none => none
  | some node =>
      match node.checkpoint with
      | some ws => some ws
      | none =>
          match node.parent, node.record with
          | some p, some cmd =>
              if _h : p < k then
                match materializeAt exec nodes p with
                | none => none
                | some parentWs =>
                    match exec parentWs cmd with
                    | .ok (ws, _) => some ws
                    | .error _ => none
              else none
          | _, _ => none
termination_by k

/--
计算物化节点 `k` 需要重放的边数（遇到 checkpoint 为 0，每向上跨越一条无 checkpoint 边加 1）。
-/
def replayStepsAt {S C : Type} (nodes : NodeMap S C) (k : NodeId) : Option Nat :=
  match lookupNode nodes k with
  | none => none
  | some node =>
      match node.checkpoint with
      | some _ => some 0
      | none =>
          match node.parent with
          | some p =>
              if _h : p < k then
                (replayStepsAt nodes p).map (· + 1)
              else none
          | none => none
termination_by k

/-- 物化任意存活节点的状态；已裁剪或不存在的节点返回 `unknownNode`。 -/
def stateAt {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) (k : NodeId) : Except (HistoryError E) S :=
  match lookupNode h.nodes k with
  | none => .error (.unknownNode k)
  | some _ =>
      match materializeAt exec h.nodes k with
      | some ws => .ok ws
      | none => .error (.materializeFailed k)

-- ============================================================
-- Squash（年龄窗口压缩与 frontier 物化）
-- ============================================================

/-- 对单个保留节点 `k` 做 frontier 检查：若无父节点或父节点 `< newBase`，先物化 checkpoint 再提升为新根。 -/
def fixFrontierOne {S C E : Type} (exec : S → C → Except E (S × C))
    (newBase : NodeId) (nodes : NodeMap S C) (k : NodeId) : NodeMap S C :=
  match lookupNode nodes k with
  | none => nodes
  | some node =>
      let isFrontier :=
        match node.parent with
        | none => true
        | some p => decide (p < newBase)
      if isFrontier then
        let ws :=
          match node.checkpoint with
          | some s => some s
          | none => materializeAt exec nodes k
        putNode nodes k { node with parent := none, record := none, checkpoint := ws }
      else
        nodes

/-- 依次对 `[k, k + count)` 区间内的节点执行 `fixFrontierOne`。 -/
def fixFrontierLoop {S C E : Type} (exec : S → C → Except E (S × C))
    (newBase : NodeId) : NodeId → Nat → NodeMap S C → NodeMap S C
  | _, 0, nodes => nodes
  | k, n + 1, nodes =>
      fixFrontierLoop exec newBase (k + 1) n (fixFrontierOne exec newBase nodes k)

/--
年龄窗口压缩（§12.3）：
当 `seq - rootSeq > maxEdges` 时，将窗口收紧至 `[seq - maxEdges + 1, seq]`，
先物化全部 frontier 节点，再删除旧节点。
-/
def squash {S C E : Type} (exec : S → C → Except E (S × C)) (h : History S C) : History S C :=
  if h.seq - h.rootSeq ≤ h.maxEdges then
    h
  else
    let newBase := h.seq - h.maxEdges + 1
    let fixed := fixFrontierLoop exec newBase newBase (h.seq + 1 - newBase) h.nodes
    let pruned := dropBefore fixed newBase
    { h with nodes := pruned, rootSeq := newBase }

-- ============================================================
-- 写入与游标导航
-- ============================================================

/-- 追加一条已解析边并推进 `cursor`/`seq`/`present`（未执行 `squash`）。 -/
def commitRaw {S C : Type} (h : History S C) (cmd : C) (newWs : S)
    (label : Option String := none) : History S C :=
  let newSeq := h.seq + 1
  let nodesAfterFork :=
    if h.cursor ≠ h.seq then
      match lookupNode h.nodes h.cursor with
      | some curNode =>
          let cp := match curNode.checkpoint with
            | some s => some s
            | none => some h.present
          putNode h.nodes h.cursor { curNode with checkpoint := cp }
      | none => h.nodes
    else
      h.nodes
  let cp := if newSeq % h.checkpointInterval = 0 then some newWs else none
  let node : TreeNode S C :=
    { parent := some h.cursor
      record := some cmd
      checkpoint := cp
      label := label }
  { h with
    nodes := putNode nodesAfterFork newSeq node
    cursor := newSeq
    seq := newSeq
    present := newWs }

/-- 追加已解析边并触发年龄窗口 `squash`。 -/
def commit {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) (cmd : C) (newWs : S) (label : Option String := none) : History S C :=
  squash exec (commitRaw h cmd newWs label)

/-- 检查可选的乐观锁 version pin。 -/
def checkPin {S C E : Type} (h : History S C) (pin : Option NodeId) :
    Except (HistoryError E) Unit :=
  match pin with
  | none => .ok ()
  | some p =>
      if p = h.cursor then .ok ()
      else .error (.stalePin p h.cursor)

/-- 统一命令写入口：校验 pin → 执行命令获取已解析记录 → 提交并 squash。 -/
def run {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) (cmd : C) (pin : Option NodeId := none)
    (label : Option String := none) : Except (HistoryError E) (History S C) := do
  checkPin h pin
  match exec h.present cmd with
  | .error e => .error (.execFailed e)
  | .ok (newWs, resolved) => .ok (commit exec h resolved newWs label)

/-- 移动游标至 `target` 并重物化 `present`。 -/
def moveCursor {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) (target : NodeId) : Except (HistoryError E) (History S C) :=
  match materializeAt exec h.nodes target with
  | some ws => .ok { h with cursor := target, present := ws }
  | none => .error (.materializeFailed target)

/-- 按全局 `seq` 序向左移一步（Vim `g-` 语义）。 -/
def undo {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) : Except (HistoryError E) (History S C) :=
  if h.cursor > h.rootSeq then
    moveCursor exec h (h.cursor - 1)
  else
    .error .nothingToUndo

/-- 按全局 `seq` 序向右移一步（Vim `g+` 语义）。 -/
def redo {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) : Except (HistoryError E) (History S C) :=
  if h.cursor < h.seq then
    moveCursor exec h (h.cursor + 1)
  else
    .error .nothingToRedo

-- ============================================================
-- 持久化恢复（restore）
-- ============================================================

/-- 检查节点表键唯一性。 -/
def checkUniqueKeys {S C E : Type} : NodeMap S C → Except (HistoryError E) Unit
  | [] => .ok ()
  | (k, _) :: rest =>
      match lookupNode rest k with
      | some _ => .error (.duplicateNodeId k)
      | none => checkUniqueKeys rest

/-- 检查节点表所有条目均落在 `[rootSeq, seq]` 窗口内。 -/
def checkEntriesInWindow {S C E : Type} (rootSeq seq : NodeId) :
    NodeMap S C → Except (HistoryError E) Unit
  | [] => .ok ()
  | (k, _) :: rest =>
      if rootSeq ≤ k ∧ k ≤ seq then
        checkEntriesInWindow rootSeq seq rest
      else
        .error (.nonDenseWindow rootSeq seq)

/--
检查 `[k, k + count)` 区间内每个序号均在册，且满足节点结构约束：
- 根节点（初始根与全部 squash frontier 根）：`record = none` 且必有 `checkpoint`；
- 非根节点：`rootSeq ≤ parent < k`（无环且父节点在窗内）且必有 `record`。
-/
def checkDenseAndNodes {S C E : Type} (rootSeq seq : NodeId) (nodes : NodeMap S C) :
    NodeId → Nat → Except (HistoryError E) Unit
  | _, 0 => .ok ()
  | k, n + 1 =>
      match lookupNode nodes k with
      | none => .error (.nonDenseWindow rootSeq seq)
      | some node =>
          match node.parent with
          | none =>
              if node.checkpoint.isNone then
                .error (.missingRootCheckpoint k)
              else if node.record.isSome then
                .error (.invalidRootRecord k)
              else
                checkDenseAndNodes rootSeq seq nodes (k + 1) n
          | some p =>
              if ¬ (rootSeq ≤ p ∧ p < k) then
                .error (.invalidParent k p)
              else if node.record.isNone then
                .error (.missingEdgeRecord k)
              else
                checkDenseAndNodes rootSeq seq nodes (k + 1) n

/--
从持久化快照恢复 `History`：
复检参数、窗口边界、键唯一性、窗口稠密性、全树无环性与全部根/frontier checkpoint，
然后经 `materializeAt` 重派生 `present`。
-/
def restore {S C E : Type} (exec : S → C → Except E (S × C))
    (snap : HistorySnapshot S C) : Except (HistoryError E) (History S C) := do
  if snap.checkpointInterval = 0 then
    .error (.invalidCheckpointInterval snap.checkpointInterval)
  else if snap.maxEdges = 0 then
    .error (.invalidMaxEdges snap.maxEdges)
  else if ¬ (snap.rootSeq ≤ snap.cursor ∧ snap.cursor ≤ snap.seq) then
    .error (.invalidWindow snap.rootSeq snap.cursor snap.seq)
  else
    checkUniqueKeys snap.nodes
    checkEntriesInWindow snap.rootSeq snap.seq snap.nodes
    checkDenseAndNodes snap.rootSeq snap.seq snap.nodes snap.rootSeq (snap.seq + 1 - snap.rootSeq)
    match materializeAt exec snap.nodes snap.cursor with
    | none => .error (.materializeFailed snap.cursor)
    | some ws =>
        .ok
          { nodes := snap.nodes
            cursor := snap.cursor
            seq := snap.seq
            rootSeq := snap.rootSeq
            present := ws
            checkpointInterval := snap.checkpointInterval
            maxEdges := snap.maxEdges }

end History
end NeumeCore
