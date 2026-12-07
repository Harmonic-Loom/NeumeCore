import NeumeCore.Editing.History

/-!
# NeumeCore.HistoryLaws

泛型分支历史引擎（`NeumeCore.History`）的形式化不变量与定理证明：
1. `NodeMap` 代数与键唯一性保持。
2. `History.Valid`（窗口稠密性、无环父链、语义忠实性、分叉与周期 checkpoint、容量界）。
3. `materializeAt_sound` / `stateAt_live` / `stateAt_cursor_eq_present`（§12.6 重放等价）。
4. `replayStepsAt_le_mod` / `replayStepsAt_lt_interval`（§12.3 任意节点至多回溯 `< checkpointInterval` 边）。
5. `undo` / `redo`（Vim `g-`/`g+`）有效性、比特级往返与全窗口无遗漏遍历（含 `nodes_length_eq`）。
6. `commitRaw` / `squash` / `commit` / `run` 不变量保持、frontier 根提升与幸存节点保义。
7. `restore_toSnapshot`（完整往返）与 `restore_sound`（反序列化复检充要性）。
-/

set_option autoImplicit false

namespace NeumeCore.History

-- ============================================================
-- 1. NodeMap 代数引理
-- ============================================================

theorem lookupNode_putNode_eq {S C : Type} (nodes : NodeMap S C) (k : Nat) (v : TreeNode S C) :
    lookupNode (putNode nodes k v) k = some v := by
  induction nodes with
  | nil => simp [putNode, lookupNode]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      by_cases h : id = k
      · subst h
        simp [putNode, lookupNode]
      · simp [putNode, lookupNode, h, ih]

theorem lookupNode_putNode_ne {S C : Type} (nodes : NodeMap S C) {j k : Nat}
    (v : TreeNode S C) (hne : j ≠ k) :
    lookupNode (putNode nodes k v) j = lookupNode nodes j := by
  induction nodes with
  | nil =>
      have hkj : k ≠ j := Ne.symm hne
      simp [putNode, lookupNode, hkj]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      by_cases hik : id = k
      · subst hik
        have hkj : id ≠ j := Ne.symm hne
        simp [putNode, lookupNode, hkj]
      · by_cases hij : id = j
        · subst hij
          simp [putNode, lookupNode, hik]
        · simp [putNode, lookupNode, hik, hij, ih]

theorem lookupNode_dropBefore_ge {S C : Type} (nodes : NodeMap S C) {base k : Nat}
    (hge : base ≤ k) :
    lookupNode (dropBefore nodes base) k = lookupNode nodes k := by
  induction nodes with
  | nil => simp [dropBefore, lookupNode]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      dsimp only [NodeId] at id
      by_cases hbi : base ≤ id
      · by_cases hik : id = k
        · subst hik
          simp [dropBefore, lookupNode, hbi]
        · simp [dropBefore, lookupNode, hbi, hik]
          exact ih
      · have hik : id ≠ k := by omega
        simp [dropBefore, lookupNode, hbi, hik]
        exact ih

theorem lookupNode_dropBefore_lt {S C : Type} (nodes : NodeMap S C) {base k : Nat}
    (hlt : k < base) :
    lookupNode (dropBefore nodes base) k = none := by
  induction nodes with
  | nil => simp [dropBefore, lookupNode]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      dsimp only [NodeId] at id
      by_cases hbi : base ≤ id
      · have hik : id ≠ k := by omega
        simp [dropBefore, lookupNode, hbi, hik]
        exact ih
      · simp [dropBefore, hbi]
        exact ih

theorem lookupNode_isSome_iff_mem_keys {S C : Type} (nodes : NodeMap S C) (k : Nat) :
    (lookupNode nodes k).isSome ↔ k ∈ nodes.map Prod.fst := by
  induction nodes with
  | nil => simp [lookupNode]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      by_cases h : id = k
      · subst h
        simp [lookupNode]
      · have hki : k ≠ id := Ne.symm h
        simp [lookupNode, h, hki, ih]

theorem lookupNode_none_iff_not_mem_keys {S C : Type} (nodes : NodeMap S C) (k : Nat) :
    lookupNode nodes k = none ↔ k ∉ nodes.map Prod.fst := by
  have h := lookupNode_isSome_iff_mem_keys nodes k
  cases hlk : lookupNode nodes k <;> simp_all

theorem putNode_mem_keys_iff {S C : Type} (nodes : NodeMap S C) (k j : Nat) (v : TreeNode S C) :
    j ∈ (putNode nodes k v).map Prod.fst ↔ j = k ∨ j ∈ nodes.map Prod.fst := by
  rw [← lookupNode_isSome_iff_mem_keys, ← lookupNode_isSome_iff_mem_keys]
  by_cases hjk : j = k
  · subst hjk
    simp [lookupNode_putNode_eq]
  · simp [lookupNode_putNode_ne nodes v hjk, hjk]

theorem putNode_keys_nodup {S C : Type} (nodes : NodeMap S C) (k : Nat) (v : TreeNode S C)
    (hnd : (nodes.map Prod.fst).Nodup) :
    ((putNode nodes k v).map Prod.fst).Nodup := by
  induction nodes with
  | nil => simp [putNode]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hnd_tl⟩
      by_cases hik : id = k
      · subst hik
        simp [putNode, List.nodup_cons, hnotmem, hnd_tl]
      · simp only [putNode, hik, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_tl⟩
        intro hmem
        rw [putNode_mem_keys_iff] at hmem
        rcases hmem with hEq | hIn
        · exact hik hEq
        · exact hnotmem hIn

theorem dropBefore_keys_nodup {S C : Type} (nodes : NodeMap S C) (base : Nat)
    (hnd : (nodes.map Prod.fst).Nodup) :
    ((dropBefore nodes base).map Prod.fst).Nodup := by
  induction nodes with
  | nil => simp [dropBefore]
  | cons hd tl ih =>
      rcases hd with ⟨id, node⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hnd_tl⟩
      by_cases hbi : base ≤ id
      · simp only [dropBefore, List.filter_cons, decide_eq_true hbi, ↓reduceIte,
          List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_tl⟩
        intro hmem
        change id ∈ (dropBefore tl base).map Prod.fst at hmem
        rw [← lookupNode_isSome_iff_mem_keys, lookupNode_dropBefore_ge tl hbi,
          lookupNode_isSome_iff_mem_keys] at hmem
        exact hnotmem hmem
      · simp only [dropBefore, List.filter_cons, decide_eq_false hbi, Bool.false_eq_true,
          ↓reduceIte]
        exact ih hnd_tl

-- ============================================================
-- 2. 执行重放契约与核心不变量
-- ============================================================

/--
命令执行函数的重放一致性契约（§12.4 纪律 1 & 3）：
若 live 执行 `exec s cmd` 成功返回 `(s', resolved)`，
则在原状态 `s` 上重放已解析命令 `resolved` 必确定性地产生同一目标状态 `s'`。
-/
def ReplayConsistent {S C E : Type} (exec : S → C → Except E (S × C)) : Prop :=
  ∀ s cmd s' resolved,
    exec s cmd = .ok (s', resolved) →
    ∃ resolved', exec s resolved = .ok (s', resolved')

/--
单个存活节点在给定窗口下界 `rootSeq`、checkpoint 周期 `interval` 与节点表 `nodes` 下的合法性。
-/
def NodeValidAt {S C E : Type} (exec : S → C → Except E (S × C)) (sem : Nat → S)
    (rootSeq interval : Nat) (nodes : NodeMap S C) (k : Nat) (node : TreeNode S C) : Prop :=
  (∀ ws, node.checkpoint = some ws → ws = sem k) ∧
  (match node.parent with
   | none =>
       node.record = none ∧ node.checkpoint = some (sem k)
   | some p =>
       rootSeq ≤ p ∧ p < k ∧
       (∃ cmd r', node.record = some cmd ∧ exec (sem p) cmd = .ok (sem k, r')) ∧
       (k = p + 1 ∨ ∃ pnode, lookupNode nodes p = some pnode ∧ pnode.checkpoint.isSome)) ∧
  (k % interval = 0 → node.checkpoint.isSome)

/--
`squash` 之前的历史合法性（含除窗口容量上界外的全部结构、语义与 checkpoint 间距不变量）。
-/
structure PreSquashValid {S C E : Type} (exec : S → C → Except E (S × C))
    (sem : Nat → S) (h : History S C) : Prop where
  interval_pos : 0 < h.checkpointInterval
  maxEdges_pos : 0 < h.maxEdges
  window_bounds : h.rootSeq ≤ h.cursor ∧ h.cursor ≤ h.seq
  present_eq : h.present = sem h.cursor
  keys_nodup : (h.nodes.map Prod.fst).Nodup
  dense_domain : ∀ k, (lookupNode h.nodes k).isSome ↔ h.rootSeq ≤ k ∧ k ≤ h.seq
  node_valid : ∀ k node, lookupNode h.nodes k = some node →
    NodeValidAt exec sem h.rootSeq h.checkpointInterval h.nodes k node

/--
完整的历史合法性不变量：在 `PreSquashValid` 之上额外满足窗口容量界 `seq - rootSeq ≤ maxEdges`。
-/
structure Valid {S C E : Type} (exec : S → C → Except E (S × C))
    (sem : Nat → S) (h : History S C) : Prop extends PreSquashValid exec sem h where
  window_bounded : h.seq - h.rootSeq ≤ h.maxEdges

-- ============================================================
-- 3. 物化忠实性与 §12.6 重放等价定理
-- ============================================================

theorem materializeAt_sound_core {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {rootSeq seq interval : Nat} {nodes : NodeMap S C}
    (hdense : ∀ j, (lookupNode nodes j).isSome ↔ rootSeq ≤ j ∧ j ≤ seq)
    (hnodes : ∀ j node, lookupNode nodes j = some node →
      NodeValidAt exec sem rootSeq interval nodes j node) :
    ∀ k, rootSeq ≤ k → k ≤ seq → materializeAt exec nodes k = some (sem k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hlo hhi
      have hsome : (lookupNode nodes k).isSome := (hdense k).2 ⟨hlo, hhi⟩
      cases hlk : lookupNode nodes k with
      | none =>
          rw [hlk] at hsome
          simp at hsome
      | some node =>
          have hnv := hnodes k node hlk
          rcases hnv with ⟨hcp, hpar, _hper⟩
          rw [materializeAt]
          simp only [hlk]
          cases hncp : node.checkpoint with
          | some ws =>
              simp [hcp ws hncp]
          | none =>
              cases hnp : node.parent with
              | none =>
                  rw [hnp] at hpar
                  rcases hpar with ⟨_, hcpSome⟩
                  rw [hncp] at hcpSome
                  cases hcpSome
              | some p =>
                  rw [hnp] at hpar
                  rcases hpar with ⟨hplo, hplt, ⟨cmd, r', hrec, hexec⟩, _hfork⟩
                  have hp_le : p ≤ seq := Nat.le_trans (Nat.le_of_lt hplt) hhi
                  have hp_ih : materializeAt exec nodes p = some (sem p) :=
                    ih p hplt hplo hp_le
                  simp [hrec, hplt, hp_ih, hexec]

theorem materializeAt_sound {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h)
    {k : Nat} (hlo : h.rootSeq ≤ k) (hhi : k ≤ h.seq) :
    materializeAt exec h.nodes k = some (sem k) :=
  materializeAt_sound_core hv.dense_domain hv.node_valid k hlo hhi

theorem stateAt_live {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    {k : Nat} (hlo : h.rootSeq ≤ k) (hhi : k ≤ h.seq) :
    stateAt exec h k = .ok (sem k) := by
  have hsome : (lookupNode h.nodes k).isSome := (hv.dense_domain k).2 ⟨hlo, hhi⟩
  cases hlk : lookupNode h.nodes k with
  | none =>
      rw [hlk] at hsome
      simp at hsome
  | some node =>
      simp [stateAt, hlk, materializeAt_sound hv.toPreSquashValid hlo hhi]

theorem stateAt_unknown {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    {k : Nat} (hout : k < h.rootSeq ∨ h.seq < k) :
    stateAt exec h k = .error (.unknownNode k) := by
  have hnone : lookupNode h.nodes k = none := by
    cases hlk : lookupNode h.nodes k with
    | none => rfl
    | some _ =>
        have hmem : (lookupNode h.nodes k).isSome := by simp [hlk]
        have ⟨hlo, hhi⟩ := (hv.dense_domain k).1 hmem
        rcases hout with hlt | hgt
        · exact absurd hlo (Nat.not_le.mpr hlt)
        · exact absurd hhi (Nat.not_le.mpr hgt)
  simp [stateAt, hnone]

/-- §12.6 核心性质：`present` 永远等于从最近 checkpoint 经同一 `exec` 重放当前游标的结果。 -/
theorem stateAt_cursor_eq_present {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h) :
    stateAt exec h h.cursor = .ok h.present := by
  rw [stateAt_live hv hv.window_bounds.1 hv.window_bounds.2, hv.present_eq]

/-- 窗口最左端 `rootSeq` 必为根节点（`parent = none`、`record = none`）且持有精确 checkpoint。 -/
theorem rootSeq_is_checkpoint {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h) :
    ∃ node,
      lookupNode h.nodes h.rootSeq = some node ∧
      node.parent = none ∧
      node.record = none ∧
      node.checkpoint = some (sem h.rootSeq) := by
  have hle : h.rootSeq ≤ h.seq := Nat.le_trans hv.window_bounds.1 hv.window_bounds.2
  have hsome : (lookupNode h.nodes h.rootSeq).isSome := (hv.dense_domain h.rootSeq).2 ⟨Nat.le_refl _, hle⟩
  cases hlk : lookupNode h.nodes h.rootSeq with
  | none => rw [hlk] at hsome; simp at hsome
  | some node =>
      have hnv := hv.node_valid h.rootSeq node hlk
      rcases hnv with ⟨_hcp, hpar, _hper⟩
      cases hnp : node.parent with
      | none =>
          rw [hnp] at hpar
          exact ⟨node, rfl, hnp, hpar.1, hpar.2⟩
      | some p =>
          rw [hnp] at hpar
          exact absurd (Nat.lt_of_le_of_lt hpar.1 hpar.2.1) (Nat.lt_irrefl _)

-- ============================================================
-- 4. Checkpoint 重放距离上界定理（§12.3）
-- ============================================================

private theorem mod_succ_of_ne_zero {p interval : Nat} (hi : 0 < interval)
    (hne : (p + 1) % interval ≠ 0) :
    (p + 1) % interval = p % interval + 1 := by
  have hlt : p % interval < interval := Nat.mod_lt p hi
  by_cases h1 : 1 < interval
  · have hmod_add : (p + 1) % interval = (p % interval + 1) % interval := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
    rw [hmod_add]
    by_cases hwrap : p % interval + 1 < interval
    · exact Nat.mod_eq_of_lt hwrap
    · have heq : p % interval + 1 = interval := by omega
      rw [heq, Nat.mod_self] at hmod_add
      exact absurd hmod_add hne
  · have hint1 : interval = 1 := by omega
    rw [hint1] at hne
    exact absurd (Nat.mod_one (p + 1)) hne

/--
精确定界：任意存活节点 `k` 的重放边数 `d` 满足 `d ≤ k % checkpointInterval`。
这是跨越任意分叉与任意 `squash` 的精确归纳不变量。
-/
theorem replayStepsAt_le_mod {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h) :
    ∀ k, h.rootSeq ≤ k → k ≤ h.seq →
      ∃ d, replayStepsAt h.nodes k = some d ∧ d ≤ k % h.checkpointInterval := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hlo hhi
      have hsome : (lookupNode h.nodes k).isSome := (hv.dense_domain k).2 ⟨hlo, hhi⟩
      cases hlk : lookupNode h.nodes k with
      | none =>
          rw [hlk] at hsome
          simp at hsome
      | some node =>
          have hnv := hv.node_valid k node hlk
          rcases hnv with ⟨_hcp, hpar, hper⟩
          rw [replayStepsAt]
          simp only [hlk]
          cases hncp : node.checkpoint with
          | some _ =>
              exact ⟨0, rfl, Nat.zero_le _⟩
          | none =>
              have hmod_ne : k % h.checkpointInterval ≠ 0 := by
                intro hzero
                have his := hper hzero
                rw [hncp] at his
                simp at his
              have hmod_pos : 0 < k % h.checkpointInterval := Nat.pos_of_ne_zero hmod_ne
              cases hnp : node.parent with
              | none =>
                  rw [hnp] at hpar
                  rcases hpar with ⟨_, hcpSome⟩
                  rw [hncp] at hcpSome
                  cases hcpSome
              | some p =>
                  rw [hnp] at hpar
                  rcases hpar with ⟨hplo, hplt, _hrec, hfork⟩
                  rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
                  · -- 连续边 `k = p + 1`
                    have hp_le : p ≤ h.seq := Nat.le_trans (Nat.le_of_lt hplt) hhi
                    rcases ih p hplt hplo hp_le with ⟨dp, hpreplay, hple⟩
                    refine ⟨dp + 1, ?_, ?_⟩
                    · simp [hplt, hpreplay]
                    · have hne' : (p + 1) % h.checkpointInterval ≠ 0 := by
                        rw [← hsucc]; exact hmod_ne
                      have hstep := mod_succ_of_ne_zero hv.interval_pos hne'
                      rw [hsucc, hstep]
                      exact Nat.succ_le_succ hple
                  · -- 分叉边：父节点 `p` 自身带有 checkpoint，因此父节点重放步数为 0
                    cases hpcp_val : pnode.checkpoint with
                    | none =>
                        rw [hpcp_val] at hpcp
                        simp at hpcp
                    | some _ =>
                        have hpreplay : replayStepsAt h.nodes p = some 0 := by
                          rw [replayStepsAt]
                          simp [hplk, hpcp_val]
                        refine ⟨1, ?_, ?_⟩
                        · simp [hplt, hpreplay]
                        · exact hmod_pos

/-- §12.3 复杂度承诺：任意存活节点到最近 checkpoint 的重放边数严格小于 `checkpointInterval`。 -/
theorem replayStepsAt_lt_interval {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    {k : Nat} (hlo : h.rootSeq ≤ k) (hhi : k ≤ h.seq) :
    ∃ d, replayStepsAt h.nodes k = some d ∧ d < h.checkpointInterval := by
  rcases replayStepsAt_le_mod hv.toPreSquashValid k hlo hhi with ⟨d, hrep, hle⟩
  exact ⟨d, hrep, Nat.lt_of_le_of_lt hle (Nat.mod_lt k hv.interval_pos)⟩

-- ============================================================
-- 5. 节点计数定理（精确窗口长度）
-- ============================================================

private theorem length_eq_range_count_aux :
    ∀ (n a : Nat) (l : List Nat),
      l.Nodup →
      (∀ k, k ∈ l ↔ a ≤ k ∧ k < a + n) →
      l.length = n := by
  intro n
  induction n with
  | zero =>
      intro a l _ hiff
      cases l with
      | nil => rfl
      | cons x xs =>
          have hx := (hiff x).1 (by simp)
          omega
  | succ n ih =>
      intro a l hnd hiff
      have ha_mem : a ∈ l := (hiff a).2 ⟨Nat.le_refl a, by omega⟩
      have hlen_erase : (l.erase a).length + 1 = l.length := by
        have := List.length_erase_of_mem ha_mem
        have hpos : 0 < l.length := List.length_pos_of_mem ha_mem
        omega
      have hnd_erase : (l.erase a).Nodup := hnd.erase a
      have hiff_erase : ∀ k, k ∈ l.erase a ↔ a + 1 ≤ k ∧ k < (a + 1) + n := by
        intro k
        rw [hnd.mem_erase_iff, hiff k]
        omega
      have hsub := ih (a + 1) (l.erase a) hnd_erase hiff_erase
      omega

/-- 窗口内节点总数精确等于 `seq - rootSeq + 1`（对应测试 `length(walked) == map_size(h.nodes)`）。 -/
theorem nodes_length_eq {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h) :
    h.nodes.length = h.seq - h.rootSeq + 1 := by
  have hmaplen : (h.nodes.map Prod.fst).length = h.nodes.length := List.length_map ..
  rw [← hmaplen]
  apply length_eq_range_count_aux (h.seq - h.rootSeq + 1) h.rootSeq (h.nodes.map Prod.fst) hv.keys_nodup
  intro k
  rw [← lookupNode_isSome_iff_mem_keys, hv.dense_domain k]
  have hle : h.rootSeq ≤ h.seq := Nat.le_trans hv.window_bounds.1 hv.window_bounds.2
  dsimp only [NodeId] at hle ⊢
  omega

-- ============================================================
-- 6. 构造有效性（new / newChecked）
-- ============================================================

theorem new_valid {S C E : Type} (exec : S → C → Except E (S × C))
    (ws : S) {interval maxEdges : Nat} (hi : 0 < interval) (hm : 0 < maxEdges) :
    Valid exec (fun _ => ws) (new (C := C) ws interval maxEdges) := by
  refine
    { interval_pos := hi
      maxEdges_pos := hm
      window_bounds := ⟨Nat.le_refl 0, Nat.le_refl 0⟩
      present_eq := rfl
      keys_nodup := by simp [new]
      dense_domain := ?_
      node_valid := ?_
      window_bounded := by simp [new] }
  · intro k
    simp only [new, lookupNode]
    by_cases hk : 0 = k
    · subst hk; simp
    · have hk' : k ≠ 0 := Ne.symm hk
      simp [hk, hk']
  · intro k node hlk
    simp only [new, lookupNode] at hlk
    by_cases hk : 0 = k
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at hlk
      subst hlk
      refine ⟨?_, ?_, ?_⟩
      · intro w hw; cases hw; rfl
      · exact ⟨rfl, rfl⟩
      · intro _; simp
    · simp [hk] at hlk

theorem newChecked_valid {S C E : Type} (exec : S → C → Except E (S × C))
    (ws : S) {interval maxEdges : Nat} {h : History S C}
    (hok : newChecked (E := E) (C := C) ws interval maxEdges = .ok h) :
    Valid exec (fun _ => ws) h := by
  unfold newChecked at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hok
      rename_i hi hm
      exact new_valid exec ws (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hm)

-- ============================================================
-- 7. Vim g- / g+ 游标导航、往返与全遍历定理
-- ============================================================

theorem undo_valid {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    (hgt : h.cursor > h.rootSeq) :
    ∃ h', undo exec h = .ok h' ∧
      h' = { h with cursor := h.cursor - 1, present := sem (h.cursor - 1) } ∧
      Valid exec sem h' := by
  have hcur_le_seq : h.cursor ≤ h.seq := hv.window_bounds.2
  have hlo : h.rootSeq ≤ h.cursor - 1 := Nat.le_sub_of_add_le hgt
  have hhi : h.cursor - 1 ≤ h.seq := Nat.le_trans (Nat.sub_le h.cursor 1) hcur_le_seq
  have hmat := materializeAt_sound hv.toPreSquashValid hlo hhi
  refine ⟨{ h with cursor := h.cursor - 1, present := sem (h.cursor - 1) }, ?_, rfl, ?_⟩
  · simp [undo, hgt, moveCursor, hmat]
  · exact
      { interval_pos := hv.interval_pos
        maxEdges_pos := hv.maxEdges_pos
        window_bounds := ⟨hlo, hhi⟩
        present_eq := rfl
        keys_nodup := hv.keys_nodup
        dense_domain := hv.dense_domain
        node_valid := hv.node_valid
        window_bounded := hv.window_bounded }

theorem undo_at_root {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (_hv : Valid exec sem h)
    (hat : h.cursor = h.rootSeq) :
    undo exec h = .error .nothingToUndo := by
  simp [undo, hat]

theorem redo_valid {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    (hlt : h.cursor < h.seq) :
    ∃ h', redo exec h = .ok h' ∧
      h' = { h with cursor := h.cursor + 1, present := sem (h.cursor + 1) } ∧
      Valid exec sem h' := by
  have hlo : h.rootSeq ≤ h.cursor + 1 := Nat.le_trans hv.window_bounds.1 (Nat.le_succ h.cursor)
  have hhi : h.cursor + 1 ≤ h.seq := hlt
  have hmat := materializeAt_sound hv.toPreSquashValid hlo hhi
  refine ⟨{ h with cursor := h.cursor + 1, present := sem (h.cursor + 1) }, ?_, rfl, ?_⟩
  · simp [redo, hlt, moveCursor, hmat]
  · exact
      { interval_pos := hv.interval_pos
        maxEdges_pos := hv.maxEdges_pos
        window_bounds := ⟨hlo, hhi⟩
        present_eq := rfl
        keys_nodup := hv.keys_nodup
        dense_domain := hv.dense_domain
        node_valid := hv.node_valid
        window_bounded := hv.window_bounded }

theorem redo_at_seq {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (_hv : Valid exec sem h)
    (hat : h.cursor = h.seq) :
    redo exec h = .error .nothingToRedo := by
  simp [redo, hat]

/-- `undo` 后紧接 `redo` 逐字段精确还原原历史（包括 `present`）。 -/
theorem undo_redo_roundtrip {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h h₁ : History S C} (hv : Valid exec sem h)
    (hundo : undo exec h = .ok h₁) :
    redo exec h₁ = .ok h := by
  by_cases hgt : h.cursor > h.rootSeq
  · rcases undo_valid hv hgt with ⟨h', hEq, hdef, hv'⟩
    rw [hEq] at hundo
    cases hundo
    have hlt' : h₁.cursor < h₁.seq := by
      rw [hdef]
      have hle := hv.window_bounds.2
      dsimp only [NodeId] at hgt hle ⊢
      omega
    rcases redo_valid hv' hlt' with ⟨h₂, hredo, hdef₂, _⟩
    rw [hredo]
    congr 1
    rw [hdef₂, hdef]
    have hcur : h.cursor - 1 + 1 = h.cursor := by
      dsimp only [NodeId] at hgt ⊢; omega
    have hpres := hv.present_eq
    cases h
    simp only [hcur] at hpres ⊢
    rw [hpres]
  · simp [undo, hgt] at hundo

/-- `redo` 后紧接 `undo` 逐字段精确还原原历史（包括 `present`）。 -/
theorem redo_undo_roundtrip {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h h₁ : History S C} (hv : Valid exec sem h)
    (hredo : redo exec h = .ok h₁) :
    undo exec h₁ = .ok h := by
  by_cases hlt : h.cursor < h.seq
  · rcases redo_valid hv hlt with ⟨h', hEq, hdef, hv'⟩
    rw [hEq] at hredo
    cases hredo
    have hgt' : h₁.cursor > h₁.rootSeq := by
      rw [hdef]
      have hle := hv.window_bounds.1
      dsimp only [NodeId] at hlt hle ⊢
      omega
    rcases undo_valid hv' hgt' with ⟨h₂, hundo, hdef₂, _⟩
    rw [hundo]
    congr 1
    rw [hdef₂, hdef]
    have hcur : h.cursor + 1 - 1 = h.cursor := Nat.add_sub_cancel h.cursor 1
    have hpres := hv.present_eq
    cases h
    simp only [hcur] at hpres ⊢
    rw [hpres]
  · simp [redo, hlt] at hredo

/-- 连续执行 `n` 次 `undo`，记录沿途访问的全部 `(cursor, present)` 轨迹。 -/
def undoSweep {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) : Nat → Except (HistoryError E) (History S C × List (NodeId × S))
  | 0 => .ok (h, [(h.cursor, h.present)])
  | n + 1 => do
      let h1 ← undo exec h
      let (hEnd, rest) ← undoSweep exec h1 n
      .ok (hEnd, (h.cursor, h.present) :: rest)

private theorem undoSweep_preserves_rootSeq {S C E : Type} {exec : S → C → Except E (S × C)} :
    ∀ (m : Nat) (x y : History S C) (tr : List (NodeId × S)),
      undoSweep exec x m = .ok (y, tr) → y.rootSeq = x.rootSeq := by
  intro m
  induction m with
  | zero =>
      intro x y tr hEq
      simp [undoSweep] at hEq
      rw [hEq.1]
  | succ m ihm =>
      intro x y tr hEq
      simp only [undoSweep, bind, Except.bind] at hEq
      cases hu : undo exec x with
      | error e => rw [hu] at hEq; cases hEq
      | ok x1 =>
          rw [hu] at hEq
          dsimp only at hEq
          cases hs : undoSweep exec x1 m with
          | error e => rw [hs] at hEq; cases hEq
          | ok res =>
              rcases res with ⟨y1, tr1⟩
              rw [hs] at hEq
              cases hEq
              have hx1 : x1.rootSeq = x.rootSeq := by
                unfold undo at hu
                split at hu
                · unfold moveCursor at hu
                  cases hm : materializeAt exec x.nodes (x.cursor - 1) with
                  | none => rw [hm] at hu; cases hu
                  | some w => rw [hm] at hu; cases hu; rfl
                · cases hu
              rw [ihm x1 _ tr1 hs, hx1]

/-- 连续 `n` 步 `undo`（`n ≤ cursor - rootSeq`）严格按 `cursor, cursor - 1, ..., cursor - n` 访问。 -/
theorem undoSweep_sound {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} :
    ∀ (n : Nat) (h : History S C),
      Valid exec sem h →
      n ≤ h.cursor - h.rootSeq →
      ∃ hEnd trace,
        undoSweep exec h n = .ok (hEnd, trace) ∧
        Valid exec sem hEnd ∧
        hEnd.cursor = h.cursor - n ∧
        hEnd.present = sem (h.cursor - n) ∧
        trace.length = n + 1 ∧
        (trace.map Prod.fst).Nodup ∧
        ∀ p, p ∈ trace ↔ ∃ k, h.cursor - n ≤ k ∧ k ≤ h.cursor ∧ p = (k, sem k) := by
  intro n
  induction n with
  | zero =>
      intro h hv _
      refine ⟨h, [(h.cursor, h.present)], rfl, hv, Nat.sub_zero h.cursor |>.symm, ?_, rfl, by simp, ?_⟩
      · simpa using hv.present_eq
      · intro p
        constructor
        · intro hp
          simp only [List.mem_singleton] at hp
          exact ⟨h.cursor, Nat.le_refl _, Nat.le_refl _, by rw [hp, hv.present_eq]⟩
        · rintro ⟨k, hlo, hhi, hp⟩
          have hk : k = h.cursor := Nat.le_antisymm hhi hlo
          subst hk
          simp [hp, hv.present_eq]
  | succ n ih =>
      intro h hv hle
      have hroot_le_cur : h.rootSeq ≤ h.cursor := hv.window_bounds.1
      have hgt : h.cursor > h.rootSeq := by
        dsimp only [NodeId] at hle hroot_le_cur ⊢; omega
      rcases undo_valid hv hgt with ⟨h1, hundo, hdef1, hv1⟩
      have h1_cur : h1.cursor = h.cursor - 1 := by rw [hdef1]
      have h1_root : h1.rootSeq = h.rootSeq := by rw [hdef1]
      have hle1 : n ≤ h1.cursor - h1.rootSeq := by
        rw [h1_cur, h1_root]
        dsimp only [NodeId] at hle hroot_le_cur ⊢; omega
      rcases ih h1 hv1 hle1 with ⟨hEnd, rest, hsweep, hvEnd, hcurEnd, hpresEnd, hlen, hnd, hmem⟩
      refine ⟨hEnd, (h.cursor, h.present) :: rest, ?_, hvEnd, ?_, ?_, ?_, ?_, ?_⟩
      · simp [undoSweep, bind, Except.bind, hundo, hsweep]
      · rw [hcurEnd, h1_cur]
        dsimp only [NodeId] at hle hroot_le_cur ⊢; omega
      · rw [hpresEnd, h1_cur]
        congr 1
        dsimp only [NodeId] at hle hroot_le_cur ⊢; omega
      · simp [hlen]
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hin
        rw [List.mem_map] at hin
        rcases hin with ⟨⟨k, s⟩, hkin, hkeq⟩
        simp only at hkeq
        have ⟨k', _, hhi', hpair⟩ := (hmem (k, s)).1 hkin
        cases hpair
        rw [h1_cur] at hhi'
        dsimp only [NodeId] at hhi' hgt hkeq ⊢
        omega
      · intro p
        constructor
        · intro hp
          simp only [List.mem_cons] at hp
          rcases hp with hhd | htl
          · refine ⟨h.cursor, Nat.sub_le _ _, Nat.le_refl _, by rw [hhd, hv.present_eq]⟩
          · rcases (hmem p).1 htl with ⟨k, hlo', hhi', hpair⟩
            rw [h1_cur] at hlo' hhi'
            refine ⟨k, ?_, ?_, hpair⟩
            · dsimp only [NodeId] at hlo' hhi' hgt ⊢; omega
            · dsimp only [NodeId] at hlo' hhi' hgt ⊢; omega
        · rintro ⟨k, hlo', hhi', hpair⟩
          by_cases hk : k = h.cursor
          · subst hk
            simp [hpair, hv.present_eq]
          · apply List.mem_cons_of_mem
            apply (hmem p).2
            refine ⟨k, ?_, ?_, hpair⟩
            · rw [h1_cur]; dsimp only [NodeId] at hlo' hhi' hgt hk ⊢; omega
            · rw [h1_cur]; dsimp only [NodeId] at hlo' hhi' hgt hk ⊢; omega

/-- 从末端 `seq` 做完整 `g-` 清扫：不重不漏访问窗口内全部 `nodes.length` 个状态，停在 `rootSeq`。 -/
theorem undoSweep_full_from_tip {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    (htip : h.cursor = h.seq) :
    ∃ hEnd trace,
      undoSweep exec h (h.seq - h.rootSeq) = .ok (hEnd, trace) ∧
      hEnd.cursor = h.rootSeq ∧
      undo exec hEnd = .error .nothingToUndo ∧
      trace.length = h.nodes.length ∧
      (trace.map Prod.fst).Nodup ∧
      ∀ k, h.rootSeq ≤ k → k ≤ h.seq → (k, sem k) ∈ trace := by
  have hle : h.seq - h.rootSeq ≤ h.cursor - h.rootSeq := by rw [htip]; exact Nat.le_refl _
  rcases undoSweep_sound (h.seq - h.rootSeq) h hv hle with
    ⟨hEnd, trace, hsweep, hvEnd, hcurEnd, _hpresEnd, hlen, hnd, hmem⟩
  have hroot_le_seq : h.rootSeq ≤ h.seq := Nat.le_trans hv.window_bounds.1 hv.window_bounds.2
  have hcur_eq : hEnd.cursor = h.rootSeq := by
    rw [hcurEnd, htip]
    exact Nat.sub_sub_self hroot_le_seq
  have hroot_eq : hEnd.rootSeq = h.rootSeq :=
    undoSweep_preserves_rootSeq (h.seq - h.rootSeq) h hEnd trace hsweep
  refine ⟨hEnd, trace, hsweep, hcur_eq, ?_, ?_, hnd, ?_⟩
  · exact undo_at_root hvEnd (by rw [hcur_eq, hroot_eq])
  · rw [hlen, nodes_length_eq hv.toPreSquashValid]
  · intro k hlo hhi
    apply (hmem (k, sem k)).2
    refine ⟨k, ?_, ?_, rfl⟩
    · rw [htip, Nat.sub_sub_self hroot_le_seq]; exact hlo
    · rw [htip]; exact hhi

-- ============================================================
-- 8. commitRaw、squash、commit 与 run 不变量保持
-- ============================================================

theorem commitRaw_preSquashValid {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h)
    (resolved : C) (newWs : S) (label : Option String)
    (hstep : ∃ r', exec h.present resolved = .ok (newWs, r')) :
    let sem' := fun k => if k = h.seq + 1 then newWs else sem k
    PreSquashValid exec sem' (commitRaw h resolved newWs label) := by
  intro sem'
  let newSeq : Nat := h.seq + 1
  let nodesAfterFork : NodeMap S C :=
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
  let newNode : TreeNode S C :=
    { parent := some h.cursor
      record := some resolved
      checkpoint := if newSeq % h.checkpointInterval = 0 then some newWs else none
      label := label }
  have hcur_some : (lookupNode h.nodes h.cursor).isSome :=
    (hv.dense_domain h.cursor).2 hv.window_bounds
  have hnaf_nodup : (nodesAfterFork.map Prod.fst).Nodup := by
    dsimp only [nodesAfterFork]
    split
    · cases hlk : lookupNode h.nodes h.cursor with
      | none => exact hv.keys_nodup
      | some curNode => exact putNode_keys_nodup h.nodes h.cursor _ hv.keys_nodup
    · exact hv.keys_nodup
  have hnaf_dom : ∀ k, (lookupNode nodesAfterFork k).isSome ↔ h.rootSeq ≤ k ∧ k ≤ h.seq := by
    intro k
    dsimp only [nodesAfterFork]
    split
    · cases hlk : lookupNode h.nodes h.cursor with
      | none => exact hv.dense_domain k
      | some curNode =>
          by_cases hkc : k = h.cursor
          · subst hkc
            simp [lookupNode_putNode_eq, hv.window_bounds]
          · rw [lookupNode_putNode_ne h.nodes _ hkc]
            exact hv.dense_domain k
    · exact hv.dense_domain k
  have hnaf_cur_cp : h.cursor ≠ h.seq →
      ∃ cnode, lookupNode nodesAfterFork h.cursor = some cnode ∧ cnode.checkpoint.isSome := by
    intro hne
    cases hlk : lookupNode h.nodes h.cursor with
    | none =>
        rw [hlk] at hcur_some
        simp at hcur_some
    | some curNode =>
        dsimp only [nodesAfterFork]
        split
        · rw [hlk]
          refine ⟨_, lookupNode_putNode_eq h.nodes h.cursor _, ?_⟩
          cases curNode.checkpoint <;> simp
        · contradiction
  have hnaf_old_cp : ∀ p pnode, lookupNode h.nodes p = some pnode → pnode.checkpoint.isSome →
      ∃ pnode', lookupNode nodesAfterFork p = some pnode' ∧ pnode'.checkpoint.isSome := by
    intro p pnode hplk hpcp
    dsimp only [nodesAfterFork]
    split
    · cases hlk : lookupNode h.nodes h.cursor with
      | none => exact ⟨pnode, hplk, hpcp⟩
      | some curNode =>
          by_cases hpc : p = h.cursor
          · subst hpc
            refine ⟨_, lookupNode_putNode_eq h.nodes h.cursor _, ?_⟩
            cases curNode.checkpoint <;> simp
          · rw [lookupNode_putNode_ne h.nodes _ hpc]
            exact ⟨pnode, hplk, hpcp⟩
    · exact ⟨pnode, hplk, hpcp⟩
  have hnaf_valid : ∀ k node, lookupNode nodesAfterFork k = some node →
      NodeValidAt exec sem h.rootSeq h.checkpointInterval nodesAfterFork k node := by
    intro k node hlk
    dsimp only [nodesAfterFork] at hlk
    split at hlk
    · cases hclk : lookupNode h.nodes h.cursor with
      | none =>
          rw [hclk] at hlk
          have hnv := hv.node_valid k node hlk
          rcases hnv with ⟨hcp, hpar, hper⟩
          refine ⟨hcp, ?_, hper⟩
          cases hnp : node.parent with
          | none => simpa [hnp] using hpar
          | some p =>
              rw [hnp] at hpar
              rcases hpar with ⟨hplo, hplt, hrec, hfork⟩
              refine ⟨hplo, hplt, hrec, ?_⟩
              rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
              · exact Or.inl hsucc
              · exact Or.inr (hnaf_old_cp p pnode hplk hpcp)
      | some curNode =>
          rw [hclk] at hlk
          by_cases hkc : k = h.cursor
          · subst hkc
            rw [lookupNode_putNode_eq] at hlk
            cases hlk
            have hnv := hv.node_valid h.cursor curNode hclk
            rcases hnv with ⟨hcp, hpar, _hper⟩
            refine ⟨?_, ?_, ?_⟩
            · intro ws hws
              cases hccp : curNode.checkpoint with
              | some s =>
                  rw [hccp] at hws
                  cases hws
                  exact hcp ws hccp
              | none =>
                  rw [hccp] at hws
                  cases hws
                  exact hv.present_eq
            · cases hnp : curNode.parent with
              | none =>
                  rw [hnp] at hpar
                  rcases hpar with ⟨hrec, hccp⟩
                  simp [hccp, hrec]
              | some p =>
                  rw [hnp] at hpar
                  rcases hpar with ⟨hplo, hplt, hrec, hfork⟩
                  refine ⟨hplo, hplt, hrec, ?_⟩
                  rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
                  · exact Or.inl hsucc
                  · exact Or.inr (hnaf_old_cp p pnode hplk hpcp)
            · intro _
              cases curNode.checkpoint <;> simp
          · rw [lookupNode_putNode_ne h.nodes _ hkc] at hlk
            have hnv := hv.node_valid k node hlk
            rcases hnv with ⟨hcp, hpar, hper⟩
            refine ⟨hcp, ?_, hper⟩
            cases hnp : node.parent with
            | none => simpa [hnp] using hpar
            | some p =>
                rw [hnp] at hpar
                rcases hpar with ⟨hplo, hplt, hrec, hfork⟩
                refine ⟨hplo, hplt, hrec, ?_⟩
                rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
                · exact Or.inl hsucc
                · exact Or.inr (hnaf_old_cp p pnode hplk hpcp)
    · have hnv := hv.node_valid k node hlk
      rcases hnv with ⟨hcp, hpar, hper⟩
      refine ⟨hcp, ?_, hper⟩
      cases hnp : node.parent with
      | none => simpa [hnp] using hpar
      | some p =>
          rw [hnp] at hpar
          rcases hpar with ⟨hplo, hplt, hrec, hfork⟩
          refine ⟨hplo, hplt, hrec, ?_⟩
          rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
          · exact Or.inl hsucc
          · exact Or.inr (hnaf_old_cp p pnode hplk hpcp)
  have hroot_le_new : h.rootSeq ≤ newSeq :=
    Nat.le_trans (Nat.le_trans hv.window_bounds.1 hv.window_bounds.2) (Nat.le_succ h.seq)
  refine
    { interval_pos := hv.interval_pos
      maxEdges_pos := hv.maxEdges_pos
      window_bounds := ⟨hroot_le_new, Nat.le_refl _⟩
      present_eq := by simp [commitRaw, sem']
      keys_nodup := putNode_keys_nodup nodesAfterFork newSeq newNode hnaf_nodup
      dense_domain := ?_
      node_valid := ?_ }
  · intro k
    change (lookupNode (putNode nodesAfterFork newSeq newNode) k).isSome ↔
      h.rootSeq ≤ k ∧ k ≤ newSeq
    by_cases hk : k = newSeq
    · subst hk
      simp [lookupNode_putNode_eq, hroot_le_new]
    · rw [lookupNode_putNode_ne nodesAfterFork newNode hk, hnaf_dom k]
      dsimp only [newSeq, NodeId] at hk ⊢
      omega
  · intro k node hlk
    change lookupNode (putNode nodesAfterFork newSeq newNode) k = some node at hlk
    by_cases hk : k = newSeq
    · subst hk
      rw [lookupNode_putNode_eq] at hlk
      cases hlk
      have hcur_lt : h.cursor < newSeq := Nat.lt_succ_of_le hv.window_bounds.2
      have hcur_ne : h.cursor ≠ newSeq := Nat.ne_of_lt hcur_lt
      have hsem_cur : sem' h.cursor = h.present := by
        simp [sem', newSeq] at hcur_ne ⊢
        simp [hcur_ne, hv.present_eq]
      have hsem_new : sem' newSeq = newWs := by simp [sem', newSeq]
      refine ⟨?_, ?_, ?_⟩
      · intro ws hws
        dsimp only [newNode] at hws
        split at hws
        · cases hws; exact hsem_new.symm
        · cases hws
      · dsimp only [newNode]
        refine ⟨hv.window_bounds.1, hcur_lt, ?_, ?_⟩
        · rcases hstep with ⟨r', hex⟩
          exact ⟨resolved, r', rfl, by rw [hsem_cur, hsem_new]; exact hex⟩
        · by_cases htip : h.cursor = h.seq
          · exact Or.inl (by dsimp only [newSeq]; rw [htip])
          · rcases hnaf_cur_cp htip with ⟨cnode, hclk, hccp⟩
            refine Or.inr ⟨cnode, ?_, hccp⟩
            change lookupNode (putNode nodesAfterFork newSeq newNode) h.cursor = some cnode
            rw [lookupNode_putNode_ne nodesAfterFork newNode hcur_ne]
            exact hclk
      · intro hmod
        dsimp only [commitRaw] at hmod
        simp [newNode, hmod]
    · rw [lookupNode_putNode_ne nodesAfterFork newNode hk] at hlk
      have hbounds := (hnaf_dom k).1 (by simp [hlk])
      have hnv := hnaf_valid k node hlk
      have hsem_k : sem' k = sem k := by simp [sem', newSeq] at hk ⊢; simp [hk]
      rcases hnv with ⟨hcp, hpar, hper⟩
      refine ⟨?_, ?_, hper⟩
      · intro ws hws
        rw [hsem_k]
        exact hcp ws hws
      · cases hnp : node.parent with
        | none =>
            rw [hnp] at hpar
            rw [hsem_k]
            exact hpar
        | some p =>
            rw [hnp] at hpar
            rcases hpar with ⟨hplo, hplt, ⟨cmd, r', hrec, hex⟩, hfork⟩
            have hp_lt_new : p < newSeq :=
              Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hplt) hbounds.2)
            have hp_ne : p ≠ newSeq := Nat.ne_of_lt hp_lt_new
            have hsem_p : sem' p = sem p := by simp [sem', newSeq] at hp_ne ⊢; simp [hp_ne]
            refine ⟨hplo, hplt, ⟨cmd, r', hrec, by rw [hsem_p, hsem_k]; exact hex⟩, ?_⟩
            rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
            · exact Or.inl hsucc
            · refine Or.inr ⟨pnode, ?_, hpcp⟩
              change lookupNode (putNode nodesAfterFork newSeq newNode) p = some pnode
              rw [lookupNode_putNode_ne nodesAfterFork newNode hp_ne]
              exact hplk

/-- `fixFrontierLoop` 的局部循环不变量：区间 `[newBase, bound)` 内的节点已完成 frontier 提升。 -/
private def FixedUpTo {S C : Type} (newBase bound : Nat) (nodes : NodeMap S C) : Prop :=
  ∀ j node, newBase ≤ j → j < bound → lookupNode nodes j = some node →
    match node.parent with
    | none => True
    | some p => newBase ≤ p

private theorem fixFrontierOne_preserves {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {rootSeq seq interval newBase k : Nat} {nodes : NodeMap S C}
    (hnd : (nodes.map Prod.fst).Nodup)
    (hdense : ∀ j, (lookupNode nodes j).isSome ↔ rootSeq ≤ j ∧ j ≤ seq)
    (hnodes : ∀ j node, lookupNode nodes j = some node →
      NodeValidAt exec sem rootSeq interval nodes j node)
    (hfixed : FixedUpTo newBase k nodes)
    (hbase_lo : rootSeq ≤ newBase)
    (hk_lo : newBase ≤ k) (hk_hi : k ≤ seq) :
    let nodes' := fixFrontierOne exec newBase nodes k
    (nodes'.map Prod.fst).Nodup ∧
    (∀ j, (lookupNode nodes' j).isSome ↔ rootSeq ≤ j ∧ j ≤ seq) ∧
    (∀ j node, lookupNode nodes' j = some node →
      NodeValidAt exec sem rootSeq interval nodes' j node) ∧
    FixedUpTo newBase (k + 1) nodes' := by
  have hk_some : (lookupNode nodes k).isSome := (hdense k).2 ⟨Nat.le_trans hbase_lo hk_lo, hk_hi⟩
  cases hlk : lookupNode nodes k with
  | none =>
      rw [hlk] at hk_some
      simp at hk_some
  | some node =>
      by_cases hfr : (match node.parent with | none => true | some p => decide (p < newBase)) = true
      · have hws : (match node.checkpoint with
                    | some s => some s
                    | none => materializeAt exec nodes k) = some (sem k) := by
          cases hcp : node.checkpoint with
          | some s =>
              have hnv := hnodes k node hlk
              rw [hnv.1 s hcp]
          | none =>
              exact materializeAt_sound_core hdense hnodes k (Nat.le_trans hbase_lo hk_lo) hk_hi
        let newNode : TreeNode S C :=
          { node with parent := none, record := none, checkpoint := some (sem k) }
        have hstep_eq : fixFrontierOne exec newBase nodes k = putNode nodes k newNode := by
          unfold fixFrontierOne
          rw [hlk]
          dsimp only
          cases hnp : node.parent with
          | none =>
              simp only [↓reduceIte, newNode]
              cases hcp : node.checkpoint <;> simp_all
          | some p =>
              simp only [hnp] at hfr ⊢
              simp only [hfr, ↓reduceIte, newNode]
              cases hcp : node.checkpoint <;> simp_all
        change ((fixFrontierOne exec newBase nodes k).map Prod.fst).Nodup ∧ _
        rw [hstep_eq]
        refine ⟨putNode_keys_nodup nodes k newNode hnd, ?_, ?_, ?_⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk
            simp [lookupNode_putNode_eq, Nat.le_trans hbase_lo hk_lo, hk_hi]
          · rw [lookupNode_putNode_ne nodes newNode hjk]
            exact hdense j
        · intro j jnode hjlk
          by_cases hjk : j = k
          · subst hjk
            rw [lookupNode_putNode_eq] at hjlk
            injection hjlk with hEq
            rw [← hEq]
            refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
            · intro w hw; cases hw; rfl
            · intro _; simp [newNode]
          · rw [lookupNode_putNode_ne nodes newNode hjk] at hjlk
            have hnv := hnodes j jnode hjlk
            rcases hnv with ⟨hcp, hpar, hper⟩
            refine ⟨hcp, ?_, hper⟩
            cases hnp : jnode.parent with
            | none => simpa [hnp] using hpar
            | some p =>
                rw [hnp] at hpar
                rcases hpar with ⟨hplo, hplt, hrec, hfork⟩
                refine ⟨hplo, hplt, hrec, ?_⟩
                rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
                · exact Or.inl hsucc
                · by_cases hpk : p = k
                  · subst hpk
                    exact Or.inr ⟨newNode, lookupNode_putNode_eq nodes p newNode, by simp [newNode]⟩
                  · rw [← lookupNode_putNode_ne nodes newNode hpk] at hplk
                    exact Or.inr ⟨pnode, hplk, hpcp⟩
        · intro j jnode hjlo hjlt hjlk
          by_cases hjk : j = k
          · subst hjk
            rw [lookupNode_putNode_eq] at hjlk
            injection hjlk with hEq
            rw [← hEq]
            trivial
          · rw [lookupNode_putNode_ne nodes newNode hjk] at hjlk
            exact hfixed j jnode hjlo (by omega) hjlk
      · have hstep_eq : fixFrontierOne exec newBase nodes k = nodes := by
          unfold fixFrontierOne
          rw [hlk]
          dsimp only
          cases hnp : node.parent with
          | none =>
              rw [hnp] at hfr
              exact absurd rfl hfr
          | some p =>
              simp only [hnp] at hfr ⊢
              simp only [hfr, Bool.false_eq_true, ↓reduceIte]
        change ((fixFrontierOne exec newBase nodes k).map Prod.fst).Nodup ∧ _
        rw [hstep_eq]
        refine ⟨hnd, hdense, hnodes, ?_⟩
        intro j jnode hjlo hjlt hjlk
        by_cases hjk : j = k
        · subst hjk
          rw [hlk] at hjlk
          cases hjlk
          cases hnp : node.parent with
          | none =>
              simp [hnp] at hfr
          | some p =>
              simp [hnp] at hfr
              exact hfr
        · exact hfixed j jnode hjlo (by omega) hjlk

private theorem fixFrontierLoop_preserves {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {rootSeq seq interval newBase : Nat} :
    ∀ (n k : Nat) (nodes : NodeMap S C),
      (nodes.map Prod.fst).Nodup →
      (∀ j, (lookupNode nodes j).isSome ↔ rootSeq ≤ j ∧ j ≤ seq) →
      (∀ j node, lookupNode nodes j = some node →
        NodeValidAt exec sem rootSeq interval nodes j node) →
      FixedUpTo newBase k nodes →
      rootSeq ≤ newBase →
      newBase ≤ k →
      k + n ≤ seq + 1 →
      let nodes' := fixFrontierLoop exec newBase k n nodes
      (nodes'.map Prod.fst).Nodup ∧
      (∀ j, (lookupNode nodes' j).isSome ↔ rootSeq ≤ j ∧ j ≤ seq) ∧
      (∀ j node, lookupNode nodes' j = some node →
        NodeValidAt exec sem rootSeq interval nodes' j node) ∧
      FixedUpTo newBase (k + n) nodes' := by
  intro n
  induction n with
  | zero =>
      intro k nodes hnd hdense hnodes hfixed _ _ _
      exact ⟨hnd, hdense, hnodes, by simpa [fixFrontierLoop] using hfixed⟩
  | succ n ih =>
      intro k nodes hnd hdense hnodes hfixed hbase_lo hk_lo hbound
      have hk_hi : k ≤ seq := by omega
      have hstep := fixFrontierOne_preserves hnd hdense hnodes hfixed hbase_lo hk_lo hk_hi
      rcases hstep with ⟨hnd1, hdense1, hnodes1, hfixed1⟩
      have hres := ih (k + 1) (fixFrontierOne exec newBase nodes k)
        hnd1 hdense1 hnodes1 hfixed1 hbase_lo (by omega) (by omega)
      simpa [fixFrontierLoop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

/--
`squash` 有效性定理：
将任意 `PreSquashValid`（只要当前游标落在保留窗口内，如 `commit` 末端）压缩为合法的 `Valid` 历史，
并保持同一语义映射 `sem`、`present` 与 `cursor`。
-/
theorem squash_valid {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h)
    (hcur : h.seq - h.rootSeq ≤ h.maxEdges ∨ h.seq - h.maxEdges + 1 ≤ h.cursor) :
    Valid exec sem (squash exec h) ∧
    (squash exec h).present = h.present ∧
    (squash exec h).cursor = h.cursor ∧
    (squash exec h).seq = h.seq ∧
    h.rootSeq ≤ (squash exec h).rootSeq := by
  by_cases hle : h.seq - h.rootSeq ≤ h.maxEdges
  · have hsq : squash exec h = h := by simp [squash, hle]
    rw [hsq]
    exact ⟨{ hv with window_bounded := hle }, rfl, rfl, rfl, Nat.le_refl _⟩
  · have hcur_ge : h.seq - h.maxEdges + 1 ≤ h.cursor := by
      rcases hcur with h1 | h2
      · exact absurd h1 hle
      · exact h2
    let newBase : Nat := h.seq - h.maxEdges + 1
    have hmax_pos : 0 < h.maxEdges := hv.maxEdges_pos
    have hbase_lo : h.rootSeq ≤ newBase := by
      dsimp only [newBase, NodeId] at hle hmax_pos ⊢; omega
    have hbase_hi : newBase ≤ h.seq := by
      dsimp only [newBase, NodeId] at hle hmax_pos ⊢; omega
    have hfixed0 : FixedUpTo newBase newBase h.nodes := by
      intro j _ hjlo hjlt _; omega
    have hloop := fixFrontierLoop_preserves (h.seq + 1 - newBase) newBase h.nodes
      hv.keys_nodup hv.dense_domain hv.node_valid hfixed0 hbase_lo (Nat.le_refl _) (by omega)
    rcases hloop with ⟨hndF, hdenseF, hnodesF, hfixedF⟩
    let fixed := fixFrontierLoop exec newBase newBase (h.seq + 1 - newBase) h.nodes
    let pruned := dropBefore fixed newBase
    have hsq : squash exec h = { h with nodes := pruned, rootSeq := newBase } := by
      simp only [squash, hle, ↓reduceIte, newBase, fixed, pruned]
    rw [hsq]
    have hv_out : Valid exec sem { h with nodes := pruned, rootSeq := newBase } := by
      refine
        { interval_pos := hv.interval_pos
          maxEdges_pos := hv.maxEdges_pos
          window_bounds := ⟨hcur_ge, hv.window_bounds.2⟩
          present_eq := hv.present_eq
          keys_nodup := dropBefore_keys_nodup fixed newBase hndF
          dense_domain := ?_
          node_valid := ?_
          window_bounded := by dsimp only [newBase, NodeId] at hle hmax_pos ⊢; omega }
      · intro k
        by_cases hkb : newBase ≤ k
        · rw [lookupNode_dropBefore_ge fixed hkb, hdenseF k]
          dsimp only [NodeId] at hbase_lo hkb ⊢; omega
        · have hklt : k < newBase := Nat.lt_of_not_ge hkb
          rw [lookupNode_dropBefore_lt fixed hklt]
          constructor
          · intro h; cases h
          · rintro ⟨hle, _⟩; exact absurd hle hkb
      · intro k node hlk
        have hkb : newBase ≤ k := by
          by_cases hkge : newBase ≤ k
          · exact hkge
          · have hnone := lookupNode_dropBefore_lt fixed (Nat.lt_of_not_ge hkge)
            rw [hnone] at hlk
            cases hlk
        rw [lookupNode_dropBefore_ge fixed hkb] at hlk
        have hk_bounds := (hdenseF k).1 (by rw [hlk]; rfl)
        have hnv := hnodesF k node hlk
        have hk_lt_bound : k < newBase + (h.seq + 1 - newBase) := by
          have hk_le : k ≤ h.seq := hk_bounds.2
          dsimp only [NodeId] at hbase_hi hk_le ⊢; omega
        have hfix_k := hfixedF k node hkb hk_lt_bound hlk
        rcases hnv with ⟨hcp, hpar, hper⟩
        refine ⟨hcp, ?_, hper⟩
        cases hnp : node.parent with
        | none =>
            rw [hnp] at hpar
            exact hpar
        | some p =>
            rw [hnp] at hpar hfix_k
            rcases hpar with ⟨_hplo, hplt, hrec, hfork⟩
            refine ⟨hfix_k, hplt, hrec, ?_⟩
            rcases hfork with hsucc | ⟨pnode, hplk, hpcp⟩
            · exact Or.inl hsucc
            · refine Or.inr ⟨pnode, ?_, hpcp⟩
              rw [lookupNode_dropBefore_ge fixed hfix_k]
              exact hplk
    exact ⟨hv_out, rfl, rfl, rfl, hbase_lo⟩

/-- `squash` 保义定理：幸存窗口内任意节点的物化状态与压缩前逐位一致。 -/
theorem squash_stateAt_kept {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    (hcur : h.seq - h.rootSeq ≤ h.maxEdges ∨ h.seq - h.maxEdges + 1 ≤ h.cursor)
    {k : Nat} (hlo : (squash exec h).rootSeq ≤ k) (hhi : k ≤ h.seq) :
    stateAt exec (squash exec h) k = stateAt exec h k := by
  rcases squash_valid hv.toPreSquashValid hcur with ⟨hvS, _, _, hseqS, hrootS⟩
  rw [stateAt_live hvS hlo (by rw [hseqS]; exact hhi)]
  rw [stateAt_live hv (Nat.le_trans hrootS hlo) hhi]

/-- `squash` 裁剪定理：跌出新窗口的旧节点一律返回 `unknownNode`。 -/
theorem squash_stateAt_dropped {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : PreSquashValid exec sem h)
    (hcur : h.seq - h.rootSeq ≤ h.maxEdges ∨ h.seq - h.maxEdges + 1 ≤ h.cursor)
    {k : Nat} (hlt : k < (squash exec h).rootSeq) :
    stateAt exec (squash exec h) k = .error (.unknownNode k) := by
  rcases squash_valid hv hcur with ⟨hvS, _, _, _, _⟩
  exact stateAt_unknown hvS (Or.inl hlt)

/-- `commit` 保持 `Valid` 且窗口内全部旧节点语义不变。 -/
theorem commit_valid {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h)
    (resolved : C) (newWs : S) (label : Option String)
    (hstep : ∃ r', exec h.present resolved = .ok (newWs, r')) :
    let sem' := fun k => if k = h.seq + 1 then newWs else sem k
    let h' := commit exec h resolved newWs label
    Valid exec sem' h' ∧
    h'.cursor = h.seq + 1 ∧
    h'.seq = h.seq + 1 ∧
    h'.present = newWs ∧
    (∀ k, h'.rootSeq ≤ k → k ≤ h.seq → stateAt exec h' k = stateAt exec h k) := by
  intro sem' h'
  have hraw := commitRaw_preSquashValid hv.toPreSquashValid resolved newWs label hstep
  have hcur_raw :
      (commitRaw h resolved newWs label).seq - (commitRaw h resolved newWs label).maxEdges + 1 ≤
      (commitRaw h resolved newWs label).cursor := by
    have hmax := hv.maxEdges_pos
    simp only [commitRaw]
    dsimp only [NodeId] at hmax ⊢
    omega
  rcases squash_valid hraw (Or.inr hcur_raw) with ⟨hv', hpres', hcur', hseq', hroot'⟩
  have hv_h' : Valid exec sem' h' := hv'
  have hcur_eq : h'.cursor = h.seq + 1 := by simpa [h', commit, commitRaw] using hcur'
  have hseq_eq : h'.seq = h.seq + 1 := by simpa [h', commit, commitRaw] using hseq'
  have hpres_eq : h'.present = newWs := by simpa [h', commit, commitRaw] using hpres'
  have hroot_le : h.rootSeq ≤ h'.rootSeq := by simpa [h', commit, commitRaw] using hroot'
  refine ⟨hv_h', hcur_eq, hseq_eq, hpres_eq, ?_⟩
  intro k hlo hhi
  have hk_ne : k ≠ h.seq + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hhi)
  have hk_le_h' : k ≤ h'.seq := by rw [hseq_eq]; exact Nat.le_trans hhi (Nat.le_succ h.seq)
  rw [stateAt_live hv_h' hlo hk_le_h']
  rw [stateAt_live hv (Nat.le_trans hroot_le hlo) hhi]
  simp [sem', hk_ne]

/-- 统一写入口 `run` 在 `ReplayConsistent` 契约下保持全部历史不变量。 -/
theorem run_valid {S C E : Type} {exec : S → C → Except E (S × C)}
    (hrc : ReplayConsistent exec)
    {sem : Nat → S} {h h' : History S C} (hv : Valid exec sem h)
    {cmd : C} {pin : Option NodeId} {label : Option String}
    (hrun : run exec h cmd pin label = .ok h') :
    ∃ sem',
      Valid exec sem' h' ∧
      h'.cursor = h.seq + 1 ∧
      h'.seq = h.seq + 1 ∧
      (∀ k, h'.rootSeq ≤ k → k ≤ h.seq → sem' k = sem k) ∧
      (∀ k, h'.rootSeq ≤ k → k ≤ h.seq → stateAt exec h' k = stateAt exec h k) := by
  unfold run at hrun
  simp only [bind, Except.bind] at hrun
  cases hpin : checkPin h pin with
  | error e => rw [hpin] at hrun; cases hrun
  | ok _ =>
      rw [hpin] at hrun
      cases hex : exec h.present cmd with
      | error e => rw [hex] at hrun; cases hrun
      | ok res =>
          rcases res with ⟨newWs, resolved⟩
          rw [hex] at hrun
          cases hrun
          have hstep := hrc h.present cmd newWs resolved hex
          rcases commit_valid hv resolved newWs label hstep with
            ⟨hv', hcur', hseq', _hpres', hkept⟩
          refine ⟨fun k => if k = h.seq + 1 then newWs else sem k, hv', hcur', hseq', ?_, hkept⟩
          intro k _ hhi
          have hne : k ≠ h.seq + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hhi)
          simp [hne]

/-- 过期 version pin 必在写入前被拒绝，不触发 `exec` 也不改动状态。 -/
theorem run_stalePin {S C E : Type} (exec : S → C → Except E (S × C))
    (h : History S C) (cmd : C) {pin : NodeId} (label : Option String)
    (hne : pin ≠ h.cursor) :
    run exec h cmd (some pin) label = .error (.stalePin pin h.cursor) := by
  simp [run, checkPin, hne, bind, Except.bind]

-- ============================================================
-- 9. 持久化恢复（restore）往返与健全性定理
-- ============================================================

private theorem checkUniqueKeys_ok_iff_nodup {S C E : Type} (nodes : NodeMap S C) :
    checkUniqueKeys (E := E) nodes = .ok () ↔ (nodes.map Prod.fst).Nodup := by
  induction nodes with
  | nil => simp [checkUniqueKeys]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [checkUniqueKeys, List.map_cons, List.nodup_cons]
      cases hlk : lookupNode tl k with
      | some _ =>
          have hmem : k ∈ tl.map Prod.fst := (lookupNode_isSome_iff_mem_keys tl k).1 (by simp [hlk])
          simp [hmem]
      | none =>
          have hnot : k ∉ tl.map Prod.fst := (lookupNode_none_iff_not_mem_keys tl k).1 hlk
          simp [hnot, ih]

private theorem checkEntriesInWindow_ok_iff {S C E : Type} (rootSeq seq : Nat)
    (nodes : NodeMap S C) :
    checkEntriesInWindow (E := E) rootSeq seq nodes = .ok () ↔
      ∀ k, k ∈ nodes.map Prod.fst → rootSeq ≤ k ∧ k ≤ seq := by
  induction nodes with
  | nil => simp [checkEntriesInWindow]
  | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [checkEntriesInWindow, List.map_cons, List.mem_cons]
      split
      · rename_i hwin
        rw [ih]
        constructor
        · intro h j hj
          rcases hj with rfl | htl
          · exact hwin
          · exact h j htl
        · intro h j hj
          exact h j (Or.inr hj)
      · rename_i hwin
        constructor
        · intro h; cases h
        · intro h
          exact absurd (h k (Or.inl rfl)) hwin

/-- 节点满足 `restore` 静态结构约束。 -/
def NodeStructValid {S C : Type} (rootSeq : Nat) (k : Nat) (node : TreeNode S C) : Prop :=
  match node.parent with
  | none => node.checkpoint.isSome ∧ node.record = none
  | some p => rootSeq ≤ p ∧ p < k ∧ node.record.isSome

private theorem checkDenseAndNodes_ok_iff {S C E : Type} (rootSeq seq : Nat)
    (nodes : NodeMap S C) :
    ∀ (n k : Nat),
      checkDenseAndNodes (E := E) rootSeq seq nodes k n = .ok () ↔
        ∀ j, k ≤ j → j < k + n →
          ∃ node, lookupNode nodes j = some node ∧ NodeStructValid rootSeq j node := by
  intro n
  induction n with
  | zero =>
      intro k
      simp only [checkDenseAndNodes, Nat.add_zero]
      constructor
      · intro _ j hlo hlt; omega
      · intro _; trivial
  | succ n ih =>
      intro k
      simp only [checkDenseAndNodes]
      cases hlk : lookupNode nodes k with
      | none =>
          constructor
          · intro h; cases h
          · intro h
            rcases h k (Nat.le_refl k) (by omega) with ⟨node, hlk', _⟩
            rw [hlk] at hlk'
            cases hlk'
      | some node =>
          dsimp only
          cases hnp : node.parent with
          | none =>
              dsimp only
              split
              · rename_i hcp
                constructor
                · intro h; cases h
                · intro h
                  rcases h k (Nat.le_refl k) (by omega) with ⟨node', hlk', hst⟩
                  rw [hlk] at hlk'; cases hlk'
                  simp only [NodeStructValid, hnp] at hst
                  cases hcv : node.checkpoint <;> simp_all
              · rename_i hcp
                split
                · rename_i hrec
                  constructor
                  · intro h; cases h
                  · intro h
                    rcases h k (Nat.le_refl k) (by omega) with ⟨node', hlk', hst⟩
                    rw [hlk] at hlk'; cases hlk'
                    simp only [NodeStructValid, hnp] at hst
                    rw [hst.2] at hrec
                    simp at hrec
                · rename_i hrec
                  rw [ih (k + 1)]
                  have hst_k : NodeStructValid rootSeq k node := by
                    simp only [NodeStructValid, hnp]
                    refine ⟨?_, ?_⟩
                    · cases hcv : node.checkpoint <;> simp_all
                    · cases hrv : node.record <;> simp_all
                  constructor
                  · intro h j hjlo hjlt
                    by_cases hjk : j = k
                    · subst hjk; exact ⟨node, hlk, hst_k⟩
                    · exact h j (by omega) (by omega)
                  · intro h j hjlo hjlt
                    exact h j (by omega) (by omega)
          | some p =>
              dsimp only
              split
              · rename_i hpar
                constructor
                · intro h; cases h
                · intro h
                  rcases h k (Nat.le_refl k) (by omega) with ⟨node', hlk', hst⟩
                  rw [hlk] at hlk'; cases hlk'
                  simp only [NodeStructValid, hnp] at hst
                  exact absurd ⟨hst.1, hst.2.1⟩ hpar
              · rename_i hpar_not
                have hpar : rootSeq ≤ p ∧ p < k := by
                  by_cases hp : rootSeq ≤ p ∧ p < k
                  · exact hp
                  · exact absurd hp hpar_not
                split
                · rename_i hrec
                  constructor
                  · intro h; cases h
                  · intro h
                    rcases h k (Nat.le_refl k) (by omega) with ⟨node', hlk', hst⟩
                    rw [hlk] at hlk'; cases hlk'
                    simp only [NodeStructValid, hnp] at hst
                    cases hrv : node.record <;> simp_all
                · rename_i hrec
                  rw [ih (k + 1)]
                  have hst_k : NodeStructValid rootSeq k node := by
                    simp only [NodeStructValid, hnp]
                    refine ⟨hpar.1, hpar.2, ?_⟩
                    cases hrv : node.record <;> simp_all
                  constructor
                  · intro h j hjlo hjlt
                    by_cases hjk : j = k
                    · subst hjk; exact ⟨node, hlk, hst_k⟩
                    · exact h j (by omega) (by omega)
                  · intro h j hjlo hjlt
                    exact h j (by omega) (by omega)

/-- 持久化往返定理：任意合法 `History` 经 `toSnapshot` 剥离 `present` 后 `restore` 逐位精确还原。 -/
theorem restore_toSnapshot {S C E : Type} {exec : S → C → Except E (S × C)}
    {sem : Nat → S} {h : History S C} (hv : Valid exec sem h) :
    restore exec (toSnapshot h) = .ok h := by
  have hi_ne : h.checkpointInterval ≠ 0 := Nat.ne_of_gt hv.interval_pos
  have hm_ne : h.maxEdges ≠ 0 := Nat.ne_of_gt hv.maxEdges_pos
  have hwin : h.rootSeq ≤ h.cursor ∧ h.cursor ≤ h.seq := hv.window_bounds
  have hwin_not : ¬ (¬ (h.rootSeq ≤ h.cursor ∧ h.cursor ≤ h.seq)) := fun f => f hwin
  have huniq : checkUniqueKeys (E := E) h.nodes = .ok () :=
    (checkUniqueKeys_ok_iff_nodup h.nodes).2 hv.keys_nodup
  have hinwin : checkEntriesInWindow (E := E) h.rootSeq h.seq h.nodes = .ok () := by
    rw [checkEntriesInWindow_ok_iff]
    intro k hk
    rw [← lookupNode_isSome_iff_mem_keys] at hk
    exact (hv.dense_domain k).1 hk
  have hroot_le_seq : h.rootSeq ≤ h.seq := Nat.le_trans hwin.1 hwin.2
  have hdense_ok :
      checkDenseAndNodes (E := E) h.rootSeq h.seq h.nodes h.rootSeq (h.seq + 1 - h.rootSeq) = .ok () := by
    rw [checkDenseAndNodes_ok_iff]
    intro j hjlo hjlt
    have hjhi : j ≤ h.seq := by dsimp only [NodeId] at hroot_le_seq hjlo hjlt ⊢; omega
    have hsome : (lookupNode h.nodes j).isSome := (hv.dense_domain j).2 ⟨hjlo, hjhi⟩
    cases hlk : lookupNode h.nodes j with
    | none => rw [hlk] at hsome; simp at hsome
    | some node =>
        refine ⟨node, rfl, ?_⟩
        have hnv := hv.node_valid j node hlk
        rcases hnv with ⟨_hcp, hpar, _hper⟩
        simp only [NodeStructValid]
        cases hnp : node.parent with
        | none =>
            rw [hnp] at hpar
            exact ⟨by rw [hpar.2]; rfl, hpar.1⟩
        | some p =>
            rw [hnp] at hpar
            rcases hpar with ⟨hplo, hplt, ⟨cmd, _, hrec, _⟩, _⟩
            exact ⟨hplo, hplt, by rw [hrec]; rfl⟩
  have hmat : materializeAt exec h.nodes h.cursor = some h.present := by
    rw [hv.present_eq]
    exact materializeAt_sound hv.toPreSquashValid hwin.1 hwin.2
  unfold restore
  simp only [toSnapshot, hi_ne, ↓reduceIte, hm_ne, hwin_not,
    bind, Except.bind, huniq, hinwin, hdense_ok, hmat]

/-- `restore` 健全性定理：凡通过 `restore` 的历史必满足参数正性、窗口稠密性、键唯一性、全树（含全部 frontier 根）无环结构约束及当前游标重放一致。 -/
theorem restore_sound {S C E : Type} {exec : S → C → Except E (S × C)}
    {snap : HistorySnapshot S C} {h : History S C}
    (hok : restore exec snap = .ok h) :
    0 < h.checkpointInterval ∧
    0 < h.maxEdges ∧
    (h.rootSeq ≤ h.cursor ∧ h.cursor ≤ h.seq) ∧
    (h.nodes.map Prod.fst).Nodup ∧
    (∀ k, (lookupNode h.nodes k).isSome ↔ h.rootSeq ≤ k ∧ k ≤ h.seq) ∧
    (∀ k node, lookupNode h.nodes k = some node → NodeStructValid h.rootSeq k node) ∧
    stateAt exec h h.cursor = .ok h.present := by
  unfold restore at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · rename_i hi hm hwin_not
        have hwin : snap.rootSeq ≤ snap.cursor ∧ snap.cursor ≤ snap.seq := by
          by_cases hw : snap.rootSeq ≤ snap.cursor ∧ snap.cursor ≤ snap.seq
          · exact hw
          · exact absurd hw hwin_not
        simp only [bind, Except.bind] at hok
        cases huniq : checkUniqueKeys (E := E) snap.nodes with
        | error e => rw [huniq] at hok; cases hok
        | ok _ =>
            rw [huniq] at hok
            cases hinwin : checkEntriesInWindow (E := E) snap.rootSeq snap.seq snap.nodes with
            | error e => rw [hinwin] at hok; cases hok
            | ok _ =>
                rw [hinwin] at hok
                cases hdense : checkDenseAndNodes (E := E) snap.rootSeq snap.seq snap.nodes
                    snap.rootSeq (snap.seq + 1 - snap.rootSeq) with
                | error e => rw [hdense] at hok; cases hok
                | ok _ =>
                    rw [hdense] at hok
                    cases hmat : materializeAt exec snap.nodes snap.cursor with
                    | none => rw [hmat] at hok; cases hok
                    | some ws =>
                        rw [hmat] at hok
                        cases hok
                        have hnd := (checkUniqueKeys_ok_iff_nodup snap.nodes).1 huniq
                        have hbound_in := (checkEntriesInWindow_ok_iff snap.rootSeq snap.seq snap.nodes).1 hinwin
                        have hd_all := (checkDenseAndNodes_ok_iff snap.rootSeq snap.seq snap.nodes
                          (snap.seq + 1 - snap.rootSeq) snap.rootSeq).1 hdense
                        have hroot_le_seq : snap.rootSeq ≤ snap.seq := Nat.le_trans hwin.1 hwin.2
                        have hdom : ∀ k, (lookupNode snap.nodes k).isSome ↔ snap.rootSeq ≤ k ∧ k ≤ snap.seq := by
                          intro k
                          constructor
                          · intro hsome
                            exact hbound_in k ((lookupNode_isSome_iff_mem_keys snap.nodes k).1 hsome)
                          · rintro ⟨hlo, hhi⟩
                            have hk_lt : k < snap.rootSeq + (snap.seq + 1 - snap.rootSeq) := by
                              dsimp only [NodeId] at hroot_le_seq hlo hhi ⊢; omega
                            rcases hd_all k hlo hk_lt with ⟨node, hlk, _⟩
                            simp [hlk]
                        refine ⟨Nat.pos_of_ne_zero hi, Nat.pos_of_ne_zero hm, hwin, hnd, hdom, ?_, ?_⟩
                        · intro k node hlk
                          have ⟨hlo, hhi⟩ := (hdom k).1 (by simp [hlk])
                          have hk_lt : k < snap.rootSeq + (snap.seq + 1 - snap.rootSeq) := by
                            dsimp only [NodeId] at hroot_le_seq hlo hhi ⊢; omega
                          rcases hd_all k hlo hk_lt with ⟨node', hlk', hst⟩
                          rw [hlk] at hlk'; cases hlk'
                          exact hst
                        · have hcur_some : (lookupNode snap.nodes snap.cursor).isSome :=
                            (hdom snap.cursor).2 hwin
                          cases hclk : lookupNode snap.nodes snap.cursor with
                          | none => rw [hclk] at hcur_some; simp at hcur_some
                          | some _ => simp [stateAt, hclk, hmat]

end NeumeCore.History
