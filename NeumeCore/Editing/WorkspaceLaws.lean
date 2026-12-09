import NeumeCore.Editing.Command
import NeumeCore.Editing.HistoryLaws
import NeumeCore.Editing.TempoWarpLaws

/-!
# NeumeCore.WorkspaceLaws

C2 核心形式化不变量与定理证明（串接 A3 `SpaceLaws`、B1/B2 `WarpProvider`/`TempoWarpLaws` 与 C1 `HistoryLaws`）：
1. 关联表代数与 `truncateVersioned` 基线保持（`spansAt` / `editVersionAt` / `latestSpans` / `Space.Valid`）。
2. 写时 Transport 与 Tempo Echo 的 Patch 守恒律（无静默丢失）。
3. Tempo Echo 隔离与不双移定理（未触及 tempo 为空操作、同批触及轨跳过、音频轨跳过、非 `:frame` 锚原样保留、复用 B2 `tempoShift_valid`）。
4. `Workspace.Valid` 命名空间隔离、`Space.Valid` 与 `editVersion` 演进律（覆盖全部工作区写入口）。
5. `Command.execute` 全 11 种命令的重放幂等定理（`execute_idempotent` / `executeReplay_replayConsistent`）。
6. 端到端实例化 `History (Workspace ...) (Command ...)`，直接继承 C1 全部历史树定理。
-/

set_option autoImplicit false

namespace NeumeCore

-- ============================================================
-- 1. 关联表代数引理
-- ============================================================

theorem lookupAssoc_putAssoc_eq {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (v : V) :
    lookupAssoc (putAssoc xs k v) k = some v := by
  induction xs with
  | nil => simp [putAssoc, lookupAssoc]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h; simp [putAssoc, lookupAssoc]
      · simp [putAssoc, lookupAssoc, h, ih]

theorem lookupAssoc_putAssoc_ne {K V : Type} [DecidableEq K]
    (xs : List (K × V)) {j k : K} (v : V) (hne : j ≠ k) :
    lookupAssoc (putAssoc xs k v) j = lookupAssoc xs j := by
  induction xs with
  | nil =>
      have hkj : k ≠ j := Ne.symm hne
      simp [putAssoc, lookupAssoc, hkj]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases hk : k' = k
      · subst hk
        have hkj : k' ≠ j := Ne.symm hne
        simp [putAssoc, lookupAssoc, hkj]
      · by_cases hj : k' = j
        · subst hj; simp [putAssoc, lookupAssoc, hk]
        · simp [putAssoc, lookupAssoc, hk, hj, ih]

theorem lookupAssoc_removeAssoc_eq {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) :
    lookupAssoc (removeAssoc xs k) k = none := by
  induction xs with
  | nil => simp [removeAssoc, lookupAssoc]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h; simp [removeAssoc, ih]
      · simp [removeAssoc, lookupAssoc, h, ih]

theorem lookupAssoc_removeAssoc_ne {K V : Type} [DecidableEq K]
    (xs : List (K × V)) {j k : K} (hne : j ≠ k) :
    lookupAssoc (removeAssoc xs k) j = lookupAssoc xs j := by
  induction xs with
  | nil => simp [removeAssoc, lookupAssoc]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases hk : k' = k
      · subst hk
        have hkj : k' ≠ j := Ne.symm hne
        simp [removeAssoc, lookupAssoc, hkj, ih]
      · by_cases hj : k' = j
        · subst hj; simp [removeAssoc, lookupAssoc, hk]
        · simp [removeAssoc, lookupAssoc, hk, hj, ih]

theorem lookupAssoc_isSome_iff_mem_keys {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) :
    (lookupAssoc xs k).isSome ↔ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [lookupAssoc]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h; simp [lookupAssoc]
      · have hne : k ≠ k' := Ne.symm h
        simp [lookupAssoc, h, hne, ih]

theorem putAssoc_mem_keys_iff {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k j : K) (v : V) :
    j ∈ (putAssoc xs k v).map Prod.fst ↔ j = k ∨ j ∈ xs.map Prod.fst := by
  rw [← lookupAssoc_isSome_iff_mem_keys, ← lookupAssoc_isSome_iff_mem_keys]
  by_cases h : j = k
  · subst h; simp [lookupAssoc_putAssoc_eq]
  · simp [lookupAssoc_putAssoc_ne xs v h, h]

theorem putAssoc_keys_nodup {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (v : V) (hnd : (xs.map Prod.fst).Nodup) :
    ((putAssoc xs k v).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [putAssoc]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd_tl⟩
      by_cases hk : k' = k
      · subst hk; simp [putAssoc, List.nodup_cons, hnot, hnd_tl]
      · simp only [putAssoc, hk, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_tl⟩
        intro hmem
        rw [putAssoc_mem_keys_iff] at hmem
        rcases hmem with rfl | hin
        · exact hk rfl
        · exact hnot hin

theorem removeAssoc_mem_keys_iff {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k j : K) :
    j ∈ (removeAssoc xs k).map Prod.fst ↔ j ≠ k ∧ j ∈ xs.map Prod.fst := by
  rw [← lookupAssoc_isSome_iff_mem_keys, ← lookupAssoc_isSome_iff_mem_keys]
  by_cases h : j = k
  · subst h; simp [lookupAssoc_removeAssoc_eq]
  · simp [lookupAssoc_removeAssoc_ne xs h, h]

theorem removeAssoc_keys_nodup {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (hnd : (xs.map Prod.fst).Nodup) :
    ((removeAssoc xs k).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [removeAssoc]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd_tl⟩
      by_cases hk : k' = k
      · subst hk; simp [removeAssoc, ih hnd_tl]
      · simp only [removeAssoc, hk, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_tl⟩
        intro hmem
        rw [removeAssoc_mem_keys_iff] at hmem
        exact hnot hmem.2

-- ============================================================
-- 2. Track.truncate 基线保持定理
-- ============================================================

private theorem spansAt_loop_eq_latestAt_loop {Id : Type}
    (version : Version) :
    ∀ (best : Option (Version × List (Id × Interval))) (xs : TrackSpans Id),
      WarpProvider.spansAt.loop version best xs =
        ((latestAt.loop version best xs).map Prod.snd).getD [] := by
  intro best xs
  induction xs generalizing best with
  | nil =>
      cases best <;> rfl
  | cons hd tl ih =>
      rcases hd with ⟨v, spans⟩
      simp only [WarpProvider.spansAt.loop, latestAt.loop]
      split
      · cases best with
        | none => exact ih (some (v, spans))
        | some b =>
            rcases b with ⟨bestV, bestSpans⟩
            dsimp only
            split
            · exact ih (some (v, spans))
            · exact ih (some (bestV, bestSpans))
      · exact ih best

/-- `WarpProvider.spansAt` 与通用 `latestAt` 完全等价。 -/
theorem spansAt_eq_latestAt {Id : Type} (table : TrackSpans Id) (version : Version) :
    WarpProvider.spansAt table version = ((latestAt table version).map Prod.snd).getD [] :=
  spansAt_loop_eq_latestAt_loop version none table

private theorem latestAt_loop_gt_cut {α : Type} (cut v : Version) :
    ∀ (b : Version × α) (xs : List (Version × α)),
      cut < b.1 →
      latestAt.loop v (some b) xs =
        latestAt.loop v (some b) (xs.filter (fun e => decide (cut < e.1))) := by
  intro b xs
  induction xs generalizing b with
  | nil => intro _; rfl
  | cons hd tl ih =>
      intro hgt
      rcases hd with ⟨w, val⟩
      by_cases hcut : cut < w
      · simp only [List.filter_cons, decide_eq_true hcut, ↓reduceIte, latestAt.loop]
        split
        · split
          · rename_i hge
            exact ih (w, val) (Nat.lt_of_lt_of_le hgt hge)
          · exact ih b hgt
        · exact ih b hgt
      · simp only [List.filter_cons, decide_eq_false hcut, Bool.false_eq_true, ↓reduceIte,
          latestAt.loop]
        split
        · have hnotge : ¬ (w ≥ b.1) := by
            dsimp only [Version] at hgt hcut ⊢; omega
          simp only [hnotge, ↓reduceIte]
          exact ih b hgt
        · exact ih b hgt

private theorem latestAt_loop_filter_indep_le {α : Type} (cut v : Version) :
    ∀ (b1 b2 : Option (Version × α)) (ys : List (Version × α)),
      (∀ b, b1 = some b → b.1 ≤ cut) →
      (∀ b, b2 = some b → b.1 ≤ cut) →
      (∃ e ∈ ys, cut < e.1 ∧ e.1 ≤ v) →
      latestAt.loop v b1 (ys.filter (fun e => decide (cut < e.1))) =
      latestAt.loop v b2 (ys.filter (fun e => decide (cut < e.1))) := by
  intro b1 b2 ys
  induction ys generalizing b1 b2 with
  | nil => intro _ _ ⟨_, hm, _⟩; cases hm
  | cons y ys' ihy =>
      intro hb1 hb2 hyex
      rcases y with ⟨yw, yval⟩
      by_cases hycut : cut < yw
      · simp only [List.filter_cons, decide_eq_true hycut, ↓reduceIte, latestAt.loop]
        by_cases hyle : yw ≤ v
        · simp only [hyle, ↓reduceIte]
          cases b1 with
          | none =>
              cases b2 with
              | none => rfl
              | some b =>
                  have hbl := hb2 b rfl
                  have hge : yw ≥ b.1 := by dsimp only [Version] at hycut hbl ⊢; omega
                  simp [hge]
          | some b1v =>
              have hbl1 := hb1 b1v rfl
              have hge1 : yw ≥ b1v.1 := by dsimp only [Version] at hycut hbl1 ⊢; omega
              cases b2 with
              | none => simp [hge1]
              | some b2v =>
                  have hbl2 := hb2 b2v rfl
                  have hge2 : yw ≥ b2v.1 := by dsimp only [Version] at hycut hbl2 ⊢; omega
                  simp [hge1, hge2]
        · simp only [hyle, ↓reduceIte]
          rcases hyex with ⟨e, hm, hgt, hev⟩
          simp only [List.mem_cons] at hm
          rcases hm with rfl | htl
          · exact absurd hev hyle
          · exact ihy b1 b2 hb1 hb2 ⟨e, htl, hgt, hev⟩
      · simp only [List.filter_cons, decide_eq_false hycut, Bool.false_eq_true, ↓reduceIte]
        rcases hyex with ⟨e, hm, hgt, hev⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | htl
        · exact absurd hgt hycut
        · exact ihy b1 b2 hb1 hb2 ⟨e, htl, hgt, hev⟩

private theorem latestAt_loop_of_exists_gt {α : Type} (cut v : Version) :
    ∀ (best : Option (Version × α)) (xs : List (Version × α)),
      (∀ b, best = some b → b.1 ≤ cut) →
      (∃ e ∈ xs, cut < e.1 ∧ e.1 ≤ v) →
      latestAt.loop v best xs =
        latestAt.loop v best (xs.filter (fun e => decide (cut < e.1))) := by
  intro best xs
  induction xs generalizing best with
  | nil =>
      intro _ ⟨_, hmem, _⟩
      cases hmem
  | cons hd tl ih =>
      intro hbest hex
      rcases hd with ⟨w, val⟩
      by_cases hcut : cut < w
      · simp only [List.filter_cons, decide_eq_true hcut, ↓reduceIte, latestAt.loop]
        by_cases hle : w ≤ v
        · simp only [hle, ↓reduceIte]
          cases best with
          | none =>
              exact latestAt_loop_gt_cut cut v (w, val) tl hcut
          | some b =>
              have hble : b.1 ≤ cut := hbest b rfl
              have hge : w ≥ b.1 := by dsimp only [Version] at hcut hble ⊢; omega
              simp only [hge, ↓reduceIte]
              exact latestAt_loop_gt_cut cut v (w, val) tl hcut
        · simp only [hle, ↓reduceIte]
          rcases hex with ⟨e, hmem, hgt, hev⟩
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htl
          · exact absurd hev hle
          · exact ih best hbest ⟨e, htl, hgt, hev⟩
      · simp only [List.filter_cons, decide_eq_false hcut, Bool.false_eq_true, ↓reduceIte,
          latestAt.loop]
        have hex_tl : ∃ e ∈ tl, cut < e.1 ∧ e.1 ≤ v := by
          rcases hex with ⟨e, hmem, hgt, hev⟩
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htl
          · exact absurd hgt hcut
          · exact ⟨e, htl, hgt, hev⟩
        by_cases hle : w ≤ v
        · simp only [hle, ↓reduceIte]
          have hwle : w ≤ cut := Nat.le_of_not_lt hcut
          cases best with
          | none =>
              rw [ih (some (w, val)) (fun _ h => by cases h; exact hwle) hex_tl]
              exact latestAt_loop_filter_indep_le cut v (some (w, val)) none tl
                (fun _ h => by cases h; exact hwle) (fun _ h => by cases h) hex_tl
          | some b =>
              dsimp only
              split
              · rw [ih (some (w, val)) (fun _ h => by cases h; exact hwle) hex_tl]
                exact latestAt_loop_filter_indep_le cut v (some (w, val)) (some b) tl
                  (fun _ h => by cases h; exact hwle) hbest hex_tl
              · exact ih (some b) hbest hex_tl
        · simp only [hle, ↓reduceIte]
          exact ih best hbest hex_tl

private theorem latestAt_loop_le_cut_of_none_gt {α : Type} (cut v : Version) (hcv : cut ≤ v) :
    ∀ (best : Option (Version × α)) (xs : List (Version × α)),
      (∀ e ∈ xs, ¬ (cut < e.1 ∧ e.1 ≤ v)) →
      latestAt.loop v best xs = latestAt.loop cut best xs ∧
      latestAt.loop v best (xs.filter (fun e => decide (cut < e.1))) = best := by
  intro best xs
  induction xs generalizing best with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
      intro hno
      rcases hd with ⟨w, val⟩
      have hhd : ¬ (cut < w ∧ w ≤ v) := hno (w, val) (by simp)
      have htl : ∀ e ∈ tl, ¬ (cut < e.1 ∧ e.1 ≤ v) :=
        fun e hm => hno e (List.mem_cons_of_mem _ hm)
      by_cases hcut : cut < w
      · have hnotv : ¬ (w ≤ v) := fun h => hhd ⟨hcut, h⟩
        have hnotc : ¬ (w ≤ cut) := Nat.not_le.mpr hcut
        simp only [List.filter_cons, decide_eq_true hcut, ↓reduceIte, latestAt.loop,
          hnotv, hnotc, ↓reduceIte]
        exact ih best htl
      · have hwcut : w ≤ cut := Nat.le_of_not_lt hcut
        have hwv : w ≤ v := Nat.le_trans hwcut hcv
        simp only [List.filter_cons, decide_eq_false hcut, Bool.false_eq_true, ↓reduceIte,
          latestAt.loop, hwv, hwcut, ↓reduceIte]
        constructor
        · cases best with
          | none => exact (ih (some (w, val)) htl).1
          | some b =>
              dsimp only
              split
              · exact (ih (some (w, val)) htl).1
              · exact (ih (some b) htl).1
        · exact (ih best htl).2

private theorem latestAt_bound_le {α : Type} (cut : Version) :
    ∀ (best : Option (Version × α)) (xs : List (Version × α)),
      (∀ b, best = some b → b.1 ≤ cut) →
      ∀ r, latestAt.loop cut best xs = some r → r.1 ≤ cut := by
  intro best xs
  induction xs generalizing best with
  | nil =>
      intro hb r hr
      exact hb r hr
  | cons hd tl ih =>
      intro hb r hr
      rcases hd with ⟨w, val⟩
      simp only [latestAt.loop] at hr
      split at hr
      · rename_i hw
        cases best with
        | none =>
            exact ih (some (w, val)) (fun _ h => by cases h; exact hw) r hr
        | some b =>
            dsimp only at hr
            split at hr
            · exact ih (some (w, val)) (fun _ h => by cases h; exact hw) r hr
            · exact ih (some b) hb r hr
      · exact ih best hb r hr

/-- 无条件基线保持定理：对任意版本表 `table` 与任意 `cut ≤ v`，截断后 `latestAt` 结果不变。 -/
theorem latestAt_truncateVersioned_ge {α : Type} (table : List (Version × α))
    {cut v : Version} (hcv : cut ≤ v) :
    latestAt (truncateVersioned table cut) v = latestAt table v := by
  unfold truncateVersioned latestAt
  dsimp only
  have hbase_le : ∀ b, latestAt.loop cut none table = some b → b.1 ≤ cut :=
    latestAt_bound_le cut none table (fun _ h => by cases h)
  have hfirst :
      latestAt.loop v none
        (match latestAt.loop cut none table with
         | none => table.filter (fun entry => decide (cut < entry.1))
         | some baseline => baseline :: table.filter (fun entry => decide (cut < entry.1))) =
      latestAt.loop v (latestAt.loop cut none table)
        (table.filter (fun entry => decide (cut < entry.1))) := by
    cases hbase : latestAt.loop cut none table with
    | none => rfl
    | some b =>
        have hble : b.1 ≤ v := Nat.le_trans (hbase_le b hbase) hcv
        simp only [latestAt.loop, hble, ↓reduceIte]
  refine hfirst.trans ?_
  by_cases hex : ∃ e ∈ table, cut < e.1 ∧ e.1 ≤ v
  · rw [latestAt_loop_of_exists_gt cut v none table (fun _ h => by cases h) hex]
    exact latestAt_loop_filter_indep_le cut v (latestAt.loop cut none table) none table
      hbase_le (fun _ h => by cases h) hex
  · have hno : ∀ e ∈ table, ¬ (cut < e.1 ∧ e.1 ≤ v) := by
      intro e hm hbad
      exact hex ⟨e, hm, hbad⟩
    have h1 := (latestAt_loop_le_cut_of_none_gt cut v hcv none table hno).1
    have h2 := (latestAt_loop_le_cut_of_none_gt cut v hcv (latestAt.loop cut none table) table hno).2
    rw [h2, h1]

private def maxVersionOf {α : Type} : List (Version × α) → Version
  | [] => 0
  | (v, _) :: rest => max v (maxVersionOf rest)

private theorem le_maxVersionOf {α : Type} :
    ∀ (xs : List (Version × α)) (e : Version × α), e ∈ xs → e.1 ≤ maxVersionOf xs
  | [], _, h => by cases h
  | (v, x) :: rest, e, h => by
      simp only [List.mem_cons] at h
      simp only [maxVersionOf]
      rcases h with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxVersionOf rest e htl) (Nat.le_max_right _ _)

private theorem latestEntry_loop_eq_latestAt_loop {α : Type} (bound : Version) :
    ∀ (best : Option (Version × α)) (xs : List (Version × α)),
      (∀ e ∈ xs, e.1 ≤ bound) →
      latestEntry.loop best xs = latestAt.loop bound best xs := by
  intro best xs
  induction xs generalizing best with
  | nil => intro _; rfl
  | cons hd tl ih =>
      intro hall
      rcases hd with ⟨w, val⟩
      have hw : w ≤ bound := hall (w, val) (by simp)
      have htl : ∀ e ∈ tl, e.1 ≤ bound := fun e hm => hall e (List.mem_cons_of_mem _ hm)
      simp only [latestEntry.loop, latestAt.loop, hw, ↓reduceIte]
      cases best with
      | none => exact ih (some (w, val)) htl
      | some b =>
          dsimp only
          split
          · exact ih (some (w, val)) htl
          · exact ih (some b) htl

/-- `truncateVersioned` 对任意 `cut` 均精确保持全局最新条目 `latestEntry`。 -/
theorem latestEntry_truncateVersioned {α : Type} (table : List (Version × α)) (cut : Version) :
    latestEntry (truncateVersioned table cut) = latestEntry table := by
  let bound := max cut (maxVersionOf table)
  have hcv : cut ≤ bound := Nat.le_max_left _ _
  have htable_le : ∀ e ∈ table, e.1 ≤ bound := fun e hm =>
    Nat.le_trans (le_maxVersionOf table e hm) (Nat.le_max_right _ _)
  have htrunc_le : ∀ e ∈ truncateVersioned table cut, e.1 ≤ bound := by
    intro e hm
    unfold truncateVersioned at hm
    dsimp only at hm
    cases hbase : latestAt table cut with
    | none =>
        rw [hbase] at hm
        simp only [List.mem_filter] at hm
        exact htable_le e hm.1
    | some b =>
        rw [hbase] at hm
        simp only [List.mem_cons, List.mem_filter] at hm
        rcases hm with rfl | ⟨hmt, _⟩
        · exact Nat.le_trans (latestAt_bound_le cut none table (fun _ h => by cases h) e hbase) hcv
        · exact htable_le e hmt
  have h1 : latestEntry (truncateVersioned table cut) = latestAt (truncateVersioned table cut) bound :=
    latestEntry_loop_eq_latestAt_loop bound none (truncateVersioned table cut) htrunc_le
  have h2 : latestEntry table = latestAt table bound :=
    latestEntry_loop_eq_latestAt_loop bound none table htable_le
  rw [h1, h2]
  exact latestAt_truncateVersioned_ge table hcv

/-- `Track.truncate` 保持所有 `v ≥ oldestLiveVersion` 的区间快照查询结果不变。 -/
theorem Track.truncate_spansAt_preserved {V Meta Extras Payload : Type}
    (t : Track V Meta Extras Payload) {cut v : Version} (hcv : cut ≤ v) :
    (t.truncate cut).spansAt v = t.spansAt v := by
  simp only [Track.spansAt, Track.truncate, spansAt_eq_latestAt, latestAt_truncateVersioned_ge _ hcv]

/-- `Track.truncate` 保持所有 `v ≥ oldestLiveVersion` 的时钟查询结果不变。 -/
theorem Track.truncate_editVersionAt_preserved {V Meta Extras Payload : Type}
    (t : Track V Meta Extras Payload) {cut v : Version} (hcv : cut ≤ v) :
    (t.truncate cut).editVersionAt v = t.editVersionAt v := by
  simp only [Track.editVersionAt, Track.truncate, latestAt_truncateVersioned_ge _ hcv]

/-- `Track.truncate` 对任意裁切点都精确保持 `latestSpans`。 -/
theorem Track.truncate_latestSpans_preserved {V Meta Extras Payload : Type}
    (t : Track V Meta Extras Payload) (cut : Version) :
    (t.truncate cut).latestSpans = t.latestSpans := by
  simp only [Track.latestSpans, Track.truncate, latestEntry_truncateVersioned]

/-- `Track.truncate` 保持 `Space.Valid`（复用 A3 `Space.truncate_valid`）。 -/
theorem Track.truncate_space_valid {V Meta Extras Payload : Type}
    {t : Track V Meta Extras Payload} (hs : Space.Valid t.space) (cut : Version) :
    Space.Valid (t.truncate cut).space :=
  (Space.truncate_valid t.space cut hs).1

/-- `Track.truncate` 保持轨道表对齐与 span 合法性检查。 -/
theorem Track.truncate_validateState_preserved {V Meta Extras Payload : Type}
    (t : Track V Meta Extras Payload) (cut : Version) :
    Track.validateState (t.truncate cut) = Track.validateState t := by
  have hids : (t.truncate cut).space.ids = t.space.ids := rfl
  have helem : (t.truncate cut).elementsById = t.elementsById := rfl
  have hspans : (t.truncate cut).latestSpans = t.latestSpans :=
    Track.truncate_latestSpans_preserved t cut
  simp only [Track.validateState, hids, helem, hspans]

/-- 预登记 Patch ID 只扩展墓碑，不改变 Track 的结构字段。 -/
theorem Track.reservePatches_structure {V Meta Extras Payload : Type}
    {t t' : Track V Meta Extras Payload} {patches : List (EditPatch Payload)}
    (h : Track.reservePatches t patches = .ok t') :
    t'.id = t.id ∧ t'.kind = t.kind ∧ t'.space = t.space ∧
      Track.validateState t' = Track.validateState t := by
  unfold Track.reservePatches at h
  cases hv : Track.validateNewPatches t.id t.seenPatchIds patches with
  | error e => rw [hv] at h; cases h
  | ok _ =>
      rw [hv] at h; cases h
      exact ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================
-- 3. 写时 Transport 与 Tempo Echo 的 Patch 守恒律
-- ============================================================

private theorem transportPatchesGo_length {Payload : Type}
    (space : Space ElemId)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError)) :
    ∀ (survAcc : List (EditPatch Payload))
      (deadAcc : List (EditPatch Payload × DeadReason))
      (ps : List (EditPatch Payload)),
      let res := Track.transportPatchesGo space provider survAcc deadAcc ps
      res.1.length + res.2.length = survAcc.length + deadAcc.length + ps.length := by
  intro survAcc deadAcc ps
  induction ps generalizing survAcc deadAcc with
  | nil =>
      simp [Track.transportPatchesGo]
  | cons p rest ih =>
      simp only [Track.transportPatchesGo]
      cases Track.transportOne p space provider with
      | ok res =>
          cases res with
          | ok newAnchor =>
              have h := ih ({ p with anchor := newAnchor } :: survAcc) deadAcc
              simp only [List.length_cons] at h ⊢
              omega
          | clip cov lost =>
              have h := ih survAcc ((p, .transportResult (.clip cov lost)) :: deadAcc)
              simp only [List.length_cons] at h ⊢
              omega
          | ambiguous cands =>
              have h := ih survAcc ((p, .transportResult (.ambiguous cands)) :: deadAcc)
              simp only [List.length_cons] at h ⊢
              omega
          | undefined reason =>
              have h := ih survAcc ((p, .transportResult (.undefined reason)) :: deadAcc)
              simp only [List.length_cons] at h ⊢
              omega
      | error err =>
          have h := ih survAcc ((p, .transportError err) :: deadAcc)
          simp only [List.length_cons] at h ⊢
          omega

/-- 写时 Transport Patch 守恒律：旧 patch 精确二分至 `survivors ⊎ dead`，绝不静默丢失。 -/
theorem Track.transportPatches_conservation {V Meta Extras Payload : Type}
    (t : Track V Meta Extras Payload)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError)) :
    let res := Track.transportPatches t provider
    res.1.length + res.2.length = t.patches.length := by
  have h := transportPatchesGo_length t.space provider ([] : List (EditPatch Payload)) [] t.patches
  simpa [Track.transportPatches] using h

private theorem applyEchoGo_length {Payload : Type} (warp : Warp) :
    ∀ (survAcc : List (EditPatch Payload))
      (deadAcc : List (EditPatch Payload × DeadReason))
      (ps : List (EditPatch Payload)),
      let res := Workspace.applyEchoGo warp survAcc deadAcc ps
      res.1.length + res.2.length = survAcc.length + deadAcc.length + ps.length := by
  intro survAcc deadAcc ps
  induction ps generalizing survAcc deadAcc with
  | nil =>
      simp [Workspace.applyEchoGo]
  | cons p rest ih =>
      simp only [Workspace.applyEchoGo]
      cases Workspace.echoAnchor warp p with
      | ok p' =>
          have h := ih (p' :: survAcc) deadAcc
          simp only [List.length_cons] at h ⊢
          omega
      | error reason =>
          have h := ih survAcc ((p, reason) :: deadAcc)
          simp only [List.length_cons] at h ⊢
          omega

private theorem filter_complement_length {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x rest ih =>
      cases hx : p x <;> simp [hx] <;> omega

/-- `applyEcho` 守恒律：echo 后该轨 `patches.length + deadPatches.length` 精确守恒。 -/
theorem Workspace.applyEcho_conservation {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload) (warp : Warp) :
    let ws' := Workspace.applyEcho ws track warp
    ∃ track', Workspace.fetchTrack ws' track.id = .ok track' ∧
      track'.patches.length + track'.deadPatches.length =
        track.patches.length + track.deadPatches.length := by
  have hlen : (Workspace.applyEchoGo warp [] [] track.patches).1.length +
      (Workspace.applyEchoGo warp [] [] track.patches).2.length = track.patches.length := by
    have h := applyEchoGo_length warp ([] : List (EditPatch Payload)) [] track.patches
    simpa using h
  let res := Workspace.applyEchoGo warp [] [] track.patches
  let track' : Track V Meta Extras Payload :=
    { track with patches := res.1, deadPatches := track.deadPatches ++ res.2 }
  refine ⟨track', ?_, ?_⟩
  · unfold Workspace.applyEcho Workspace.fetchTrack Workspace.putTrack
    cases hg : Workspace.isGlobalId track.id <;>
      simp [track', res, hg, lookupAssoc_putAssoc_eq]
  · simp only [track', res, List.length_append]
    omega

/-- `killFrameAnchors` 守恒律：warp 构造失败可见判死时，所有 patch 精确守恒，非 `:frame` 锚原样保留。 -/
theorem Workspace.killFrameAnchors_conservation {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload)
    (reason : WarpConstructionError) :
    let ws' := Workspace.killFrameAnchors ws track reason
    ∃ track', Workspace.fetchTrack ws' track.id = .ok track' ∧
      track'.patches.length + track'.deadPatches.length =
        track.patches.length + track.deadPatches.length := by
  let isFrame (p : EditPatch Payload) : Bool :=
    match p.anchor with | .metric m => m.coord == .frame | _ => false
  have hpart := filter_complement_length isFrame track.patches
  let track' : Track V Meta Extras Payload :=
    { track with
      patches := track.patches.filter (fun p => !(isFrame p))
      deadPatches := track.deadPatches ++
        (track.patches.filter isFrame).map (fun p => (p, DeadReason.echoWarpFailed reason)) }
  refine ⟨track', ?_, ?_⟩
  · unfold Workspace.killFrameAnchors Workspace.fetchTrack Workspace.putTrack
    dsimp only
    cases hg : Workspace.isGlobalId track.id <;>
      simp only [Bool.false_eq_true, ↓reduceIte, lookupAssoc_putAssoc_eq] <;> rfl
  · simp only [track', List.length_append, List.length_map]
    omega

-- ============================================================
-- 4. Tempo Echo 隔离与不双移定理
-- ============================================================

/-- 若批次未触及 `"global:tempo"`，`echoTempoTransport` 严格为空操作。 -/
theorem Workspace.echoTempoTransport_noop_without_tempo {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (batches : List (TrackBatch V Payload))
    (hno : (batches.map Prod.fst).contains Workspace.tempoGlobalId = false) :
    Workspace.echoTempoTransport ws batches = ws := by
  unfold Workspace.echoTempoTransport
  dsimp only
  rw [hno]
  rfl

/-- 非 `:frame` 锚（Ordinal / Relative / `:tick` Metric）在 `echoAnchor` 下原样不变。 -/
theorem Workspace.echoAnchor_preserves_non_frame {Payload : Type}
    (warp : Warp) (patch : EditPatch Payload)
    (hnon : ∀ m, patch.anchor = .metric m → m.coord ≠ .frame) :
    Workspace.echoAnchor warp patch = .ok patch := by
  unfold Workspace.echoAnchor
  cases ha : patch.anchor with
  | ordinal _ => rfl
  | relative _ => rfl
  | metric m =>
      have hne : m.coord ≠ .frame := hnon m ha
      simp [hne]

/-- `echoTrack` 构造出的 `tempoShift` Warp 必合法（直接复用 B2 `WarpProvider.tempoShift_valid`）。 -/
theorem Workspace.echoTrack_tempoShift_valid
    {stepsOld stepsNew : Option (List WarpProvider.TempoStep)}
    {fps : Coord} {tpqn : Nat} {anchors : List (Anchor.Metric CoordDomain)}
    {warp : Warp}
    (htpqn : 0 < tpqn)
    (hok : WarpProvider.tempoShift stepsOld stepsNew fps tpqn anchors = .ok warp) :
    Warp.Valid warp := by
  have hunpack := hok
  unfold WarpProvider.tempoShift at hunpack
  simp only [bind, Except.bind] at hunpack
  cases hfps : WarpProvider.castFrameRate fps with
  | error e => rw [hfps] at hunpack; cases hunpack
  | ok r =>
      rw [hfps] at hunpack; dsimp only at hunpack
      cases hsOld : WarpProvider.checkTempoSteps stepsOld with
      | error e => rw [hsOld] at hunpack; cases hunpack
      | ok sOld =>
          rw [hsOld] at hunpack; dsimp only at hunpack
          cases hsNew : WarpProvider.checkTempoSteps stepsNew with
          | error e => rw [hsNew] at hunpack; cases hunpack
          | ok sNew =>
              have hRate : (0 : Coord) < fps := by
                unfold WarpProvider.castFrameRate at hfps
                split at hfps
                · assumption
                · cases hfps
              rcases WarpProvider.tempoShift_valid stepsOld stepsNew anchors hRate htpqn hsOld hsNew with
                ⟨w, hwEq, hwValid⟩
              rw [hok] at hwEq
              cases hwEq
              exact hwValid

private theorem fetchTrack_putTrack_ne {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) (track : Track V Meta Extras Payload)
    {tid : TrackId} (hne : tid ≠ track.id) :
    Workspace.fetchTrack (Workspace.putTrack ws track) tid = Workspace.fetchTrack ws tid := by
  unfold Workspace.fetchTrack Workspace.putTrack
  cases hg1 : Workspace.isGlobalId track.id <;> cases hg2 : Workspace.isGlobalId tid <;>
    simp [lookupAssoc_putAssoc_ne _ _ hne]

private theorem fetchTrack_maybeEchoTrack_preserved {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload)
    (iterId : TrackId) (iterTrack : Track V Meta Extras Payload)
    (stepsOld stepsNew : Option (List WarpProvider.TempoStep))
    (touched : List TrackId)
    {tid : TrackId}
    (hskip : iterId ≠ tid ∨
             touched.contains iterId = true ∨
             iterTrack.coordDomain ≠ .tick)
    (hidEq : iterTrack.id = iterId) :
    Workspace.fetchTrack
      (Workspace.maybeEchoTrack ws iterId iterTrack stepsOld stepsNew touched) tid =
    Workspace.fetchTrack ws tid := by
  unfold Workspace.maybeEchoTrack
  split
  · rfl
  · rename_i hcond
    have hnotTouched : touched.contains iterId = false := by
      cases ht : touched.contains iterId
      · rfl
      · exfalso; apply hcond; rw [ht]; rfl
    have htick : iterTrack.coordDomain = .tick := by
      cases hd : iterTrack.coordDomain
      · rfl
      · exfalso; apply hcond; simp [hd]
    have hne : tid ≠ iterTrack.id := by
      rcases hskip with h1 | h2 | h3
      · rw [hidEq]; exact Ne.symm h1
      · rw [hnotTouched] at h2; cases h2
      · exact absurd htick h3
    unfold Workspace.echoTrack
    cases ws.frameRate with
    | none =>
        unfold Workspace.killFrameAnchors
        dsimp only
        exact fetchTrack_putTrack_ne ws _ hne
    | some fps =>
        dsimp only
        cases WarpProvider.tempoShift stepsOld stepsNew fps ws.tpqn
            (Track.metricAnchors iterTrack.patches) with
        | ok warp =>
            unfold Workspace.applyEcho
            dsimp only
            exact fetchTrack_putTrack_ne ws _ hne
        | error err =>
            unfold Workspace.killFrameAnchors
            dsimp only
            exact fetchTrack_putTrack_ne ws _ hne

private theorem fetchTrack_echoFold_preserved {V Meta Extras Payload : Type}
    (stepsOld stepsNew : Option (List WarpProvider.TempoStep))
    (touched : List TrackId) {tid : TrackId} :
    ∀ (entries : List (TrackId × Track V Meta Extras Payload))
      (ws : Workspace V Meta Extras Payload),
      (∀ pair ∈ entries, pair.2.id = pair.1) →
      (∀ pair ∈ entries, pair.1 = tid →
        touched.contains pair.1 = true ∨ pair.2.coordDomain ≠ .tick) →
      Workspace.fetchTrack
        (entries.foldl
          (fun acc (k, tr) => Workspace.maybeEchoTrack acc k tr stepsOld stepsNew touched) ws) tid =
      Workspace.fetchTrack ws tid := by
  intro entries
  induction entries with
  | nil => intro ws _ _; rfl
  | cons hd tl ih =>
      intro ws hallId hallCond
      rcases hd with ⟨k, tr⟩
      simp only [List.foldl_cons]
      have htlId : ∀ p ∈ tl, p.2.id = p.1 := fun p hm => hallId p (List.mem_cons_of_mem _ hm)
      have htlCond : ∀ p ∈ tl, p.1 = tid →
          touched.contains p.1 = true ∨ p.2.coordDomain ≠ .tick :=
        fun p hm heq => hallCond p (List.mem_cons_of_mem _ hm) heq
      rw [ih _ htlId htlCond]
      have hskip : k ≠ tid ∨ touched.contains k = true ∨ tr.coordDomain ≠ .tick := by
        by_cases hk : k = tid
        · exact Or.inr (hallCond (k, tr) (by simp) hk)
        · exact Or.inl hk
      exact fetchTrack_maybeEchoTrack_preserved ws k tr stepsOld stepsNew touched hskip
        (hallId (k, tr) (by simp))

-- ============================================================
-- 5. Workspace.Valid 及其演进不变量
-- ============================================================

/-- 工作区结构合法性：命名空间、`Space.Valid`、三表对齐及全局参数；Patch/Track 身份由独立完整校验与写入口共同保证。 -/
structure Workspace.Valid {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) : Prop where
  tpqn_pos : 0 < ws.tpqn
  frameRate_pos : ∀ r, ws.frameRate = some r → (0 : Coord) < r
  timeSigs_valid : Workspace.validTimeSigsBool ws.timeSigs = true
  globals_nodup : (ws.globals.map Prod.fst).Nodup
  tracks_nodup : (ws.tracks.map Prod.fst).Nodup
  globals_wellFormed : ∀ k t, lookupAssoc ws.globals k = some t →
    Workspace.isGlobalId k = true ∧ t.id = k ∧ Space.Valid t.space ∧ Track.validateState t = .ok ()
  tracks_wellFormed : ∀ k t, lookupAssoc ws.tracks k = some t →
    Workspace.isGlobalId k = false ∧ t.id = k ∧ t.kind.supportsTempoDerive = false ∧
    Space.Valid t.space ∧ Track.validateState t = .ok ()
  tempo_global_capable : ∀ t, lookupAssoc ws.globals Workspace.tempoGlobalId = some t →
    t.kind.supportsTempoDerive = true

/-- tempo 快照只增加历史数据，不改变工作区结构合法性。 -/
theorem Workspace.recordTempoSnapshot_valid {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws)
    (newVersion : Version) (batches : List (TrackBatch V Payload)) :
    Workspace.Valid (Workspace.recordTempoSnapshot ws newVersion batches) := by
  unfold Workspace.recordTempoSnapshot
  split
  · exact { hv with }
  · exact hv

private theorem mem_assoc_imp_lookup_of_nodup {K V : Type} [DecidableEq K] :
    ∀ {xs : List (K × V)}, (xs.map Prod.fst).Nodup →
      ∀ {k : K} {v : V}, (k, v) ∈ xs → lookupAssoc xs k = some v
  | [], _, _, _, hm => by cases hm
  | (k', v') :: rest, hnd, k, v, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd_tl⟩
      simp only [List.mem_cons] at hm
      rcases hm with ⟨rfl, rfl⟩ | htl
      · simp [lookupAssoc]
      · have hk_mem : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k, v), htl, rfl⟩
        have hne : k' ≠ k := fun h => hnot (h ▸ hk_mem)
        simp [lookupAssoc, hne, mem_assoc_imp_lookup_of_nodup hnd_tl htl]

/-- Tempo Echo 不双移定理：同批已触及轨在 `echoTempoTransport` 后原样保持不变。 -/
theorem Workspace.echoTempoTransport_skips_touched {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws)
    (batches : List (TrackBatch V Payload))
    {tid : TrackId} (htouched : (batches.map Prod.fst).contains tid = true) :
    Workspace.fetchTrack (Workspace.echoTempoTransport ws batches) tid =
      Workspace.fetchTrack ws tid := by
  unfold Workspace.echoTempoTransport
  dsimp only
  split
  · apply fetchTrack_echoFold_preserved
    · intro ⟨k, tr⟩ hm
      simp only [Workspace.allTracks, List.mem_append] at hm
      rcases hm with hg | ht
      · exact (hv.globals_wellFormed k tr (mem_assoc_imp_lookup_of_nodup hv.globals_nodup hg)).2.1
      · exact (hv.tracks_wellFormed k tr (mem_assoc_imp_lookup_of_nodup hv.tracks_nodup ht)).2.1
    · intro ⟨k, tr⟩ _ hk
      subst hk
      exact Or.inl htouched
  · rfl

/-- Tempo Echo 音频轨隔离定理：`:frame` 域音频轨绝不受 tempo 变更漂移影响。 -/
theorem Workspace.echoTempoTransport_skips_frame_domain {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws)
    (batches : List (TrackBatch V Payload))
    {tid : TrackId} {t : Track V Meta Extras Payload}
    (hfetch : Workspace.fetchTrack ws tid = .ok t)
    (hdom : t.coordDomain ≠ .tick) :
    Workspace.fetchTrack (Workspace.echoTempoTransport ws batches) tid = .ok t := by
  rw [← hfetch]
  unfold Workspace.echoTempoTransport
  dsimp only
  split
  · apply fetchTrack_echoFold_preserved
    · intro ⟨k, tr⟩ hm
      simp only [Workspace.allTracks, List.mem_append] at hm
      rcases hm with hg | ht
      · exact (hv.globals_wellFormed k tr (mem_assoc_imp_lookup_of_nodup hv.globals_nodup hg)).2.1
      · exact (hv.tracks_wellFormed k tr (mem_assoc_imp_lookup_of_nodup hv.tracks_nodup ht)).2.1
    · intro ⟨k, tr⟩ hm hk
      subst hk
      simp only [Workspace.allTracks, List.mem_append] at hm
      have htr_eq : tr = t := by
        unfold Workspace.fetchTrack at hfetch
        rcases hm with hg | ht
        · have hlk := mem_assoc_imp_lookup_of_nodup hv.globals_nodup hg
          have hgid := (hv.globals_wellFormed k tr hlk).1
          simp only [hgid, ↓reduceIte, hlk] at hfetch
          cases hfetch; rfl
        · have hlk := mem_assoc_imp_lookup_of_nodup hv.tracks_nodup ht
          have hgid := (hv.tracks_wellFormed k tr hlk).1
          simp only [hgid, Bool.false_eq_true, ↓reduceIte, hlk] at hfetch
          cases hfetch; rfl
      rw [htr_eq]
      exact Or.inr hdom
  · rfl

private theorem putTrack_preserves_valid {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws)
    (oldTrack newTrack : Track V Meta Extras Payload)
    (hfetch : Workspace.fetchTrack ws oldTrack.id = .ok oldTrack)
    (hid : newTrack.id = oldTrack.id)
    (hkind : newTrack.kind = oldTrack.kind)
    (hspace : Space.Valid newTrack.space)
    (hstate : Track.validateState newTrack = .ok ()) :
    Workspace.Valid (Workspace.putTrack ws newTrack) := by
  unfold Workspace.putTrack
  rw [hid]
  by_cases hg : Workspace.isGlobalId oldTrack.id = true
  · simp only [hg, ↓reduceIte]
    have hlk_old : lookupAssoc ws.globals oldTrack.id = some oldTrack := by
      unfold Workspace.fetchTrack at hfetch
      simp only [hg, ↓reduceIte] at hfetch
      cases hlk : lookupAssoc ws.globals oldTrack.id with
      | none => rw [hlk] at hfetch; cases hfetch
      | some x => rw [hlk] at hfetch; cases hfetch; rfl
    refine
      { tpqn_pos := hv.tpqn_pos
        frameRate_pos := hv.frameRate_pos
        timeSigs_valid := hv.timeSigs_valid
        globals_nodup := putAssoc_keys_nodup ws.globals oldTrack.id newTrack hv.globals_nodup
        tracks_nodup := hv.tracks_nodup
        globals_wellFormed := ?_
        tracks_wellFormed := hv.tracks_wellFormed
        tempo_global_capable := ?_ }
    · intro k t hlk
      by_cases hk : k = oldTrack.id
      · subst hk
        rw [lookupAssoc_putAssoc_eq] at hlk
        cases hlk
        exact ⟨hg, hid, hspace, hstate⟩
      · rw [lookupAssoc_putAssoc_ne ws.globals newTrack hk] at hlk
        exact hv.globals_wellFormed k t hlk
    · intro t hlk
      by_cases hk : Workspace.tempoGlobalId = oldTrack.id
      · rw [hk, lookupAssoc_putAssoc_eq] at hlk
        cases hlk
        rw [hkind]
        exact hv.tempo_global_capable oldTrack (hk ▸ hlk_old)
      · rw [lookupAssoc_putAssoc_ne ws.globals newTrack hk] at hlk
        exact hv.tempo_global_capable t hlk
  · have hgf : Workspace.isGlobalId oldTrack.id = false := by
      cases h : Workspace.isGlobalId oldTrack.id <;> simp_all
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have hlk_old : lookupAssoc ws.tracks oldTrack.id = some oldTrack := by
      unfold Workspace.fetchTrack at hfetch
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hlk : lookupAssoc ws.tracks oldTrack.id with
      | none => rw [hlk] at hfetch; cases hfetch
      | some x => rw [hlk] at hfetch; cases hfetch; rfl
    have hnotTempo : oldTrack.kind.supportsTempoDerive = false :=
      (hv.tracks_wellFormed oldTrack.id oldTrack hlk_old).2.2.1
    refine
      { tpqn_pos := hv.tpqn_pos
        frameRate_pos := hv.frameRate_pos
        timeSigs_valid := hv.timeSigs_valid
        globals_nodup := hv.globals_nodup
        tracks_nodup := putAssoc_keys_nodup ws.tracks oldTrack.id newTrack hv.tracks_nodup
        globals_wellFormed := hv.globals_wellFormed
        tracks_wellFormed := ?_
        tempo_global_capable := hv.tempo_global_capable }
    · intro k t hlk
      by_cases hk : k = oldTrack.id
      · subst hk
        rw [lookupAssoc_putAssoc_eq] at hlk
        cases hlk
        exact ⟨hgf, hid, by rw [hkind]; exact hnotTempo, hspace, hstate⟩
      · rw [lookupAssoc_putAssoc_ne ws.tracks newTrack hk] at hlk
        exact hv.tracks_wellFormed k t hlk

private theorem fetchTrack_valid_info {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws)
    {tid : TrackId} {t : Track V Meta Extras Payload}
    (hfetch : Workspace.fetchTrack ws tid = .ok t) :
    t.id = tid ∧ Space.Valid t.space ∧ Track.validateState t = .ok () := by
  unfold Workspace.fetchTrack at hfetch
  cases hg : Workspace.isGlobalId tid
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hfetch
    cases hlk : lookupAssoc ws.tracks tid with
    | none => rw [hlk] at hfetch; cases hfetch
    | some x =>
        rw [hlk] at hfetch; cases hfetch
        have hw := hv.tracks_wellFormed tid t hlk
        exact ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
  · simp only [hg, ↓reduceIte] at hfetch
    cases hlk : lookupAssoc ws.globals tid with
    | none => rw [hlk] at hfetch; cases hfetch
    | some x =>
        rw [hlk] at hfetch; cases hfetch
        have hw := hv.globals_wellFormed tid t hlk
        exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- 默认空工作区（含内建 `"global:tempo"`）满足 `Workspace.Valid`。 -/
theorem Workspace.empty_valid {V Meta Extras Payload : Type}
    (id : String) (meta0 : Meta) (extras0 : Extras)
    {tpqn : Nat} {frameRate : Option Coord}
    (htpqn : 0 < tpqn) (hfr : ∀ r, frameRate = some r → (0 : Coord) < r) :
    Workspace.Valid (Workspace.empty (V := V) (Payload := Payload) id meta0 extras0 tpqn frameRate) := by
  have hspace0 : Space.Valid ({ ids := [], seen := [], version := 0, baseVersion := 0, log := [] } : Space ElemId) :=
    { idsNodup := List.nodup_nil
      seenNodup := List.nodup_nil
      idsSubSeen := fun _ h => by cases h
      baseLeVersion := Nat.le_refl 0
      logVersions := List.Pairwise.nil
      logBounds := fun _ h => by cases h
      logWellFormed := fun _ h => by cases h }
  refine
    { tpqn_pos := htpqn
      frameRate_pos := hfr
      timeSigs_valid := by dsimp only [Workspace.empty]; decide
      globals_nodup := by simp [Workspace.empty]
      tracks_nodup := by simp [Workspace.empty]
      globals_wellFormed := ?_
      tracks_wellFormed := fun _ _ h => by simp [Workspace.empty, lookupAssoc] at h
      tempo_global_capable := ?_ }
  · intro k t hlk
    simp only [Workspace.empty, lookupAssoc] at hlk
    split at hlk
    · rename_i hk
      subst hk; cases hlk
      refine ⟨by decide, rfl, hspace0, by rfl⟩
    · cases hlk
  · intro t hlk
    simp only [Workspace.empty, lookupAssoc, ↓reduceIte] at hlk
    cases hlk
    rfl

theorem Workspace.addTrack_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {track : Track V Meta Extras Payload}
    (hv : Workspace.Valid ws) (hspace : Space.Valid track.space)
    (hok : Workspace.addTrack ws track = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion + 1 := by
  unfold Workspace.addTrack at hok
  by_cases hg : Workspace.isGlobalId track.id = true
  · simp [hg] at hok
  · have hgf : Workspace.isGlobalId track.id = false := by
      cases h : Workspace.isGlobalId track.id <;> simp_all
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hdup : (lookupAssoc ws.tracks track.id).isSome = true
    · simp [hdup] at hok
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hret : track.id ∈ ws.seenTrackIds
      · simp [hret] at hok
      · simp [hret] at hok
        by_cases htmp : track.kind.supportsTempoDerive = true
        · simp [htmp] at hok
        · have htmpf : track.kind.supportsTempoDerive = false := by
            cases h : track.kind.supportsTempoDerive <;> simp_all
          simp only [htmpf, Bool.false_eq_true, ↓reduceIte] at hok
          cases hst : Track.validateState track with
          | error e => rw [hst] at hok; cases hok
          | ok _ =>
              rw [hst] at hok
              cases hid : Track.validateIdentityState track with
              | error e => rw [hid] at hok; cases hok
              | ok _ =>
                  rw [hid] at hok; dsimp only at hok
                  cases hdom : Workspace.validatePatchDomains ws track track.patches with
                  | error e => rw [hdom] at hok; cases hok
                  | ok _ =>
                      rw [hdom] at hok; cases hok
                      refine ⟨?_, rfl⟩
                      exact
                        { tpqn_pos := hv.tpqn_pos
                          frameRate_pos := hv.frameRate_pos
                          timeSigs_valid := hv.timeSigs_valid
                          globals_nodup := hv.globals_nodup
                          tracks_nodup := putAssoc_keys_nodup ws.tracks track.id track hv.tracks_nodup
                          globals_wellFormed := hv.globals_wellFormed
                          tracks_wellFormed := fun k t hlk => by
                            by_cases hk : k = track.id
                            · subst hk
                              rw [lookupAssoc_putAssoc_eq] at hlk
                              cases hlk
                              exact ⟨hgf, rfl, htmpf, hspace, hst⟩
                            · rw [lookupAssoc_putAssoc_ne ws.tracks track hk] at hlk
                              exact hv.tracks_wellFormed k t hlk
                          tempo_global_capable := hv.tempo_global_capable }

theorem Workspace.removeTrack_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {tid : TrackId}
    (hv : Workspace.Valid ws) (hok : Workspace.removeTrack ws tid = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion + 1 := by
  unfold Workspace.removeTrack at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hok
      refine ⟨?_, rfl⟩
      exact
        { tpqn_pos := hv.tpqn_pos
          frameRate_pos := hv.frameRate_pos
          timeSigs_valid := hv.timeSigs_valid
          globals_nodup := hv.globals_nodup
          tracks_nodup := removeAssoc_keys_nodup ws.tracks tid hv.tracks_nodup
          globals_wellFormed := hv.globals_wellFormed
          tracks_wellFormed := fun k t hlk => by
            by_cases hk : k = tid
            · subst hk; rw [lookupAssoc_removeAssoc_eq] at hlk; cases hlk
            · rw [lookupAssoc_removeAssoc_ne ws.tracks hk] at hlk
              exact hv.tracks_wellFormed k t hlk
          tempo_global_capable := hv.tempo_global_capable }

theorem Workspace.removeTrack_rejects_global {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) {tid : TrackId}
    (hg : Workspace.isGlobalId tid = true) (hex : (lookupAssoc ws.globals tid).isSome = true) :
    Workspace.removeTrack ws tid = .error (.globalTrackImmutable tid) := by
  simp [Workspace.removeTrack, hg, hex]

theorem Workspace.renameTrack_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {tid : TrackId} {name : Option String}
    (hv : Workspace.Valid ws) (hok : Workspace.renameTrack ws tid name = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  unfold Workspace.renameTrack at hok
  simp only [bind, Except.bind] at hok
  cases hft : Workspace.fetchTrack ws tid with
  | error e => rw [hft] at hok; cases hok
  | ok t =>
      rw [hft] at hok; dsimp only at hok; cases hok
      have ⟨hid, hspace, hst⟩ := fetchTrack_valid_info hv hft
      refine ⟨putTrack_preserves_valid hv t { t with name := name } (hid ▸ hft) rfl rfl hspace hst, ?_⟩
      unfold Workspace.putTrack
      cases Workspace.isGlobalId t.id <;> rfl

theorem Workspace.putTrackMetadata_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {tid : TrackId} {m : Meta}
    (hv : Workspace.Valid ws) (hok : Workspace.putTrackMetadata ws tid m = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  unfold Workspace.putTrackMetadata at hok
  simp only [bind, Except.bind] at hok
  cases hft : Workspace.fetchTrack ws tid with
  | error e => rw [hft] at hok; cases hok
  | ok t =>
      rw [hft] at hok; dsimp only at hok
      cases hst : Track.validateState { t with metadata := m } with
      | error e => rw [hst] at hok; cases hok
      | ok _ =>
          rw [hst] at hok; cases hok
          have ⟨hid, hspace, _⟩ := fetchTrack_valid_info hv hft
          refine ⟨putTrack_preserves_valid hv t { t with metadata := m } (hid ▸ hft) rfl rfl hspace hst, ?_⟩
          unfold Workspace.putTrack
          cases Workspace.isGlobalId t.id <;> rfl

theorem Workspace.putTrackExtras_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {tid : TrackId} {ex : Extras}
    (hv : Workspace.Valid ws) (hok : Workspace.putTrackExtras ws tid ex = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion + 1 := by
  unfold Workspace.putTrackExtras at hok
  simp only [bind, Except.bind] at hok
  cases hft : Workspace.fetchTrack ws tid with
  | error e => rw [hft] at hok; cases hok
  | ok t =>
      rw [hft] at hok; dsimp only at hok
      cases hst : Track.validateState { t with extras := ex } with
      | error e => rw [hst] at hok; cases hok
      | ok _ =>
          rw [hst] at hok; cases hok
          have ⟨hid, hspace, _⟩ := fetchTrack_valid_info hv hft
          have hvBump : Workspace.Valid { ws with editVersion := ws.editVersion + 1 } :=
            { hv with }
          have hftBump : Workspace.fetchTrack { ws with editVersion := ws.editVersion + 1 } t.id = .ok t :=
            hid ▸ hft
          refine ⟨putTrack_preserves_valid hvBump t { t with extras := ex } hftBump rfl rfl hspace hst, ?_⟩
          unfold Workspace.putTrack
          cases Workspace.isGlobalId t.id <;> rfl

theorem Workspace.setTimeSigs_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {events : List TimeSigEvent}
    (hv : Workspace.Valid ws) (hok : Workspace.setTimeSigs ws events = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  unfold Workspace.setTimeSigs at hok
  split at hok
  · rename_i hts
    cases hok
    exact ⟨{ hv with timeSigs_valid := hts }, rfl⟩
  · cases hok

theorem Workspace.truncateTrack_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {tid : TrackId} {cut : Version}
    (hv : Workspace.Valid ws) (hok : Workspace.truncateTrack ws tid cut = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  unfold Workspace.truncateTrack at hok
  simp only [bind, Except.bind] at hok
  cases hft : Workspace.fetchTrack ws tid with
  | error e => rw [hft] at hok; cases hok
  | ok t =>
      rw [hft] at hok; dsimp only at hok; cases hok
      have ⟨hid, hspace, hst⟩ := fetchTrack_valid_info hv hft
      have hst' : Track.validateState (t.truncate cut) = .ok () := by
        rw [Track.truncate_validateState_preserved]; exact hst
      refine ⟨putTrack_preserves_valid hv t (t.truncate cut) (hid ▸ hft) rfl rfl
        (Space.truncate_valid t.space cut hspace).1 hst', ?_⟩
      unfold Workspace.putTrack Track.truncate
      dsimp only
      cases Workspace.isGlobalId t.id <;> rfl

private theorem attachPatch_valid {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) (seq idx : Nat)
    {ws ws' : Workspace V Meta Extras Payload} {p minted : EditPatch Payload}
    (hv : Workspace.Valid ws)
    (hok : Workspace.attachPatch minter seq idx ws p = .ok (ws', minted)) :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  unfold Workspace.attachPatch at hok
  simp only [bind, Except.bind] at hok
  cases hft : Workspace.fetchTrack ws p.trackId with
  | error e => rw [hft] at hok; cases hok
  | ok t =>
      rw [hft] at hok; dsimp only at hok
      cases hchk : Workspace.checkAnchorDomain p t ws with
      | error e => rw [hchk] at hok; cases hok
      | ok _ =>
          rw [hchk] at hok; dsimp only at hok
          cases hres : Track.reservePatches t [Workspace.mintPatchId minter seq idx p] with
          | error e => rw [hres] at hok; cases hok
          | ok reserved =>
              rw [hres] at hok; dsimp only at hok; cases hok
              have ⟨hid, hspace, hst⟩ := fetchTrack_valid_info hv hft
              have ⟨rid, rkind, rspace, rst⟩ := Track.reservePatches_structure hres
              have hspaceR : Space.Valid reserved.space := by simpa only [rspace] using hspace
              have hstR : Track.validateState reserved = .ok () := by rw [rst]; exact hst
              have hvPut := putTrack_preserves_valid hv t
                { reserved with patches := reserved.patches ++ [Workspace.mintPatchId minter seq idx p] }
                (hid ▸ hft) rid rkind hspaceR hstR
              refine ⟨{ hvPut with }, ?_⟩
              unfold Workspace.putTrack
              cases Workspace.isGlobalId reserved.id <;> rfl

private theorem attachPatchesLoop_valid {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) :
    ∀ (idx : Nat) (ws ws' : Workspace V Meta Extras Payload)
      (ps acc minted : List (EditPatch Payload)),
      Workspace.Valid ws →
      Workspace.attachPatchesLoop minter idx ws ps acc = .ok (ws', minted) →
      Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  intro idx ws ws' ps acc minted
  induction ps generalizing idx ws acc with
  | nil =>
      intro hv hok
      simp only [Workspace.attachPatchesLoop] at hok
      cases hok
      exact ⟨hv, rfl⟩
  | cons p rest ih =>
      intro hv hok
      simp only [Workspace.attachPatchesLoop, bind, Except.bind] at hok
      cases ha : Workspace.attachPatch minter ws.nextPatchSeq idx ws p with
      | error e => rw [ha] at hok; cases hok
      | ok res =>
          rcases res with ⟨ws1, m⟩
          rw [ha] at hok; dsimp only at hok
          have ⟨hv1, hev1⟩ := attachPatch_valid minter ws.nextPatchSeq idx hv ha
          have ⟨hv2, hev2⟩ := ih (idx + 1) ws1 (m :: acc) hv1 hok
          exact ⟨hv2, hev2.trans hev1⟩

theorem Workspace.attachPatches_valid {V Meta Extras Payload : Type}
    (minter : PatchIdMinter)
    {ws ws' : Workspace V Meta Extras Payload} {ps minted : List (EditPatch Payload)}
    (hv : Workspace.Valid ws)
    (hok : Workspace.attachPatches minter ws ps = .ok (ws', minted)) :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion :=
  attachPatchesLoop_valid minter 0 ws ws' ps [] minted hv hok

private theorem discardPatchOne_valid {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws)
    (entry : TrackId × PatchId × String) :
    Workspace.Valid (Workspace.discardPatchOne ws entry) ∧
    (Workspace.discardPatchOne ws entry).editVersion = ws.editVersion := by
  rcases entry with ⟨tid, pid, reason⟩
  unfold Workspace.discardPatchOne
  dsimp only
  cases hft : Workspace.fetchTrack ws tid with
  | error _ => exact ⟨hv, rfl⟩
  | ok t =>
      have ⟨hid, hspace, hst⟩ := fetchTrack_valid_info hv hft
      let t' : Track V Meta Extras Payload :=
        { t with
          patches := t.patches.filter (fun p => p.id != some pid)
          deadPatches := t.deadPatches ++
            (t.patches.filter (fun p => p.id == some pid)).map (fun p => (p, DeadReason.discarded reason)) }
      refine ⟨putTrack_preserves_valid hv t t' (hid ▸ hft) rfl rfl hspace hst, ?_⟩
      unfold Workspace.putTrack
      dsimp only
      cases Workspace.isGlobalId t.id <;> rfl

theorem Workspace.discardPatches_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {entries : List (TrackId × PatchId × String)}
    (hv : Workspace.Valid ws) (hok : Workspace.discardPatches ws entries = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion := by
  unfold Workspace.discardPatches at hok
  dsimp only at hok
  split at hok
  · cases hok
  · simp only [bind, Except.bind] at hok
    cases hval : Workspace.validateDiscardRefs ws (entries.map (fun (tid, pid, _) => (tid, pid))) with
    | error e => rw [hval] at hok; cases hok
    | ok _ =>
        rw [hval] at hok; dsimp only at hok; cases hok
        have hfold : ∀ (es : List (TrackId × PatchId × String)) (w : Workspace V Meta Extras Payload),
            Workspace.Valid w →
            Workspace.Valid (es.foldl Workspace.discardPatchOne w) ∧
            (es.foldl Workspace.discardPatchOne w).editVersion = w.editVersion := by
          intro es
          induction es with
          | nil => intro w hw; exact ⟨hw, rfl⟩
          | cons e rest ih =>
              intro w hw
              simp only [List.foldl_cons]
              have ⟨hw1, hev1⟩ := discardPatchOne_valid hw e
              have ⟨hw2, hev2⟩ := ih _ hw1
              exact ⟨hw2, hev2.trans hev1⟩
        exact hfold entries ws hv

theorem Workspace.takeDeadPatches_valid {V Meta Extras Payload : Type}
    {ws : Workspace V Meta Extras Payload} (hv : Workspace.Valid ws) :
    let res := Workspace.takeDeadPatches ws
    Workspace.Valid res.2 ∧ res.2.editVersion = ws.editVersion := by
  dsimp only [Workspace.takeDeadPatches]
  have hfold : ∀ (entries : List (TrackId × Track V Meta Extras Payload))
      (w : Workspace V Meta Extras Payload),
      Workspace.Valid w →
      (∀ p ∈ entries, Workspace.fetchTrack w p.1 = .ok p.2 ∧ p.2.id = p.1) →
      (entries.map Prod.fst).Nodup →
      Workspace.Valid (entries.foldl (fun acc (_, t) => Workspace.putTrack acc { t with deadPatches := [] }) w) ∧
      (entries.foldl (fun acc (_, t) => Workspace.putTrack acc { t with deadPatches := [] }) w).editVersion = w.editVersion := by
    intro entries
    induction entries with
    | nil => intro w hw _ _; exact ⟨hw, rfl⟩
    | cons hd tl ih =>
        intro w hw hall hnd
        rcases hd with ⟨k, t⟩
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hnot, hnd_tl⟩
        have ⟨hft, hid⟩ := hall (k, t) (by simp)
        have ⟨_, hspace, hst⟩ := fetchTrack_valid_info hw hft
        have hw1 : Workspace.Valid (Workspace.putTrack w { t with deadPatches := [] }) :=
          putTrack_preserves_valid hw t { t with deadPatches := [] } (hid ▸ hft) rfl rfl hspace hst
        have hev1 : (Workspace.putTrack w { t with deadPatches := [] }).editVersion = w.editVersion := by
          unfold Workspace.putTrack; cases Workspace.isGlobalId t.id <;> rfl
        have hall1 : ∀ p ∈ tl, Workspace.fetchTrack (Workspace.putTrack w { t with deadPatches := [] }) p.1 = .ok p.2 ∧ p.2.id = p.1 := by
          intro p hm
          have ⟨hftp, hidp⟩ := hall p (List.mem_cons_of_mem _ hm)
          have hne : p.1 ≠ t.id := by
            intro heq
            have hpk : p.1 = k := heq.trans hid
            exact hnot (hpk ▸ List.mem_map.mpr ⟨p, hm, rfl⟩)
          have hft_ne := fetchTrack_putTrack_ne w { t with deadPatches := [] } hne
          exact ⟨hft_ne.trans hftp, hidp⟩
        simp only [List.foldl_cons]
        have ⟨hw2, hev2⟩ := ih _ hw1 hall1 hnd_tl
        exact ⟨hw2, hev2.trans hev1⟩
  have hall0 : ∀ p ∈ Workspace.allTracks ws, Workspace.fetchTrack ws p.1 = .ok p.2 ∧ p.2.id = p.1 := by
    intro ⟨k, t⟩ hm
    simp only [Workspace.allTracks, List.mem_append] at hm
    rcases hm with hg | ht
    · have hlk := mem_assoc_imp_lookup_of_nodup hv.globals_nodup hg
      have ⟨hgid, hid, _, _⟩ := hv.globals_wellFormed k t hlk
      exact ⟨by simp [Workspace.fetchTrack, hgid, hlk], hid⟩
    · have hlk := mem_assoc_imp_lookup_of_nodup hv.tracks_nodup ht
      have ⟨hgid, hid, _, _, _⟩ := hv.tracks_wellFormed k t hlk
      exact ⟨by simp [Workspace.fetchTrack, hgid, hlk], hid⟩
  have hnd0 : ((Workspace.allTracks ws).map Prod.fst).Nodup := by
    simp only [Workspace.allTracks, List.map_append, List.nodup_append]
    refine ⟨hv.globals_nodup, hv.tracks_nodup, ?_⟩
    intro a ha b hb heq
    subst heq
    have hga : (lookupAssoc ws.globals a).isSome := (lookupAssoc_isSome_iff_mem_keys ws.globals a).2 ha
    have hta : (lookupAssoc ws.tracks a).isSome := (lookupAssoc_isSome_iff_mem_keys ws.tracks a).2 hb
    cases hg : lookupAssoc ws.globals a with
    | none => rw [hg] at hga; simp at hga
    | some tg =>
        cases ht : lookupAssoc ws.tracks a with
        | none => rw [ht] at hta; simp at hta
        | some tt =>
            have h1 := (hv.globals_wellFormed a tg hg).1
            have h2 := (hv.tracks_wellFormed a tt ht).1
            rw [h1] at h2; cases h2
  exact hfold (Workspace.allTracks ws) ws hv hall0 hnd0

/-- `applyBatches` 保持 `Workspace.Valid`（利用 A3 `Space.applyBatch_valid`）并严格递增 `editVersion`。 -/
theorem Workspace.applyBatches_valid {V Meta Extras Payload : Type}
    {ws ws' : Workspace V Meta Extras Payload} {expectedVersion : Version}
    {batches : List (TrackBatch V Payload)}
    (hv : Workspace.Valid ws)
    (hok : Workspace.applyBatches ws expectedVersion batches = .ok ws') :
    Workspace.Valid ws' ∧ ws'.editVersion = ws.editVersion + 1 := by
  let HalfValid (touched : List TrackId) (w : Workspace V Meta Extras Payload) : Prop :=
    0 < w.tpqn ∧
    (∀ r, w.frameRate = some r → (0 : Coord) < r) ∧
    Workspace.validTimeSigsBool w.timeSigs = true ∧
    (w.globals.map Prod.fst).Nodup ∧
    (w.tracks.map Prod.fst).Nodup ∧
    (∀ k t, lookupAssoc w.globals k = some t →
      Workspace.isGlobalId k = true ∧ t.id = k ∧ Space.Valid t.space ∧
      (k ∉ touched → Track.validateState t = .ok ())) ∧
    (∀ k t, lookupAssoc w.tracks k = some t →
      Workspace.isGlobalId k = false ∧ t.id = k ∧ t.kind.supportsTempoDerive = false ∧
      Space.Valid t.space ∧ (k ∉ touched → Track.validateState t = .ok ())) ∧
    (∀ t, lookupAssoc w.globals Workspace.tempoGlobalId = some t →
      t.kind.supportsTempoDerive = true)
  have hStepHalf : ∀ (w w1 : Workspace V Meta Extras Payload) (newVer : Version)
      (touched : List TrackId) (bs : List (TrackBatch V Payload)),
      HalfValid touched w →
      Workspace.applyTrackBatches w bs newVer = .ok w1 →
      HalfValid (bs.map Prod.fst ++ touched) w1 ∧ w1.editVersion = w.editVersion := by
    intro w w1 newVer touched bs
    induction bs generalizing w touched with
    | nil =>
        intro hh hrun
        simp only [Workspace.applyTrackBatches, List.foldlM_nil] at hrun
        cases hrun
        exact ⟨hh, rfl⟩
    | cons b rest ih =>
        intro hh hrun
        rcases b with ⟨tid, ops, changes⟩
        simp only [Workspace.applyTrackBatches, List.foldlM_cons, bind, Except.bind] at hrun
        cases hft : Workspace.fetchTrack w tid with
        | error e => rw [hft] at hrun; cases hrun
        | ok tr =>
            rw [hft] at hrun; dsimp only at hrun
            cases hsp : Space.applyBatch tr.space ops with
            | error e => rw [hsp] at hrun; cases hrun
            | ok sp' =>
                rw [hsp] at hrun; dsimp only at hrun
                rcases hh with ⟨htpqn, hfr, hts, hgnd, htnd, hgwf, htwf, htmp⟩
                have htr_info : tr.id = tid ∧ Space.Valid tr.space := by
                  unfold Workspace.fetchTrack at hft
                  cases hg : Workspace.isGlobalId tid
                  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hft
                    cases hlk : lookupAssoc w.tracks tid with
                    | none => rw [hlk] at hft; cases hft
                    | some x =>
                        rw [hlk] at hft; cases hft
                        have hw := htwf tid tr hlk
                        exact ⟨hw.2.1, hw.2.2.2.1⟩
                  · simp only [hg, ↓reduceIte] at hft
                    cases hlk : lookupAssoc w.globals tid with
                    | none => rw [hlk] at hft; cases hft
                    | some x =>
                        rw [hlk] at hft; cases hft
                        have hw := hgwf tid tr hlk
                        exact ⟨hw.2.1, hw.2.2.1⟩
                have hsp'_valid : Space.Valid sp' := (Space.applyBatch_valid htr_info.2 hsp).1
                let trSynced := Track.sync
                  { tr with space := sp', versionClock := tr.recordClock sp'.version newVer }
                  sp'.version changes
                have hdom : Workspace.validatePatchDomains w trSynced changes.patchesAdd = .ok () := by
                  cases h : Workspace.validatePatchDomains w trSynced changes.patchesAdd with
                  | error e => rw [h] at hrun; cases hrun
                  | ok _ => rfl
                rw [hdom] at hrun; dsimp only at hrun
                have hres : ∃ reserved, Track.reservePatches trSynced changes.patchesAdd = .ok reserved := by
                  cases h : Track.reservePatches trSynced changes.patchesAdd with
                  | error e => rw [h] at hrun; cases hrun
                  | ok reserved => exact ⟨reserved, rfl⟩
                rcases hres with ⟨trReserved, hres⟩
                rw [hres] at hrun; dsimp only at hrun
                have ⟨rid, rkind, rspace, _⟩ := Track.reservePatches_structure hres
                have hsync_id : trReserved.id = tid := rid.trans htr_info.1
                have hsync_kind : trReserved.kind = tr.kind := rkind.trans rfl
                have hsync_sp : Space.Valid trReserved.space := by rw [rspace]; exact hsp'_valid
                let trSynced := trReserved
                have hh1 : HalfValid (tid :: touched) (Workspace.putTrack w trReserved) := by
                  unfold Workspace.putTrack
                  rw [hsync_id]
                  by_cases hg : Workspace.isGlobalId tid = true
                  · simp only [hg, ↓reduceIte]
                    have hlk_old : lookupAssoc w.globals tid = some tr := by
                      unfold Workspace.fetchTrack at hft
                      simp only [hg, ↓reduceIte] at hft
                      cases hlk : lookupAssoc w.globals tid with
                      | none => rw [hlk] at hft; cases hft
                      | some x => rw [hlk] at hft; cases hft; rfl
                    refine ⟨htpqn, hfr, hts, putAssoc_keys_nodup w.globals tid trSynced hgnd, htnd, ?_, ?_, ?_⟩
                    · intro k t hlk
                      by_cases hk : k = tid
                      · subst hk
                        rw [lookupAssoc_putAssoc_eq] at hlk; cases hlk
                        exact ⟨hg, hsync_id, hsync_sp, fun hnot => absurd (by simp) hnot⟩
                      · rw [lookupAssoc_putAssoc_ne w.globals trSynced hk] at hlk
                        have hw := hgwf k t hlk
                        exact ⟨hw.1, hw.2.1, hw.2.2.1, fun hnot => hw.2.2.2 (fun hm => hnot (List.mem_cons_of_mem _ hm))⟩
                    · intro k t hlk
                      have hw := htwf k t hlk
                      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun hnot => hw.2.2.2.2 (fun hm => hnot (List.mem_cons_of_mem _ hm))⟩
                    · intro t hlk
                      by_cases hk : Workspace.tempoGlobalId = tid
                      · rw [hk, lookupAssoc_putAssoc_eq] at hlk; cases hlk
                        rw [hsync_kind]
                        exact htmp tr (hk ▸ hlk_old)
                      · rw [lookupAssoc_putAssoc_ne w.globals trSynced hk] at hlk
                        exact htmp t hlk
                  · have hgf : Workspace.isGlobalId tid = false := by
                      cases h : Workspace.isGlobalId tid <;> simp_all
                    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
                    have hlk_old : lookupAssoc w.tracks tid = some tr := by
                      unfold Workspace.fetchTrack at hft
                      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hft
                      cases hlk : lookupAssoc w.tracks tid with
                      | none => rw [hlk] at hft; cases hft
                      | some x => rw [hlk] at hft; cases hft; rfl
                    have hnt : tr.kind.supportsTempoDerive = false := (htwf tid tr hlk_old).2.2.1
                    refine ⟨htpqn, hfr, hts, hgnd, putAssoc_keys_nodup w.tracks tid trSynced htnd, ?_, ?_, htmp⟩
                    · intro k t hlk
                      have hw := hgwf k t hlk
                      exact ⟨hw.1, hw.2.1, hw.2.2.1, fun hnot => hw.2.2.2 (fun hm => hnot (List.mem_cons_of_mem _ hm))⟩
                    · intro k t hlk
                      by_cases hk : k = tid
                      · subst hk
                        rw [lookupAssoc_putAssoc_eq] at hlk; cases hlk
                        exact ⟨hgf, hsync_id, by rw [hsync_kind]; exact hnt, hsync_sp, fun hnot => absurd (by simp) hnot⟩
                      · rw [lookupAssoc_putAssoc_ne w.tracks trSynced hk] at hlk
                        have hw := htwf k t hlk
                        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun hnot => hw.2.2.2.2 (fun hm => hnot (List.mem_cons_of_mem _ hm))⟩
                have hev1 : (Workspace.putTrack w trSynced).editVersion = w.editVersion := by
                  unfold Workspace.putTrack; cases Workspace.isGlobalId trSynced.id <;> rfl
                have ⟨hh2, hev2⟩ := ih (Workspace.putTrack w trSynced) (tid :: touched) hh1 hrun
                refine ⟨?_, hev2.trans hev1⟩
                rcases hh2 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
                refine ⟨a1, a2, a3, a4, a5, ?_, ?_, a8⟩
                · intro k t hlk
                  have hw := a6 k t hlk
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, fun hnot => hw.2.2.2 (by
                    intro hm; apply hnot
                    simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at hm ⊢
                    rcases hm with h1 | (rfl | h2)
                    · exact Or.inr (Or.inl h1)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr h2))⟩
                · intro k t hlk
                  have hw := a7 k t hlk
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun hnot => hw.2.2.2.2 (by
                    intro hm; apply hnot
                    simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at hm ⊢
                    rcases hm with h1 | (rfl | h2)
                    · exact Or.inr (Or.inl h1)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr h2))⟩
  have hValTouched : ∀ (w : Workspace V Meta Extras Payload) (bs : List (TrackBatch V Payload)),
      Workspace.validateTouchedTracks w bs = .ok () →
      ∀ tid ∈ bs.map Prod.fst, ∀ t, Workspace.fetchTrack w tid = .ok t → Track.validateState t = .ok () := by
    intro w bs
    induction bs with
    | nil => intro _ _ hm; cases hm
    | cons b rest ih =>
        intro hvok tid hm t hft
        rcases b with ⟨bid, _, _⟩
        simp only [Workspace.validateTouchedTracks, List.foldlM_cons, bind, Except.bind] at hvok
        cases hfb : Workspace.fetchTrack w bid with
        | error e => rw [hfb] at hvok; cases hvok
        | ok tb =>
            rw [hfb] at hvok; dsimp only at hvok
            cases hst : Track.validateState tb with
            | error e => rw [hst] at hvok; cases hvok
            | ok _ =>
                rw [hst] at hvok; dsimp only at hvok
                simp only [List.map_cons, List.mem_cons] at hm
                rcases hm with rfl | htl
                · rw [hfb] at hft; cases hft; exact hst
                · exact ih hvok tid htl t hft
  have hTransValid : ∀ (w : Workspace V Meta Extras Payload) (bs : List (TrackBatch V Payload)),
      Workspace.Valid w →
      Workspace.Valid (Workspace.transportTouchedTracks w bs) ∧
      (Workspace.transportTouchedTracks w bs).editVersion = w.editVersion := by
    intro w bs hw
    have hStep : ∀ (items : List (TrackId × List (EditPatch Payload))) (x : Workspace V Meta Extras Payload),
        Workspace.Valid x →
        Workspace.Valid (items.foldl (fun acc (tid, pa) => Workspace.transportTrackPatches acc tid pa) x) ∧
        (items.foldl (fun acc (tid, pa) => Workspace.transportTrackPatches acc tid pa) x).editVersion = x.editVersion := by
      intro items
      induction items with
      | nil => intro x hx; exact ⟨hx, rfl⟩
      | cons it rest ih =>
          intro x hx
          rcases it with ⟨tid, pa⟩
          simp only [List.foldl_cons]
          have h1 : Workspace.Valid (Workspace.transportTrackPatches x tid pa) ∧
              (Workspace.transportTrackPatches x tid pa).editVersion = x.editVersion := by
            unfold Workspace.transportTrackPatches
            cases hft : Workspace.fetchTrack x tid with
            | error _ => exact ⟨hx, rfl⟩
            | ok t =>
                dsimp only
                have ⟨hid, hspace, hst⟩ := fetchTrack_valid_info hx hft
                let prov := WarpProvider.forCoord t.coordDomain t.spansByVersion
                  (Track.metricAnchors t.patches) (x.warpContext t)
                let res := Track.transportPatches t (some prov)
                let t' : Track V Meta Extras Payload :=
                  { t with patches := res.1 ++ pa, deadPatches := t.deadPatches ++ res.2 }
                refine ⟨putTrack_preserves_valid hx t t' (hid ▸ hft) rfl rfl hspace hst, ?_⟩
                unfold Workspace.putTrack; cases Workspace.isGlobalId t.id <;> rfl
          have ⟨h2, hev2⟩ := ih _ h1.1
          exact ⟨h2, hev2.trans h1.2⟩
    exact hStep (Workspace.collectTouchedPatches bs) w hw
  have hEchoValid : ∀ (w : Workspace V Meta Extras Payload) (bs : List (TrackBatch V Payload)),
      Workspace.Valid w →
      Workspace.Valid (Workspace.echoTempoTransport w bs) ∧
      (Workspace.echoTempoTransport w bs).editVersion = w.editVersion := by
    intro w bs hw
    unfold Workspace.echoTempoTransport
    dsimp only
    split
    · have hFold : ∀ (entries : List (TrackId × Track V Meta Extras Payload))
          (stepsOld stepsNew : Option (List WarpProvider.TempoStep)) (touched : List TrackId)
          (x : Workspace V Meta Extras Payload),
          Workspace.Valid x →
          (∀ p ∈ entries, ∃ t', Workspace.fetchTrack x p.1 = .ok t' ∧
            p.2.id = p.1 ∧ p.2.kind = t'.kind ∧ Space.Valid p.2.space ∧ Track.validateState p.2 = .ok ()) →
          Workspace.Valid (entries.foldl (fun acc (tid, tr) => Workspace.maybeEchoTrack acc tid tr stepsOld stepsNew touched) x) ∧
          (entries.foldl (fun acc (tid, tr) => Workspace.maybeEchoTrack acc tid tr stepsOld stepsNew touched) x).editVersion = x.editVersion := by
        intro entries stepsOld stepsNew touched
        induction entries with
        | nil => intro x hx _; exact ⟨hx, rfl⟩
        | cons hd tl ih =>
            intro x hx hall
            rcases hd with ⟨k, tr⟩
            have ⟨t', hft, hid, hkind, hspace, hst⟩ := hall (k, tr) (by simp)
            have h1 : Workspace.Valid (Workspace.maybeEchoTrack x k tr stepsOld stepsNew touched) ∧
                (Workspace.maybeEchoTrack x k tr stepsOld stepsNew touched).editVersion = x.editVersion ∧
                ∀ tid, (∃ tx, Workspace.fetchTrack x tid = .ok tx ∧
                  ∃ tx', Workspace.fetchTrack (Workspace.maybeEchoTrack x k tr stepsOld stepsNew touched) tid = .ok tx' ∧
                    tx'.kind = tx.kind) ∨
                  Workspace.fetchTrack (Workspace.maybeEchoTrack x k tr stepsOld stepsNew touched) tid =
                    Workspace.fetchTrack x tid := by
              unfold Workspace.maybeEchoTrack
              split
              · exact ⟨hx, rfl, fun _ => Or.inr rfl⟩
              · have hput : ∀ (trNew : Track V Meta Extras Payload),
                    trNew.id = tr.id → trNew.kind = tr.kind →
                    Space.Valid trNew.space → Track.validateState trNew = .ok () →
                    Workspace.Valid (Workspace.putTrack x trNew) ∧
                    (Workspace.putTrack x trNew).editVersion = x.editVersion ∧
                    ∀ tid, (∃ tx, Workspace.fetchTrack x tid = .ok tx ∧
                      ∃ tx', Workspace.fetchTrack (Workspace.putTrack x trNew) tid = .ok tx' ∧
                        tx'.kind = tx.kind) ∨
                      Workspace.fetchTrack (Workspace.putTrack x trNew) tid = Workspace.fetchTrack x tid := by
                  intro trNew hidN hkindN hspN hstN
                  have ht'id : t'.id = k := (fetchTrack_valid_info hx hft).1
                  refine ⟨putTrack_preserves_valid hx t' trNew (ht'id ▸ hft)
                    (hidN.trans (hid.trans ht'id.symm)) (hkindN.trans hkind) hspN hstN, ?_, ?_⟩
                  · unfold Workspace.putTrack; cases Workspace.isGlobalId trNew.id <;> rfl
                  · intro tid
                    by_cases hkt : tid = trNew.id
                    · subst hkt
                      refine Or.inl ⟨t', ?_, trNew, ?_, hkindN.trans hkind⟩
                      · rw [hidN, hid]; exact hft
                      · unfold Workspace.fetchTrack Workspace.putTrack
                        cases hg : Workspace.isGlobalId trNew.id <;> simp [lookupAssoc_putAssoc_eq]
                    · exact Or.inr (fetchTrack_putTrack_ne x trNew hkt)
                unfold Workspace.echoTrack
                cases x.frameRate with
                | none =>
                    unfold Workspace.killFrameAnchors
                    dsimp only
                    exact hput _ rfl rfl hspace hst
                | some fps =>
                    dsimp only
                    cases WarpProvider.tempoShift stepsOld stepsNew fps x.tpqn (Track.metricAnchors tr.patches) with
                    | ok warp =>
                        unfold Workspace.applyEcho
                        dsimp only
                        exact hput _ rfl rfl hspace hst
                    | error err =>
                        unfold Workspace.killFrameAnchors
                        dsimp only
                        exact hput _ rfl rfl hspace hst
            simp only [List.foldl_cons]
            have hall1 : ∀ p ∈ tl, ∃ t'', Workspace.fetchTrack (Workspace.maybeEchoTrack x k tr stepsOld stepsNew touched) p.1 = .ok t'' ∧
                p.2.id = p.1 ∧ p.2.kind = t''.kind ∧ Space.Valid p.2.space ∧ Track.validateState p.2 = .ok () := by
              intro p hm
              have ⟨t0, hft0, hid0, hkind0, hsp0, hst0⟩ := hall p (List.mem_cons_of_mem _ hm)
              rcases h1.2.2 p.1 with ⟨tx, hftx, tx', hftx', hkx⟩ | heq
              · rw [hft0] at hftx; cases hftx
                exact ⟨tx', hftx', hid0, hkind0.trans hkx.symm, hsp0, hst0⟩
              · rw [heq]
                exact ⟨t0, hft0, hid0, hkind0, hsp0, hst0⟩
            have ⟨h2, hev2⟩ := ih _ h1.1 hall1
            exact ⟨h2, hev2.trans h1.2.1⟩
      apply hFold (Workspace.allTracks w) _ _ _ w hw
      intro ⟨k, tr⟩ hm
      simp only [Workspace.allTracks, List.mem_append] at hm
      rcases hm with hg | ht
      · have hlk := mem_assoc_imp_lookup_of_nodup hw.globals_nodup hg
        have ⟨hgid, hid, hsp, hst⟩ := hw.globals_wellFormed k tr hlk
        exact ⟨tr, by simp [Workspace.fetchTrack, hgid, hlk], hid, rfl, hsp, hst⟩
      · have hlk := mem_assoc_imp_lookup_of_nodup hw.tracks_nodup ht
        have ⟨hgid, hid, _, hsp, hst⟩ := hw.tracks_wellFormed k tr hlk
        exact ⟨tr, by simp [Workspace.fetchTrack, hgid, hlk], hid, rfl, hsp, hst⟩
    · exact ⟨hw, rfl⟩
  unfold Workspace.applyBatches at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · simp only [bind, Except.bind] at hok
      cases h1 : Workspace.applyTrackBatches ws batches (ws.editVersion + 1) with
      | error e => rw [h1] at hok; cases hok
      | ok ws1 =>
          rw [h1] at hok; dsimp only at hok
          cases h2 : Workspace.validateTouchedTracks ws1 batches with
          | error e => rw [h2] at hok; cases hok
          | ok _ =>
              rw [h2] at hok; dsimp only at hok; cases hok
              have hh0 : HalfValid [] ws :=
                ⟨hv.tpqn_pos, hv.frameRate_pos, hv.timeSigs_valid, hv.globals_nodup, hv.tracks_nodup,
                 fun k t hlk =>
                   let hw := hv.globals_wellFormed k t hlk
                   ⟨hw.1, hw.2.1, hw.2.2.1, fun _ => hw.2.2.2⟩,
                 fun k t hlk =>
                   let hw := hv.tracks_wellFormed k t hlk
                   ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun _ => hw.2.2.2.2⟩,
                 hv.tempo_global_capable⟩
              have ⟨hh1, _⟩ := hStepHalf ws ws1 (ws.editVersion + 1) [] batches hh0 h1
              rcases hh1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
              have hv1 : Workspace.Valid ws1 :=
                { tpqn_pos := a1
                  frameRate_pos := a2
                  timeSigs_valid := a3
                  globals_nodup := a4
                  tracks_nodup := a5
                  globals_wellFormed := fun k t hlk =>
                    let hw := a6 k t hlk
                    ⟨hw.1, hw.2.1, hw.2.2.1, by
                      by_cases hm : k ∈ batches.map Prod.fst
                      · exact hValTouched ws1 batches h2 k hm t (by simp [Workspace.fetchTrack, hw.1, hlk])
                      · exact hw.2.2.2 (by simpa using hm)⟩
                  tracks_wellFormed := fun k t hlk =>
                    let hw := a7 k t hlk
                    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, by
                      by_cases hm : k ∈ batches.map Prod.fst
                      · exact hValTouched ws1 batches h2 k hm t (by simp [Workspace.fetchTrack, hw.1, hlk])
                      · exact hw.2.2.2.2 (by simpa using hm)⟩
                  tempo_global_capable := a8 }
              have hv2 : Workspace.Valid { ws1 with editVersion := ws.editVersion + 1 } := { hv1 with }
              have hv2s := Workspace.recordTempoSnapshot_valid hv2 (ws.editVersion + 1) batches
              have hev2s : (Workspace.recordTempoSnapshot
                  { ws1 with editVersion := ws.editVersion + 1 } (ws.editVersion + 1) batches).editVersion =
                  ws.editVersion + 1 := by
                unfold Workspace.recordTempoSnapshot
                split <;> rfl
              have ⟨hv3, hev3⟩ := hTransValid _ batches hv2s
              have ⟨hv4, hev4⟩ := hEchoValid _ batches hv3
              exact ⟨hv4, hev4.trans (hev3.trans hev2s)⟩

-- ============================================================
-- 6. Command.execute 重放幂等定理与合法性保持
-- ============================================================

private theorem mintPatchId_idempotent {Payload : Type}
    (minter : PatchIdMinter) (ev : Version) (idx : Nat) (p : EditPatch Payload) :
    Workspace.mintPatchId minter ev idx (Workspace.mintPatchId minter ev idx p) =
      Workspace.mintPatchId minter ev idx p := by
  cases hp : p.id <;> simp [Workspace.mintPatchId, hp]

private theorem checkAnchorDomain_mint {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) (ev : Version) (idx : Nat)
    (p : EditPatch Payload) (t : Track V Meta Extras Payload)
    (ws : Workspace V Meta Extras Payload) :
    Workspace.checkAnchorDomain (Workspace.mintPatchId minter ev idx p) t ws =
      Workspace.checkAnchorDomain p t ws := by
  cases hp : p.id <;> simp [Workspace.mintPatchId, Workspace.checkAnchorDomain, hp]

private theorem attachPatch_idempotent {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) (ev : Version) (idx : Nat)
    {ws ws' : Workspace V Meta Extras Payload} {p minted : EditPatch Payload}
    (hok : Workspace.attachPatch minter ev idx ws p = .ok (ws', minted)) :
    Workspace.attachPatch minter ev idx ws minted = .ok (ws', minted) := by
  unfold Workspace.attachPatch at hok ⊢
  simp only [bind, Except.bind] at hok ⊢
  cases hft : Workspace.fetchTrack ws p.trackId with
  | error e => rw [hft] at hok; cases hok
  | ok t =>
      rw [hft] at hok; dsimp only at hok
      cases hchk : Workspace.checkAnchorDomain p t ws with
      | error e => rw [hchk] at hok; cases hok
      | ok _ =>
          rw [hchk] at hok; dsimp only at hok
          cases hres : Track.reservePatches t [Workspace.mintPatchId minter ev idx p] with
          | error e => rw [hres] at hok; cases hok
          | ok reserved =>
              rw [hres] at hok; dsimp only at hok; cases hok
              have htid : (Workspace.mintPatchId minter ev idx p).trackId = p.trackId := by
                cases hp : p.id <;> simp [Workspace.mintPatchId, hp]
              rw [htid, hft]
              dsimp only
              rw [checkAnchorDomain_mint, hchk]
              dsimp only
              rw [mintPatchId_idempotent, hres]

private theorem attachPatchesLoop_shift {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) :
    ∀ (j : Nat) (w : Workspace V Meta Extras Payload)
      (ys b1 b2 : List (EditPatch Payload))
      (wFinal : Workspace V Meta Extras Payload)
      (res1 : List (EditPatch Payload)),
      Workspace.attachPatchesLoop minter j w ys b1 = .ok (wFinal, res1) →
      ∃ suffix, res1 = b1.reverse ++ suffix ∧
        Workspace.attachPatchesLoop minter j w ys b2 = .ok (wFinal, b2.reverse ++ suffix) := by
  intro j w ys
  induction ys generalizing j w with
  | nil =>
      intro b1 b2 wF r1 hr1
      simp only [Workspace.attachPatchesLoop] at hr1 ⊢
      cases hr1
      exact ⟨[], by simp, by simp⟩
  | cons y ys' ihy =>
      intro b1 b2 wF r1 hr1
      simp only [Workspace.attachPatchesLoop, bind, Except.bind] at hr1 ⊢
      cases hay : Workspace.attachPatch minter w.nextPatchSeq j w y with
      | error e => rw [hay] at hr1; cases hr1
      | ok ry =>
          rcases ry with ⟨wy, my⟩
          rw [hay] at hr1; dsimp only at hr1 ⊢
          rcases ihy (j + 1) wy (my :: b1) (my :: b2) wF r1 hr1 with ⟨suf, hsuf, hr2⟩
          refine ⟨my :: suf, ?_, ?_⟩
          · rw [hsuf]; simp [List.append_assoc]
          · simpa [List.append_assoc] using hr2

private theorem attachPatchesLoop_idempotent {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) :
    ∀ (idx : Nat) (ws ws' : Workspace V Meta Extras Payload)
      (ps acc minted : List (EditPatch Payload)),
      Workspace.attachPatchesLoop minter idx ws ps acc = .ok (ws', minted) →
      ∃ tail, minted = acc.reverse ++ tail ∧
        Workspace.attachPatchesLoop minter idx ws tail [] = .ok (ws', tail) := by
  intro idx ws ws' ps acc minted
  induction ps generalizing idx ws acc with
  | nil =>
      intro hok
      simp only [Workspace.attachPatchesLoop] at hok
      cases hok
      exact ⟨[], by simp, rfl⟩
  | cons p rest ih =>
      intro hok
      simp only [Workspace.attachPatchesLoop, bind, Except.bind] at hok
      cases ha : Workspace.attachPatch minter ws.nextPatchSeq idx ws p with
      | error e => rw [ha] at hok; cases hok
      | ok res =>
          rcases res with ⟨ws1, m⟩
          rw [ha] at hok; dsimp only at hok
          rcases ih (idx + 1) ws1 (m :: acc) hok with ⟨tail, hminted, hloop⟩
          refine ⟨m :: tail, ?_, ?_⟩
          · rw [hminted]; simp [List.append_assoc]
          · simp only [Workspace.attachPatchesLoop, bind, Except.bind,
              attachPatch_idempotent minter ws.nextPatchSeq idx ha]
            rcases attachPatchesLoop_shift minter (idx + 1) ws1 tail [] [m] ws' tail hloop with
              ⟨suf, hsuf, hres⟩
            simp only [List.reverse_nil, List.nil_append] at hsuf
            rw [← hsuf] at hres
            simpa using hres

theorem Workspace.attachPatches_idempotent {V Meta Extras Payload : Type}
    (minter : PatchIdMinter)
    {ws ws' : Workspace V Meta Extras Payload} {patches minted : List (EditPatch Payload)}
    (hok : Workspace.attachPatches minter ws patches = .ok (ws', minted)) :
    Workspace.attachPatches minter ws minted = .ok (ws', minted) := by
  rcases attachPatchesLoop_idempotent minter 0 ws ws' patches [] minted hok with
    ⟨tail, hEq, hloop⟩
  simp only [List.reverse_nil, List.nil_append] at hEq
  subst hEq
  exact hloop

/--
§12.4 核心桥梁定理：
对全部 11 种命令与任意 `expectedVersion`，只要 `execute` 成功返回 `(ws', resolved)`，
在原状态 `ws` 上以重放模式再跑 `executeReplay minter ws resolved` 必严格幂等地返回 `(ws', resolved)`。
-/
theorem Command.execute_idempotent {V Meta Extras Payload : Type}
    (minter : PatchIdMinter)
    {ws ws' : Workspace V Meta Extras Payload}
    {cmd resolved : Command V Meta Extras Payload}
    {expectedVersion : Option Version}
    (hok : Command.execute minter ws cmd expectedVersion = .ok (ws', resolved)) :
    Command.executeReplay minter ws resolved = .ok (ws', resolved) := by
  unfold Command.executeReplay
  cases cmd with
  | batch batches l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.applyBatches ws (expectedVersion.getD ws.editVersion) batches with
      | error e => rw [h] at hok; cases hok
      | ok w =>
          rw [h] at hok; cases hok
          have heq : expectedVersion.getD ws.editVersion = ws.editVersion := by
            unfold Workspace.applyBatches at h
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i hne
                by_cases he : ws.editVersion = expectedVersion.getD ws.editVersion
                · exact he.symm
                · exact absurd he hne
          rw [heq] at h
          simp [h]
  | attachPatches patches l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.attachPatches minter ws patches with
      | error e => rw [h] at hok; cases hok
      | ok res =>
          rcases res with ⟨w, minted⟩
          rw [h] at hok; cases hok
          simp [Workspace.attachPatches_idempotent minter h]
  | discardPatches entries l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.discardPatches ws entries with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | repatchPatches discards patches l =>
      dsimp only [Command.execute] at hok ⊢
      cases hd : Workspace.discardPatches ws discards with
      | error e => rw [hd] at hok; cases hok
      | ok ws1 =>
          rw [hd] at hok; dsimp only at hok
          cases ha : Workspace.attachPatches minter ws1 patches with
          | error e => rw [ha] at hok; cases hok
          | ok res =>
              rcases res with ⟨ws2, minted⟩
              rw [ha] at hok; cases hok
              simp [hd, Workspace.attachPatches_idempotent minter ha]
  | addTrack track l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.addTrack ws track with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | removeTrack tid l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.removeTrack ws tid with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | renameTrack tid name l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.renameTrack ws tid name with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | putTrackMetadata tid m l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.putTrackMetadata ws tid m with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | putTrackExtras tid ex l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.putTrackExtras ws tid ex with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | setTimeSigs events l =>
      dsimp only [Command.execute] at hok ⊢
      cases h : Workspace.setTimeSigs ws events with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; simp [h]
  | consumeDead drained l =>
      dsimp only [Command.execute] at hok ⊢
      cases hok
      rfl

/-- 直接满足 C1 `History.ReplayConsistent` 契约！ -/
theorem Command.executeReplay_replayConsistent {V Meta Extras Payload : Type}
    (minter : PatchIdMinter) :
    History.ReplayConsistent
      (Command.executeReplay (V := V) (Meta := Meta) (Extras := Extras) (Payload := Payload) minter) := by
  intro ws cmd ws' resolved hok
  exact ⟨resolved, Command.execute_idempotent minter hok⟩

/-- 命令输入的前置轨道合法性（仅 `addTrack` 需保证新轨初始 `Space.Valid`）。 -/
def Command.InputSpaceValid {V Meta Extras Payload : Type} :
    Command V Meta Extras Payload → Prop
  | .addTrack track _ => Space.Valid track.space
  | _ => True

/-- 全部 11 种命令执行后均保持 `Workspace.Valid`。 -/
theorem Command.execute_preserves_valid {V Meta Extras Payload : Type}
    (minter : PatchIdMinter)
    {ws ws' : Workspace V Meta Extras Payload}
    {cmd resolved : Command V Meta Extras Payload}
    {expectedVersion : Option Version}
    (hv : Workspace.Valid ws)
    (hcmd : Command.InputSpaceValid cmd)
    (hok : Command.execute minter ws cmd expectedVersion = .ok (ws', resolved)) :
    Workspace.Valid ws' := by
  cases cmd with
  | batch batches l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.applyBatches ws (expectedVersion.getD ws.editVersion) batches with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.applyBatches_valid hv h).1
  | attachPatches patches l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.attachPatches minter ws patches with
      | error e => rw [h] at hok; cases hok
      | ok res =>
          rcases res with ⟨w, minted⟩
          rw [h] at hok; cases hok
          exact (Workspace.attachPatches_valid minter hv h).1
  | discardPatches entries l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.discardPatches ws entries with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.discardPatches_valid hv h).1
  | repatchPatches discards patches l =>
      dsimp only [Command.execute] at hok
      cases hd : Workspace.discardPatches ws discards with
      | error e => rw [hd] at hok; cases hok
      | ok ws1 =>
          rw [hd] at hok; dsimp only at hok
          cases ha : Workspace.attachPatches minter ws1 patches with
          | error e => rw [ha] at hok; cases hok
          | ok res =>
              rcases res with ⟨ws2, minted⟩
              rw [ha] at hok; cases hok
              have hv1 := (Workspace.discardPatches_valid hv hd).1
              exact (Workspace.attachPatches_valid minter hv1 ha).1
  | addTrack track l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.addTrack ws track with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.addTrack_valid hv hcmd h).1
  | removeTrack tid l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.removeTrack ws tid with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.removeTrack_valid hv h).1
  | renameTrack tid name l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.renameTrack ws tid name with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.renameTrack_valid hv h).1
  | putTrackMetadata tid m l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.putTrackMetadata ws tid m with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.putTrackMetadata_valid hv h).1
  | putTrackExtras tid ex l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.putTrackExtras ws tid ex with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.putTrackExtras_valid hv h).1
  | setTimeSigs events l =>
      dsimp only [Command.execute] at hok
      cases h : Workspace.setTimeSigs ws events with
      | error e => rw [h] at hok; cases hok
      | ok w => rw [h] at hok; cases hok; exact (Workspace.setTimeSigs_valid hv h).1
  | consumeDead drained l =>
      dsimp only [Command.execute] at hok
      cases hok
      exact (Workspace.takeDeadPatches_valid hv).1

-- ============================================================
-- 7. 端到端实例化 C1 History（Workspace + Command）
-- ============================================================

namespace WorkspaceHistory

/-- `Workspace` 历史上的统一命令写入同时保持 C1 `History.Valid` 与全节点 `Workspace.Valid`。 -/
theorem run_valid {V Meta Extras Payload : Type} (minter : PatchIdMinter)
    {sem : Nat → Workspace V Meta Extras Payload}
    {h h' : History (Workspace V Meta Extras Payload) (Command V Meta Extras Payload)}
    (hv : History.Valid (Command.executeReplay minter) sem h)
    (hwsAll : ∀ k, h.rootSeq ≤ k → k ≤ h.seq → Workspace.Valid (sem k))
    {cmd : Command V Meta Extras Payload} {pin : Option NodeId} {label : Option String}
    (hcmd : Command.InputSpaceValid cmd)
    (hrun : History.run (Command.executeReplay minter) h cmd pin label = .ok h') :
    ∃ sem',
      History.Valid (Command.executeReplay minter) sem' h' ∧
      (∀ k, h'.rootSeq ≤ k → k ≤ h'.seq → Workspace.Valid (sem' k)) ∧
      Workspace.Valid h'.present := by
  rcases History.run_valid (Command.executeReplay_replayConsistent minter) hv hrun with
    ⟨sem', hv', hcur', hseq', hsemKeep, _⟩
  have hpres_valid : Workspace.Valid h'.present := by
    unfold History.run at hrun
    simp only [bind, Except.bind] at hrun
    cases hp : History.checkPin h pin with
    | error e => rw [hp] at hrun; cases hrun
    | ok _ =>
        rw [hp] at hrun; dsimp only at hrun
        cases hex : Command.executeReplay minter h.present cmd with
        | error e => rw [hex] at hrun; cases hrun
        | ok res =>
            rcases res with ⟨newWs, resolved⟩
            rw [hex] at hrun; dsimp only at hrun
            cases hrun
            have hcurWs : Workspace.Valid h.present := by
              rw [hv.present_eq]
              exact hwsAll h.cursor hv.window_bounds.1 hv.window_bounds.2
            have hnewValid := Command.execute_preserves_valid minter hcurWs hcmd hex
            have hpresEq : (History.commit (Command.executeReplay minter) h resolved newWs label).present = newWs := by
              unfold History.commit History.squash
              split <;> rfl
            rw [hpresEq]
            exact hnewValid
  have hroot_le : h.rootSeq ≤ h'.rootSeq := by
    unfold History.run at hrun
    simp only [bind, Except.bind] at hrun
    cases hp : History.checkPin h pin with
    | error e => rw [hp] at hrun; cases hrun
    | ok _ =>
        rw [hp] at hrun; dsimp only at hrun
        cases hex : Command.executeReplay minter h.present cmd with
        | error e => rw [hex] at hrun; cases hrun
        | ok res =>
            rcases res with ⟨newWs, resolved⟩
            rw [hex] at hrun; dsimp only at hrun
            cases hrun
            have hraw := History.commitRaw_preSquashValid hv.toPreSquashValid resolved newWs label
              (Command.executeReplay_replayConsistent minter h.present cmd newWs resolved hex)
            have hcur_raw :
                (History.commitRaw h resolved newWs label).seq -
                  (History.commitRaw h resolved newWs label).maxEdges + 1 ≤
                (History.commitRaw h resolved newWs label).cursor := by
              have hmax := hv.maxEdges_pos
              simp only [History.commitRaw]
              dsimp only [NodeId] at hmax ⊢
              omega
            exact (History.squash_valid hraw (Or.inr hcur_raw)).2.2.2.2
  refine ⟨sem', hv', ?_, hpres_valid⟩
  intro k hlo hhi
  by_cases hlast : k = h'.seq
  · rw [hlast, hseq', ← hcur', ← hv'.present_eq]
    exact hpres_valid
  · have hkle : k ≤ h.seq := by
      rw [hseq'] at hhi hlast
      dsimp only [NodeId] at hhi hlast ⊢
      omega
    rw [hsemKeep k hlo hkle]
    exact hwsAll k (Nat.le_trans hroot_le hlo) hkle

/-- `Workspace` 历史上的 `undo` → `redo` 逐位精确往返。 -/
theorem undo_redo_roundtrip {V Meta Extras Payload : Type} (minter : PatchIdMinter)
    {sem : Nat → Workspace V Meta Extras Payload}
    {h h₁ : History (Workspace V Meta Extras Payload) (Command V Meta Extras Payload)}
    (hv : History.Valid (Command.executeReplay minter) sem h)
    (hundo : History.undo (Command.executeReplay minter) h = .ok h₁) :
    History.redo (Command.executeReplay minter) h₁ = .ok h :=
  History.undo_redo_roundtrip hv hundo

/-- `Workspace` 历史快照 `toSnapshot` → `restore` 逐位精确往返。 -/
theorem restore_toSnapshot {V Meta Extras Payload : Type} (minter : PatchIdMinter)
    {sem : Nat → Workspace V Meta Extras Payload}
    {h : History (Workspace V Meta Extras Payload) (Command V Meta Extras Payload)}
    (hv : History.Valid (Command.executeReplay minter) sem h) :
    History.restore (Command.executeReplay minter) (History.toSnapshot h) = .ok h :=
  History.restore_toSnapshot hv

end WorkspaceHistory
end NeumeCore
