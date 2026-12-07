import NeumeCore.Editing.HistoryLaws

/-! 泛型编辑历史提交性质。一步撤销恢复提交前状态要求提交前游标位于全局末端。 -/

set_option autoImplicit false

namespace NeumeCore.Generic

theorem run_single_edge_and_undo_restores {S C E : Type}
    (exec : S → C → Except E (S × C)) (hreplay : History.ReplayConsistent exec)
    {sem : Nat → S} {h h' : History S C}
    (hv : History.Valid exec sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (cmd : C) (pin : Option NodeId) (label : Option String)
    (hrun : History.run exec h cmd pin label = .ok h') :
    h'.seq = h.seq + 1 ∧
    h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo exec h' = .ok hPrev ∧ hPrev.present = h.present := by
  rcases History.run_valid hreplay hv hrun with
    ⟨sem', hv', hcur', hseq', hsem_eq, _⟩
  have hroot_le : h'.rootSeq ≤ h.seq := by
    unfold History.run at hrun
    simp only [bind, Except.bind] at hrun
    cases hpin : History.checkPin h pin with
    | error e => rw [hpin] at hrun; cases hrun
    | ok _ =>
        rw [hpin] at hrun
        cases hex : exec h.present cmd with
        | error e => rw [hex] at hrun; cases hrun
        | ok res =>
            rw [hex] at hrun
            cases hrun
            simp only [History.commit, History.squash, History.commitRaw]
            by_cases hwin : h.seq + 1 - h.rootSeq ≤ h.maxEdges
            · simp only [hwin, ↓reduceIte]
              have hwb := hv.window_bounds
              dsimp only [NodeId] at hwb ⊢
              omega
            · simp only [hwin, ↓reduceIte]
              have hgt_win : h.maxEdges < h.seq + 1 - h.rootSeq :=
                Nat.lt_of_not_le hwin
              have hlt_seq : h.maxEdges < h.seq + 1 :=
                Nat.lt_of_lt_of_le hgt_win (Nat.sub_le _ _)
              have hlt_diff : h.seq + 1 - h.maxEdges < h.seq := by
                rw [Nat.sub_lt_iff_lt_add (Nat.le_of_lt hlt_seq)]
                exact Nat.add_lt_add_left hmax h.seq
              exact hlt_diff
  have hgt : h'.cursor > h'.rootSeq := by
    rw [hcur']
    exact Nat.lt_succ_of_le hroot_le
  rcases History.undo_valid hv' hgt with ⟨hPrev, hundo, hdef, _⟩
  have hsem_prev : sem' (h'.cursor - 1) = sem h.seq := by
    rw [hcur']
    rw [Nat.add_sub_cancel]
    exact hsem_eq h.seq hroot_le (Nat.le_refl h.seq)
  have hpres_eq : hPrev.present = h.present := by
    rw [hdef]
    dsimp only
    rw [hsem_prev, ← htip]
    exact hv.present_eq.symm
  exact ⟨hseq', hcur', hPrev, hundo, hpres_eq⟩

end NeumeCore.Generic

