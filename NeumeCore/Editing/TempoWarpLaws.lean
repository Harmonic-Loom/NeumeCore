import NeumeCore.Editing.WarpProvider
import NeumeCore.Temporal.EvalLaws

set_option autoImplicit false

namespace NeumeCore
namespace WarpProvider

private theorem framesPerTick_pos {milli tpqn : Nat} {fps : Coord}
    (hm : 0 < milli) (hf : 0 < fps) (ht : 0 < tpqn) :
    0 < framesPerTick milli fps tpqn := by
  have hm' : (0 : Coord) < (milli : Coord) := by exact_mod_cast hm
  have ht' : (0 : Coord) < (tpqn : Coord) := by exact_mod_cast ht
  have hnum : (0 : Coord) < (60000 : Coord) * fps := Rat.mul_pos (by decide) hf
  have hden : (0 : Coord) < (milli : Coord) * (tpqn : Coord) := Rat.mul_pos hm' ht'
  rw [framesPerTick, Rat.div_def]
  exact Rat.mul_pos hnum (Rat.inv_pos.mpr hden)

private theorem framesPerTick_ge_minRate {milli maxMilli tpqn : Nat} {fps : Coord}
    (hm : 0 < milli) (hmm : milli ≤ maxMilli) (hf : 0 < fps) (ht : 0 < tpqn) :
    framesPerTick maxMilli fps tpqn ≤ framesPerTick milli fps tpqn := by
  have hm' : (0 : Coord) < (milli : Coord) := by exact_mod_cast hm
  have hM' : (milli : Coord) ≤ (maxMilli : Coord) := by exact_mod_cast hmm
  have ht' : (0 : Coord) < (tpqn : Coord) := by exact_mod_cast ht
  have hmaxPos : (0 : Coord) < (maxMilli : Coord) := by grind
  have hnum : (0 : Coord) < (60000 : Coord) * fps := Rat.mul_pos (by decide) hf
  have hd1 : (0 : Coord) < (milli : Coord) * (tpqn : Coord) := Rat.mul_pos hm' ht'
  have hd2 : (0 : Coord) < (maxMilli : Coord) * (tpqn : Coord) := Rat.mul_pos hmaxPos ht'
  have hdLe : (milli : Coord) * (tpqn : Coord) ≤ (maxMilli : Coord) * (tpqn : Coord) := by
    have hdiff : (0 : Coord) ≤ ((maxMilli : Coord) - (milli : Coord)) * (tpqn : Coord) := by
      by_cases heq : (maxMilli : Coord) - (milli : Coord) = 0
      · simp [heq]
      · exact Rat.le_of_lt (Rat.mul_pos (by grind) ht')
    grind
  have hinv : ((maxMilli : Coord) * (tpqn : Coord))⁻¹ ≤ ((milli : Coord) * (tpqn : Coord))⁻¹ := by
    by_cases hle : ((maxMilli : Coord) * (tpqn : Coord))⁻¹ ≤ ((milli : Coord) * (tpqn : Coord))⁻¹
    · exact hle
    · exfalso
      have hlt : ((milli : Coord) * (tpqn : Coord))⁻¹ < ((maxMilli : Coord) * (tpqn : Coord))⁻¹ :=
        Rat.not_le.mp hle
      have hmul := Rat.mul_lt_mul_of_pos_right hlt hd1
      have hne1 : (milli : Coord) * (tpqn : Coord) ≠ 0 := Rat.ne_of_gt hd1
      rw [Rat.mul_comm _ ((milli : Coord) * (tpqn : Coord)), Rat.mul_inv_cancel _ hne1] at hmul
      have h1 : ((maxMilli : Coord) * (tpqn : Coord))⁻¹ * ((milli : Coord) * (tpqn : Coord)) ≤
          ((maxMilli : Coord) * (tpqn : Coord))⁻¹ * ((maxMilli : Coord) * (tpqn : Coord)) := by
        have hinvPos : 0 < ((maxMilli : Coord) * (tpqn : Coord))⁻¹ := Rat.inv_pos.mpr hd2
        by_cases heq : (milli : Coord) * (tpqn : Coord) = (maxMilli : Coord) * (tpqn : Coord)
        · rw [heq]; exact Rat.le_refl
        · exact Rat.le_of_lt (Rat.mul_lt_mul_of_pos_left (by grind) hinvPos)
      have hne2 : (maxMilli : Coord) * (tpqn : Coord) ≠ 0 := Rat.ne_of_gt hd2
      rw [Rat.mul_comm _ ((maxMilli : Coord) * (tpqn : Coord)), Rat.mul_inv_cancel _ hne2] at h1
      grind
  simp only [framesPerTick, Rat.div_def]
  by_cases heq : ((maxMilli : Coord) * (tpqn : Coord))⁻¹ = ((milli : Coord) * (tpqn : Coord))⁻¹
  · rw [heq]; exact Rat.le_refl
  · exact Rat.le_of_lt (Rat.mul_lt_mul_of_pos_left (by grind) hnum)

private theorem strictlyAscendingNat_tail {x : Nat} {xs : List Nat}
    (h : strictlyAscendingNat (x :: xs) = true) :
    strictlyAscendingNat xs = true ∧ ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => simp [strictlyAscendingNat]
  | cons y ys ih =>
      simp only [strictlyAscendingNat, Bool.and_eq_true, decide_eq_true_eq] at h
      have hsub := ih h.2
      refine ⟨h.2, ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      cases hz with
      | inl hzy => subst z; exact h.1
      | inr hzys => exact Nat.lt_trans h.1 (hsub.2 z hzys)

/-- 连续衔接分段链：首段起点、末段终点以及相邻段在旧域与新像上均精确对接。 -/
def ContiguousAbut : List Piece → Coord → Coord → Coord → Coord → Prop
  | [], lo, hi, newLo, newHi => lo = hi ∧ newLo = newHi
  | [q], lo, hi, newLo, newHi =>
      q.Valid ∧ q.oldStart = lo ∧ q.oldStop = hi ∧ q.newStart = newLo ∧ q.newStop = newHi
  | q :: r :: rest, lo, hi, newLo, newHi =>
      q.Valid ∧ q.oldStart = lo ∧ q.newStart = newLo ∧
        q.oldStop = r.oldStart ∧ q.newStop = r.newStart ∧
        ContiguousAbut (r :: rest) r.oldStart hi r.newStart newHi

theorem ContiguousAbut.validList : ∀ {ps : List Piece} {lo hi newLo newHi : Coord},
    ContiguousAbut ps lo hi newLo newHi → Warp.ValidList ps
  | [], _, _, _, _, _ => ⟨fun _ h => by simp at h, .nil⟩
  | [q], _, _, _, _, h => ⟨fun p hp => by simp at hp; subst p; exact h.1, List.pairwise_singleton _ _⟩
  | q :: r :: rest, lo, hi, newLo, newHi, h => by
      have hTail := ContiguousAbut.validList h.2.2.2.2.2
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        cases hp with
        | inl hpq => subst p; exact h.1
        | inr hpr => exact hTail.1 p (List.mem_cons.mpr hpr)
      · rw [List.pairwise_cons]
        refine ⟨?_, hTail.2⟩
        intro p hp
        simp only [List.mem_cons] at hp
        cases hp with
        | inl hpr =>
            subst p
            exact ⟨by rw [h.2.2.2.1]; exact Rat.le_refl, by rw [h.2.2.2.2.1]; exact Rat.le_refl⟩
        | inr hrest =>
            rcases hTail with ⟨hTailAll, hTailPair⟩
            rw [List.pairwise_cons] at hTailPair
            have hrp := hTailPair.1 p hrest
            have hrV : r.Valid := hTailAll r (by simp)
            exact ⟨Rat.le_trans (by rw [h.2.2.2.1]; exact Rat.le_of_lt hrV.1) hrp.1,
              Rat.le_trans (by rw [h.2.2.2.2.1]; exact Rat.le_of_lt hrV.2) hrp.2⟩

theorem ContiguousAbut.swap : ∀ {ps : List Piece} {lo hi newLo newHi : Coord},
    ContiguousAbut ps lo hi newLo newHi →
    ContiguousAbut (ps.map Piece.swap) newLo newHi lo hi
  | [], _, _, _, _, h => ⟨h.2, h.1⟩
  | [_], _, _, _, _, h =>
      ⟨Piece.swap_valid_iff.mpr h.1, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩
  | _ :: _ :: _, _, _, _, _, h =>
      ⟨Piece.swap_valid_iff.mpr h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1,
        ContiguousAbut.swap h.2.2.2.2.2⟩

private theorem ContiguousAbut.bounds : ∀ {ps : List Piece} {lo hi newLo newHi : Coord},
    ContiguousAbut ps lo hi newLo newHi →
    (∀ p ∈ ps, lo ≤ p.oldStart ∧ p.oldStop ≤ hi ∧ newLo ≤ p.newStart ∧ p.newStop ≤ newHi) ∧
      lo ≤ hi ∧ newLo ≤ newHi
  | [], _, _, _, _, h => ⟨fun _ hm => by simp at hm,
      by rw [h.1]; exact Rat.le_refl, by rw [h.2]; exact Rat.le_refl⟩
  | [q], _, _, _, _, h => by
      have hqV := h.1
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp at hp
        subst p
        exact ⟨by rw [h.2.1]; exact Rat.le_refl, by rw [h.2.2.1]; exact Rat.le_refl,
          by rw [h.2.2.2.1]; exact Rat.le_refl, by rw [h.2.2.2.2]; exact Rat.le_refl⟩
      · rw [← h.2.1, ← h.2.2.1]; exact Rat.le_of_lt hqV.1
      · rw [← h.2.2.2.1, ← h.2.2.2.2]; exact Rat.le_of_lt hqV.2
  | q :: r :: rest, lo, hi, newLo, newHi, h => by
      have ih := ContiguousAbut.bounds h.2.2.2.2.2
      have hqV := h.1
      have hqOld : lo ≤ q.oldStart := by rw [h.2.1]; exact Rat.le_refl
      have hqOldStop : q.oldStop ≤ hi := by rw [h.2.2.2.1]; exact ih.2.1
      have hqNew : newLo ≤ q.newStart := by rw [h.2.2.1]; exact Rat.le_refl
      have hqNewStop : q.newStop ≤ newHi := by rw [h.2.2.2.2.1]; exact ih.2.2
      have hlo_hi : lo ≤ hi := Rat.le_trans hqOld (Rat.le_trans (Rat.le_of_lt hqV.1) hqOldStop)
      have hnew_hi : newLo ≤ newHi := Rat.le_trans hqNew (Rat.le_trans (Rat.le_of_lt hqV.2) hqNewStop)
      refine ⟨?_, hlo_hi, hnew_hi⟩
      intro p hp
      simp only [List.mem_cons] at hp
      cases hp with
      | inl hpq =>
          subst p
          exact ⟨hqOld, hqOldStop, hqNew, hqNewStop⟩
      | inr hpr =>
          have hsub := ih.1 p (List.mem_cons.mpr hpr)
          have hlo_r : lo ≤ r.oldStart :=
            Rat.le_trans hqOld (Rat.le_trans (Rat.le_of_lt hqV.1) (by rw [h.2.2.2.1]; exact Rat.le_refl))
          have hnew_r : newLo ≤ r.newStart :=
            Rat.le_trans hqNew (Rat.le_trans (Rat.le_of_lt hqV.2) (by rw [h.2.2.2.2.1]; exact Rat.le_refl))
          exact ⟨Rat.le_trans hlo_r hsub.1, hsub.2.1, Rat.le_trans hnew_r hsub.2.2.1, hsub.2.2.2⟩

private theorem ContiguousAbut.cover_halfOpen : ∀ {ps : List Piece} {lo hi newLo newHi : Coord},
    ContiguousAbut ps lo hi newLo newHi →
    ∀ x : Coord, lo ≤ x → x < hi →
    ∃ p ∈ ps, p.oldStart ≤ x ∧ x < p.oldStop
  | [], _, _, _, _, h, x, hx1, hx2 => by exfalso; rw [h.1] at hx1; grind
  | [q], _, _, _, _, h, x, hx1, hx2 =>
      ⟨q, by simp, by rw [h.2.1]; exact hx1, by rw [h.2.2.1]; exact hx2⟩
  | q :: r :: rest, lo, hi, newLo, newHi, h, x, hx1, hx2 => by
      by_cases hxq : x < q.oldStop
      · exact ⟨q, by simp, by rw [h.2.1]; exact hx1, hxq⟩
      · have hrx : r.oldStart ≤ x := by rw [← h.2.2.2.1]; exact Rat.not_lt.mp hxq
        rcases ContiguousAbut.cover_halfOpen h.2.2.2.2.2 x hrx hx2 with ⟨p, hp, hp1, hp2⟩
        exact ⟨p, by simp [hp], hp1, hp2⟩

private theorem ContiguousAbut.cover_point : ∀ {ps : List Piece} {lo hi newLo newHi : Coord},
    ContiguousAbut ps lo hi newLo newHi →
    ps ≠ [] →
    ∀ x : Coord, lo ≤ x → x ≤ hi →
    ∃ p ∈ ps, p.oldStart ≤ x ∧ x ≤ p.oldStop
  | [], _, _, _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | [q], _, _, _, _, h, _, x, hx1, hx2 =>
      ⟨q, by simp, by rw [h.2.1]; exact hx1, by rw [h.2.2.1]; exact hx2⟩
  | q :: r :: rest, lo, hi, newLo, newHi, h, _, x, hx1, hx2 => by
      by_cases hxq : x ≤ q.oldStop
      · exact ⟨q, by simp, by rw [h.2.1]; exact hx1, hxq⟩
      · have hrx : r.oldStart ≤ x := by rw [← h.2.2.2.1]; exact Rat.le_of_lt (Rat.not_le.mp hxq)
        rcases ContiguousAbut.cover_point h.2.2.2.2.2 (by simp) x hrx hx2 with ⟨p, hp, hp1, hp2⟩
        exact ⟨p, by simp [hp], hp1, hp2⟩

private theorem lastFragment_hi_ge : ∀ (x : Warp.Fragment) (fs : List Warp.Fragment),
    (∀ f ∈ x :: fs, f.lo ≤ f.hi) →
    (x :: fs).Pairwise (fun f₁ f₂ => f₁.hi ≤ f₂.lo) →
    ∀ f ∈ x :: fs, f.hi ≤ (Warp.lastFragment x fs).hi
  | x, [], _, _, f, hf => by
      simp only [List.mem_singleton] at hf
      subst f
      exact Rat.le_refl
  | x, y :: ys, hB, hP, f, hf => by
      rw [List.pairwise_cons] at hP
      have hB' : ∀ q ∈ y :: ys, q.lo ≤ q.hi := fun q hq => hB q (by simp [hq])
      have ih := lastFragment_hi_ge y ys hB' hP.2
      simp only [Warp.lastFragment]
      simp only [List.mem_cons] at hf
      cases hf with
      | inl hfx =>
          subst f
          have hy_le : y.hi ≤ (Warp.lastFragment y ys).hi := ih y (by simp)
          exact Rat.le_trans (hP.1 y (by simp)) (Rat.le_trans (hB y (by simp)) hy_le)
      | inr hfys => exact ih f (List.mem_cons.mpr hfys)

/-- 任意连续衔接的分段链，对其内部任意闭区间执行 `mapInterval` 必返回 `.ok (.ok img)` 且像落在值域内。 -/
theorem ContiguousAbut.mapInterval_ok {ps : List Piece} {lo hi newLo newHi : Coord}
    (hC : ContiguousAbut ps lo hi newLo newHi) (hne : ps ≠ [])
    {start stop : Coord} (hlo : lo ≤ start) (hss : start ≤ stop) (hhi : stop ≤ hi) :
    ∃ img : Interval,
      Warp.mapInterval (.pieces ps) start stop = .ok (.ok img) ∧
        newLo ≤ img.1 ∧ img.1 ≤ img.2 ∧ img.2 ≤ newHi := by
  have hV : Warp.ValidList ps := hC.validList
  have hF := Warp.fragments_invariants hV hss
  have hPart := Warp.gaps_partition hV hss
  have hnot : ¬ stop < start := Rat.not_lt.mpr hss
  have hFsNe : Warp.fragments ps start stop ≠ [] := by
    rcases hC.cover_point hne start hlo (Rat.le_trans hss hhi) with ⟨q, hq, hq1, hq2⟩
    by_cases hpt : start = stop
    · subst stop
      have hmem : { lo := max q.oldStart start, hi := min q.oldStop start, piece := q } ∈
          Warp.fragments ps start start := by
        rw [Warp.fragments, List.mem_filterMap]
        refine ⟨q, hq, ?_⟩
        have hmax : max q.oldStart start = start := by rw [Rat.max_def]; simp [hq1]
        have hmin : min q.oldStop start = start := by
          rw [Rat.min_def]
          by_cases hqs : q.oldStop ≤ start
          · have : q.oldStop = start := Rat.le_antisymm hqs hq2
            simp [this]
          · simp [hqs]
        simp [hmax, hmin]
      intro hnil; rw [hnil] at hmem; simp at hmem
    · have hlt : start < stop := by grind
      rcases hC.cover_halfOpen start hlo (by grind) with ⟨q', hq', hq'1, hq'2⟩
      have hlo_hi : max q'.oldStart start < min q'.oldStop stop := by grind
      have hmem : { lo := max q'.oldStart start, hi := min q'.oldStop stop, piece := q' } ∈
          Warp.fragments ps start stop := by
        rw [Warp.fragments, List.mem_filterMap]
        refine ⟨q', hq', ?_⟩
        simp [Rat.le_of_lt hlo_hi, hlo_hi]
      intro hnil; rw [hnil] at hmem; simp at hmem
  have hGapsNil : Warp.gaps (Warp.fragments ps start stop) start stop = [] := by
    cases hgs : Warp.gaps (Warp.fragments ps start stop) start stop with
    | nil => rfl
    | cons g _ =>
        exfalso
        have hg : g ∈ Warp.gaps (Warp.fragments ps start stop) start stop := by simp [hgs]
        have hgB := hPart.1 g hg
        have hg1_lt_hi : g.1 < hi := by grind
        rcases hC.cover_halfOpen g.1 (by grind) hg1_lt_hi with ⟨q, hq, hq1, hq2⟩
        have hlt_frag : max q.oldStart start < min q.oldStop stop := by grind
        let frag : Warp.Fragment := { lo := max q.oldStart start, hi := min q.oldStop stop, piece := q }
        have hFragMem : frag ∈ Warp.fragments ps start stop := by
          rw [Warp.fragments, List.mem_filterMap]
          refine ⟨q, hq, ?_⟩
          simp [frag, Rat.le_of_lt hlt_frag, hlt_frag]
        have hDisj := hPart.2.2.1 frag hFragMem g hg
        have hf_lo_le_g1 : frag.lo ≤ g.1 := by grind
        have hg1_lt_f_hi : g.1 < frag.hi := by grind
        grind
  cases hfs : Warp.fragments ps start stop with
  | nil => exact False.elim (hFsNe hfs)
  | cons first rest =>
      have hEmpty : (Warp.gaps (first :: rest) start stop).isEmpty = true := by
        rw [← hfs, hGapsNil]
        rfl
      have hMap : Warp.mapInterval (.pieces ps) start stop =
          .ok (.ok (first.piece.eval start, (if start = stop then first else Warp.lastFragment first rest).piece.eval stop)) := by
        simp [Warp.mapInterval, hnot, hfs, hEmpty]
      have hCov := Warp.mapInterval_ok_covers_all hV hss hMap
      have hFirstMem : first ∈ Warp.fragments ps start stop := by simp [hfs]
      have hFirstP : first.piece ∈ ps := (hF.1 first hFirstMem).1
      have hFirstV : first.piece.Valid := hV.1 first.piece hFirstP
      have hFirstB := (hC.bounds).1 first.piece hFirstP
      have hFirstEval : newLo ≤ first.piece.eval start := by
        have hStartCov := hPart.2.2.2 start ⟨Rat.le_refl, hss⟩ (Or.inl (by rw [hfs]; simp))
        have hFirstLoEq : first.lo = start := by
          rcases hStartCov with ⟨f, hf, hflo, _⟩ | ⟨g, hg, _⟩
          · have hFLe : first.lo ≤ f.lo := by
              rw [hfs] at hf
              simp only [List.mem_cons] at hf
              cases hf with
              | inl heq => subst f; exact Rat.le_refl
              | inr hrest =>
                  have hFP := hF.2
                  rw [hfs, List.pairwise_cons] at hFP
                  exact Rat.le_trans (hF.1 first hFirstMem).2.2.1 (hFP.1 f hrest)
            exact Rat.le_antisymm (Rat.le_trans hFLe hflo) (hF.1 first hFirstMem).2.1
          · rw [hGapsNil] at hg
            simp at hg
        have h1 : newLo ≤ first.piece.newStart := hFirstB.2.2.1
        have h2 : first.piece.newStart ≤ first.piece.eval start := by
          rw [← Piece.eval_oldStart first.piece]
          exact Piece.eval_mono hFirstV (hFirstLoEq ▸ (hF.1 first hFirstMem).2.2.2.2.1)
        exact Rat.le_trans h1 h2
      have hLastEval : (if start = stop then first else Warp.lastFragment first rest).piece.eval stop ≤ newHi := by
        by_cases hpt : start = stop
        · subst stop
          simp only [↓reduceIte]
          have h2 : first.piece.eval start ≤ first.piece.newStop := by
            rw [← Piece.eval_oldStop hFirstV]
            exact Piece.eval_mono hFirstV (Rat.le_trans (hF.1 first hFirstMem).2.1
              (Rat.le_trans (hF.1 first hFirstMem).2.2.1 (hF.1 first hFirstMem).2.2.2.2.2.1))
          exact Rat.le_trans h2 hFirstB.2.2.2
        · simp only [hpt, ↓reduceIte]
          have hLastMem : Warp.lastFragment first rest ∈ Warp.fragments ps start stop := by
            rw [hfs]
            exact Warp.lastFragment_mem first rest
          have hLastP : (Warp.lastFragment first rest).piece ∈ ps := (hF.1 _ hLastMem).1
          have hLastV : (Warp.lastFragment first rest).piece.Valid := hV.1 _ hLastP
          have hLastB := (hC.bounds).1 (Warp.lastFragment first rest).piece hLastP
          have hStopCov := hPart.2.2.2 stop ⟨hss, Rat.le_refl⟩ (Or.inl (by rw [hfs]; simp))
          have hStopInLast : stop ≤ (Warp.lastFragment first rest).hi := by
            rcases hStopCov with ⟨f, hf, _, hfhi⟩ | ⟨g, hg, _⟩
            · rw [hfs] at hf
              have hFB : ∀ q ∈ first :: rest, q.lo ≤ q.hi := fun q hq =>
                (hF.1 q (by rw [hfs]; exact hq)).2.2.1
              have hFP : (first :: rest).Pairwise (fun f₁ f₂ => f₁.hi ≤ f₂.lo) := by
                rw [← hfs]; exact hF.2
              exact Rat.le_trans hfhi (lastFragment_hi_ge first rest hFB hFP f hf)
            · rw [hGapsNil] at hg
              simp at hg
          have h2 : (Warp.lastFragment first rest).piece.eval stop ≤ (Warp.lastFragment first rest).piece.newStop := by
            rw [← Piece.eval_oldStop hLastV]
            exact Piece.eval_mono hLastV (Rat.le_trans hStopInLast (hF.1 _ hLastMem).2.2.2.2.2.1)
          exact Rat.le_trans h2 hLastB.2.2.2
      exact ⟨_, hMap, hFirstEval, hCov.1, hLastEval⟩

private theorem tempoPieces_invariants : ∀ (steps : List TempoStep) (fps : Coord)
    (tpqn maxMilli : Nat) (tUpper fCur : Coord),
    steps.all validStepBool = true →
    strictlyAscendingNat (steps.map Prod.fst) = true →
    (∀ s ∈ steps, s.2 ≤ maxMilli) →
    0 < maxMilli →
    0 < fps →
    0 < tpqn →
    (∃ fEnd, ContiguousAbut (tempoPieces steps fps tpqn tUpper fCur)
      (match steps with | [] => tUpper | (t₀, _) :: _ => min (t₀ : Coord) tUpper)
      tUpper fCur fEnd ∧
      match steps with
      | [] => fEnd = fCur
      | (t₀, _) :: _ =>
          if (t₀ : Coord) < tUpper then
            fCur + framesPerTick maxMilli fps tpqn * (tUpper - (t₀ : Coord)) ≤ fEnd ∧
            tempoPieces steps fps tpqn tUpper fCur ≠ []
          else
            fEnd = fCur)
  | [], _, _, _, tUpper, fCur, _, _, _, _, _, _ => by
      exact ⟨fCur, by simp [tempoPieces, ContiguousAbut], rfl⟩
  | (t₀, m₀) :: rest, fps, tpqn, maxMilli, tUpper, fCur,
      hSteps, hAsc, hMax, hmMax, hfps, htpqn => by
      simp only [List.all_cons, Bool.and_eq_true, validStepBool, decide_eq_true_eq] at hSteps
      have hm₀ : 0 < m₀ := hSteps.1
      have hm₀Max : m₀ ≤ maxMilli := hMax (t₀, m₀) (by simp)
      have hAsc' := strictlyAscendingNat_tail (x := t₀) (xs := rest.map Prod.fst) (by simpa using hAsc)
      have hrate : 0 < framesPerTick m₀ fps tpqn := framesPerTick_pos hm₀ hfps htpqn
      have hrateGe : framesPerTick maxMilli fps tpqn ≤ framesPerTick m₀ fps tpqn :=
        framesPerTick_ge_minRate hm₀ hm₀Max hfps htpqn
      by_cases hltUpper : (t₀ : Coord) < tUpper
      · have hmin0 : min (t₀ : Coord) tUpper = (t₀ : Coord) := by
          rw [Rat.min_def]; simp [Rat.le_of_lt hltUpper]
        cases rest with
        | nil =>
            let fStop := fCur + framesPerTick m₀ fps tpqn * (tUpper - (t₀ : Coord))
            have hpV : ({ oldStart := (t₀ : Coord), oldStop := tUpper, newStart := fCur, newStop := fStop } : Piece).Valid := by
              refine ⟨hltUpper, ?_⟩
              have hdt : 0 < tUpper - (t₀ : Coord) := (Rat.lt_iff_sub_pos _ _).mp hltUpper
              have hmul : 0 < framesPerTick m₀ fps tpqn * (tUpper - (t₀ : Coord)) := Rat.mul_pos hrate hdt
              grind
            refine ⟨fStop, ?_, ?_⟩
            · simp only [tempoPieces, hltUpper, ↓reduceIte, hmin0]
              exact ⟨hpV, rfl, rfl, rfl, rfl⟩
            · simp only [hltUpper, ↓reduceIte, tempoPieces, ne_eq, not_false_eq_true,
                List.cons_ne_nil, and_true]
              have hdt : 0 < tUpper - (t₀ : Coord) := (Rat.lt_iff_sub_pos _ _).mp hltUpper
              have hdiff : 0 ≤ (framesPerTick m₀ fps tpqn - framesPerTick maxMilli fps tpqn) * (tUpper - (t₀ : Coord)) := by
                by_cases heq : framesPerTick m₀ fps tpqn = framesPerTick maxMilli fps tpqn
                · rw [heq, Rat.sub_self, Rat.zero_mul]; exact Rat.le_refl
                · exact Rat.le_of_lt (Rat.mul_pos (by grind) hdt)
              simp only [fStop]
              grind
        | cons step₁ rest₁ =>
            rcases step₁ with ⟨t₁, m₁⟩
            have ht₀₁ : t₀ < t₁ := hAsc'.2 t₁ (by simp)
            have ht₀₁' : (t₀ : Coord) < (t₁ : Coord) := by exact_mod_cast ht₀₁
            let tStop := min (t₁ : Coord) tUpper
            have hltStop : (t₀ : Coord) < tStop := by grind
            let fStop := fCur + framesPerTick m₀ fps tpqn * (tStop - (t₀ : Coord))
            have hpV : ({ oldStart := (t₀ : Coord), oldStop := tStop, newStart := fCur, newStop := fStop } : Piece).Valid := by
              refine ⟨hltStop, ?_⟩
              have hdt : 0 < tStop - (t₀ : Coord) := (Rat.lt_iff_sub_pos _ _).mp hltStop
              have hmul : 0 < framesPerTick m₀ fps tpqn * (tStop - (t₀ : Coord)) := Rat.mul_pos hrate hdt
              grind
            have ih := tempoPieces_invariants ((t₁, m₁) :: rest₁) fps tpqn maxMilli tUpper fStop
              hSteps.2 (by simpa using hAsc'.1) (fun s hs => hMax s (by simp [hs])) hmMax hfps htpqn
            rcases ih with ⟨fEnd, hContigTail, hBoundTail⟩
            by_cases h₁Upper : (t₁ : Coord) < tUpper
            · have htStopEq : tStop = (t₁ : Coord) := by
                dsimp only [tStop]
                rw [Rat.min_def]; simp [Rat.le_of_lt h₁Upper]
              have hmin₁ : min (t₁ : Coord) tUpper = (t₁ : Coord) := htStopEq
              simp only [h₁Upper, ↓reduceIte] at hBoundTail
              have hTailNe : tempoPieces ((t₁, m₁) :: rest₁) fps tpqn tUpper fStop ≠ [] := hBoundTail.2
              cases htail : tempoPieces ((t₁, m₁) :: rest₁) fps tpqn tUpper fStop with
              | nil => exact False.elim (hTailNe htail)
              | cons q qs =>
                  rw [htail] at hContigTail
                  have hqStart : q.oldStart = (t₁ : Coord) ∧ q.newStart = fStop := by
                    cases qs with
                    | nil => exact ⟨by rw [← hmin₁]; exact hContigTail.2.1, hContigTail.2.2.2.1⟩
                    | cons _ _ => exact ⟨by rw [← hmin₁]; exact hContigTail.2.1, hContigTail.2.2.1⟩
                  have hPiecesEq : tempoPieces ((t₀, m₀) :: (t₁, m₁) :: rest₁) fps tpqn tUpper fCur =
                      { oldStart := (t₀ : Coord), oldStop := tStop, newStart := fCur, newStop := fStop } ::
                        q :: qs := by
                    rw [tempoPieces]
                    dsimp only
                    rw [ite_eq_left hltStop]
                    exact congrArg (_ :: ·) htail
                  refine ⟨fEnd, ?_, ?_⟩
                  · dsimp only
                    rw [hPiecesEq, hmin0]
                    refine ⟨hpV, rfl, rfl, ?_, ?_, ?_⟩
                    · rw [hqStart.1, htStopEq]
                    · exact hqStart.2.symm
                    · rw [hqStart.1, hqStart.2]
                      simpa [hmin₁] using hContigTail
                  · simp only [hltUpper, ↓reduceIte, hPiecesEq, ne_eq, not_false_eq_true,
                      List.cons_ne_nil, and_true]
                    have h1 : fCur + framesPerTick maxMilli fps tpqn * ((t₁ : Coord) - (t₀ : Coord)) ≤ fStop := by
                      have hdt : 0 < (t₁ : Coord) - (t₀ : Coord) := (Rat.lt_iff_sub_pos _ _).mp ht₀₁'
                      have hdiff : 0 ≤ (framesPerTick m₀ fps tpqn - framesPerTick maxMilli fps tpqn) * ((t₁ : Coord) - (t₀ : Coord)) := by
                        by_cases heq : framesPerTick m₀ fps tpqn = framesPerTick maxMilli fps tpqn
                        · rw [heq, Rat.sub_self, Rat.zero_mul]; exact Rat.le_refl
                        · exact Rat.le_of_lt (Rat.mul_pos (by grind) hdt)
                      simp only [fStop, htStopEq]
                      grind
                    have h2 := hBoundTail.1
                    grind
            · have hle : tUpper ≤ (t₁ : Coord) := Rat.not_lt.mp h₁Upper
              have htStopEq : tStop = tUpper := by
                dsimp only [tStop]
                rw [Rat.min_def]
                by_cases hteq : (t₁ : Coord) ≤ tUpper
                · have : (t₁ : Coord) = tUpper := Rat.le_antisymm hteq hle
                  simp [this]
                · simp [hteq]
              have hTailNil : tempoPieces ((t₁, m₁) :: rest₁) fps tpqn tUpper fStop = [] := by
                cases rest₁ with
                | nil => simp [tempoPieces, h₁Upper]
                | cons step₂ rest₂ =>
                    rcases step₂ with ⟨t₂, m₂⟩
                    have hmin_le : min (t₂ : Coord) tUpper ≤ tUpper := by
                      rw [Rat.min_def]
                      split
                      · assumption
                      · exact Rat.le_refl
                    have hnot : ¬ (t₁ : Coord) < min (t₂ : Coord) tUpper :=
                      Rat.not_lt.mpr (Rat.le_trans hmin_le hle)
                    rw [tempoPieces]
                    dsimp only
                    exact ite_eq_right hnot
              have hPiecesEq : tempoPieces ((t₀, m₀) :: (t₁, m₁) :: rest₁) fps tpqn tUpper fCur =
                  [{ oldStart := (t₀ : Coord), oldStop := tStop, newStart := fCur, newStop := fStop }] := by
                rw [tempoPieces]
                dsimp only
                rw [ite_eq_left hltStop]
                exact congrArg (_ :: ·) hTailNil
              refine ⟨fStop, ?_, ?_⟩
              · dsimp only
                rw [hPiecesEq, hmin0]
                exact ⟨hpV, rfl, htStopEq, rfl, rfl⟩
              · simp only [hltUpper, ↓reduceIte, hPiecesEq, ne_eq, not_false_eq_true,
                  List.cons_ne_nil, and_true]
                have hdt : 0 < tUpper - (t₀ : Coord) := (Rat.lt_iff_sub_pos _ _).mp hltUpper
                have hdiff : 0 ≤ (framesPerTick m₀ fps tpqn - framesPerTick maxMilli fps tpqn) * (tUpper - (t₀ : Coord)) := by
                  by_cases heq : framesPerTick m₀ fps tpqn = framesPerTick maxMilli fps tpqn
                  · rw [heq, Rat.sub_self, Rat.zero_mul]; exact Rat.le_refl
                  · exact Rat.le_of_lt (Rat.mul_pos (by grind) hdt)
                simp only [fStop, htStopEq]
                grind
      · have hleUpper : tUpper ≤ (t₀ : Coord) := Rat.not_lt.mp hltUpper
        have hmin0 : min (t₀ : Coord) tUpper = tUpper := by
          rw [Rat.min_def]
          by_cases hteq : (t₀ : Coord) ≤ tUpper
          · have : (t₀ : Coord) = tUpper := Rat.le_antisymm hteq hleUpper
            simp [this]
          · simp [hteq]
        have hPiecesNil : tempoPieces ((t₀, m₀) :: rest) fps tpqn tUpper fCur = [] := by
          cases rest with
          | nil => simp [tempoPieces, hltUpper]
          | cons step₁ _ =>
              rcases step₁ with ⟨t₁, _⟩
              have hnot : ¬ (t₀ : Coord) < min (t₁ : Coord) tUpper := by grind
              simp [tempoPieces, hnot]
        refine ⟨fCur, ?_, ?_⟩
        · dsimp only
          rw [hPiecesNil, hmin0]
          exact ⟨rfl, rfl⟩
        · simp [hltUpper]

private theorem maxMilli_spec (steps : List TempoStep) :
    let maxMilli := steps.foldl (fun acc (_, m) => max acc m) 0
    (∀ s ∈ steps, s.2 ≤ maxMilli) ∧
      (steps.all validStepBool = true → steps ≠ [] → 0 < maxMilli) := by
  have hGen : ∀ (xs : List TempoStep) (acc : Nat),
      (∀ s ∈ xs, s.2 ≤ xs.foldl (fun a (_, m) => max a m) acc) ∧
      acc ≤ xs.foldl (fun a (_, m) => max a m) acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons s xs ih =>
        intro acc
        rcases s with ⟨t, m⟩
        simp only [List.foldl_cons]
        have hsub := ih (max acc m)
        refine ⟨?_, Nat.le_trans (Nat.le_max_left acc m) hsub.2⟩
        intro s' hs'
        simp only [List.mem_cons] at hs'
        cases hs' with
        | inl heq =>
            subst s'
            exact Nat.le_trans (Nat.le_max_right acc m) hsub.2
        | inr hxs => exact hsub.1 s' hxs
  have h0 := hGen steps 0
  refine ⟨h0.1, ?_⟩
  intro hValid hne
  cases steps with
  | nil => exact False.elim (hne rfl)
  | cons s rest =>
      simp only [List.all_cons, Bool.and_eq_true, validStepBool, decide_eq_true_eq] at hValid
      have hmPos : 0 < s.2 := by cases s; exact hValid.1
      exact Nat.lt_of_lt_of_le hmPos (h0.1 s (by simp))

/-- 合法 tempo 阶梯在任意上界 `tUpper` 下构造的 `tempoWarp` 必成功且合法。 -/
theorem tempoWarp_valid {steps : List TempoStep} {fps : Coord} {tpqn : Nat} (tUpper : Coord)
    (hSteps : checkTempoSteps (some steps) = .ok steps) (hfps : 0 < fps) (htpqn : 0 < tpqn) :
    ∃ w, tempoWarp steps fps tpqn tUpper = .ok w ∧ w.Valid := by
  cases steps with
  | nil => simp [checkTempoSteps] at hSteps
  | cons s₀ rest =>
      rcases s₀ with ⟨t₀, m₀⟩
      cases t₀ with
      | zero =>
          simp only [checkTempoSteps] at hSteps
          by_cases hcond : ((0, m₀) :: rest).all validStepBool = true ∧
              strictlyAscendingNat (((0, m₀) :: rest).map Prod.fst) = true
          · have hmSpec := maxMilli_spec ((0, m₀) :: rest)
            have hmPos : 0 < ((0, m₀) :: rest).foldl (fun acc (_, m) => max acc m) 0 :=
              hmSpec.2 hcond.1 (by simp)
            have hInv := tempoPieces_invariants ((0, m₀) :: rest) fps tpqn _ tUpper 0
              hcond.1 hcond.2 hmSpec.1 hmPos hfps htpqn
            rcases hInv with ⟨fEnd, hContig, _⟩
            have hVL : Warp.ValidList (tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0) :=
              hContig.validList
            have hFrom := Warp.fromSegments_of_validList hVL
            refine ⟨.pieces (tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0), ?_, ?_⟩
            · simp [tempoWarp, hFrom]
            · exact (Warp.valid_pieces_iff _).mpr hVL
          · exfalso
            have hFalse : (((0, m₀) :: rest).all validStepBool &&
                strictlyAscendingNat (((0, m₀) :: rest).map Prod.fst)) = false := by
              cases hb1 : ((0, m₀) :: rest).all validStepBool
              · rfl
              · cases hb2 : strictlyAscendingNat (((0, m₀) :: rest).map Prod.fst)
                · rfl
                · exact False.elim (hcond ⟨hb1, hb2⟩)
            rw [hFalse] at hSteps
            cases hSteps
      | succ k => simp [checkTempoSteps] at hSteps

/--
当 `tUpper ≥ tickPreimageBound anchors steps fps tpqn` 且 `0 < tUpper` 时，
`tempoWarp` 构造的 `T` 在 `[0, tUpper]` 上的像覆盖所有非负 `:frame` 锚区间，
因此 `T.invert` 对所有此类 `:frame` 锚点必无裁剪地返回落入 `[0, tUpper]` 的原像区间。
-/
theorem tempoWarp_covers_frames {steps : List TempoStep} {fps : Coord} {tpqn : Nat} {tUpper : Coord}
    (anchors : List (Anchor.Metric CoordDomain))
    (hSteps : checkTempoSteps (some steps) = .ok steps) (hfps : 0 < fps) (htpqn : 0 < tpqn)
    (hUpperPos : 0 < tUpper) (hBound : tickPreimageBound anchors steps fps tpqn ≤ tUpper) :
    ∃ ps fEnd,
      tempoWarp steps fps tpqn tUpper = .ok (.pieces ps) ∧
      (.pieces ps : Warp).Valid ∧
      ContiguousAbut ps 0 tUpper 0 fEnd ∧
      ∀ a ∈ anchors, a.coord = .frame → 0 ≤ a.start → a.start ≤ a.stop →
        ∃ pre : Interval,
          Warp.mapInterval (Warp.invert (.pieces ps)) a.start a.stop = .ok (.ok pre) ∧
            0 ≤ pre.1 ∧ pre.1 ≤ pre.2 ∧ pre.2 ≤ tUpper := by
  cases steps with
  | nil => simp [checkTempoSteps] at hSteps
  | cons s₀ rest =>
      rcases s₀ with ⟨t₀, m₀⟩
      cases t₀ with
      | succ k => simp [checkTempoSteps] at hSteps
      | zero =>
          simp only [checkTempoSteps] at hSteps
          by_cases hcond : ((0, m₀) :: rest).all validStepBool = true ∧
              strictlyAscendingNat (((0, m₀) :: rest).map Prod.fst) = true
          · let maxMilli := ((0, m₀) :: rest).foldl (fun acc (_, m) => max acc m) 0
            have hmSpec := maxMilli_spec ((0, m₀) :: rest)
            have hmPos : 0 < maxMilli := hmSpec.2 hcond.1 (by simp)
            have hInv := tempoPieces_invariants ((0, m₀) :: rest) fps tpqn maxMilli tUpper 0
              hcond.1 hcond.2 hmSpec.1 hmPos hfps htpqn
            rcases hInv with ⟨fEnd, hContig, hCov⟩
            have hmin0 : min ((0 : Nat) : Coord) tUpper = 0 := by
              rw [Rat.min_def]; simp [Rat.le_of_lt hUpperPos]
            dsimp only at hContig
            rw [hmin0] at hContig
            have hlt0 : ((0 : Nat) : Coord) < tUpper := by simpa using hUpperPos
            simp only [hlt0, ↓reduceIte] at hCov
            have hVL := hContig.validList
            have hFrom := Warp.fromSegments_of_validList hVL
            have hWarpEq : tempoWarp ((0, m₀) :: rest) fps tpqn tUpper =
                .ok (.pieces (tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0)) := by
              simp [tempoWarp, hFrom]
            refine ⟨tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0, fEnd, hWarpEq,
              (Warp.valid_pieces_iff _).mpr hVL, hContig, ?_⟩
            intro a haMem haCoord haStart haOrder
            -- 证明 `a.stop ≤ maxFrame ≤ framesPerTick maxMilli fps tpqn * tUpper ≤ fEnd`
            let frameCoords := anchors.flatMap fun a =>
              if a.coord = .frame then [a.start, a.stop] else []
            let maxFrame := frameCoords.foldl max (0 : Coord)
            have hFoldMax : ∀ (xs : List Coord) (acc : Coord),
                (∀ x ∈ xs, x ≤ xs.foldl max acc) ∧ acc ≤ xs.foldl max acc := by
              intro xs
              induction xs with
              | nil => intro acc; simp
              | cons y ys ih =>
                  intro acc
                  simp only [List.foldl_cons]
                  have hsub := ih (max acc y)
                  refine ⟨?_, Rat.le_trans (by grind) hsub.2⟩
                  intro x hx
                  simp only [List.mem_cons] at hx
                  cases hx with
                  | inl heq => subst x; exact Rat.le_trans (by grind) hsub.2
                  | inr hys => exact hsub.1 x hys
            have haStopIn : a.stop ∈ frameCoords := by
              rw [List.mem_flatMap]
              exact ⟨a, haMem, by simp [haCoord]⟩
            have haStopLeMax : a.stop ≤ maxFrame := (hFoldMax frameCoords 0).1 a.stop haStopIn
            have hMinRatePos : 0 < framesPerTick maxMilli fps tpqn :=
              framesPerTick_pos hmPos hfps htpqn
            have hMinRateNe : framesPerTick maxMilli fps tpqn ≠ 0 := Rat.ne_of_gt hMinRatePos
            have hBoundEq : tickPreimageBound anchors ((0, m₀) :: rest) fps tpqn =
                maxFrame / framesPerTick maxMilli fps tpqn := by
              simp only [tickPreimageBound, framesPerTick, maxFrame, frameCoords, maxMilli]
              have h1 : (maxMilli : Coord) * (tpqn : Coord) ≠ 0 := by
                have hm' : (0 : Coord) < (maxMilli : Coord) := by exact_mod_cast hmPos
                have ht' : (0 : Coord) < (tpqn : Coord) := by exact_mod_cast htpqn
                exact Rat.ne_of_gt (Rat.mul_pos hm' ht')
              have h2 : (60000 : Coord) * fps ≠ 0 :=
                Rat.ne_of_gt (Rat.mul_pos (by decide) hfps)
              -- `(a * d) / n = a / (n / d)`
              have hinv_inv : (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹)⁻¹ =
                  ((maxMilli : Coord) * (tpqn : Coord)) * ((60000 : Coord) * fps)⁻¹ := by
                have hprod :
                    (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹) *
                      (((maxMilli : Coord) * (tpqn : Coord)) * ((60000 : Coord) * fps)⁻¹) = 1 := by
                  calc
                    (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹) *
                        (((maxMilli : Coord) * (tpqn : Coord)) * ((60000 : Coord) * fps)⁻¹)
                      = (((60000 : Coord) * fps) * ((60000 : Coord) * fps)⁻¹) *
                          (((maxMilli : Coord) * (tpqn : Coord))⁻¹ * ((maxMilli : Coord) * (tpqn : Coord))) := by grind
                    _ = 1 * 1 := by
                          rw [Rat.mul_inv_cancel _ h2, Rat.mul_comm _ ((maxMilli : Coord) * (tpqn : Coord)),
                            Rat.mul_inv_cancel _ h1]
                    _ = 1 := by grind
                have hneP : ((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹ ≠ 0 := by
                  intro hz
                  rw [hz] at hprod
                  grind
                calc
                  (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹)⁻¹
                    = 1 * (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹)⁻¹ := by grind
                  _ = (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹) *
                        (((maxMilli : Coord) * (tpqn : Coord)) * ((60000 : Coord) * fps)⁻¹) *
                        (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹)⁻¹ := by rw [← hprod]
                  _ = (((maxMilli : Coord) * (tpqn : Coord)) * ((60000 : Coord) * fps)⁻¹) *
                        ((((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹) *
                         (((60000 : Coord) * fps) * ((maxMilli : Coord) * (tpqn : Coord))⁻¹)⁻¹) := by grind
                  _ = ((maxMilli : Coord) * (tpqn : Coord)) * ((60000 : Coord) * fps)⁻¹ := by
                        rw [Rat.mul_inv_cancel _ hneP]; grind
              simp only [Rat.div_def]
              rw [hinv_inv, Rat.mul_assoc]
            have hMaxFrameLe : maxFrame ≤ framesPerTick maxMilli fps tpqn * tUpper := by
              rw [hBoundEq] at hBound
              have hdiff : 0 ≤ framesPerTick maxMilli fps tpqn * (tUpper - maxFrame / framesPerTick maxMilli fps tpqn) := by
                by_cases heq : tUpper = maxFrame / framesPerTick maxMilli fps tpqn
                · rw [heq, Rat.sub_self, Rat.mul_zero]; exact Rat.le_refl
                · exact Rat.le_of_lt (Rat.mul_pos hMinRatePos (by grind))
              have hcancel : framesPerTick maxMilli fps tpqn * (maxFrame / framesPerTick maxMilli fps tpqn) = maxFrame := by
                rw [Rat.mul_comm, Rat.div_mul_cancel hMinRateNe]
              grind
            have haStopLeEnd : a.stop ≤ fEnd := by
              have hCov' : framesPerTick maxMilli fps tpqn * tUpper ≤ fEnd := by
                have h0 : (0 : Coord) + framesPerTick maxMilli fps tpqn * (tUpper - ((0 : Nat) : Coord)) =
                    framesPerTick maxMilli fps tpqn * tUpper := by
                  have hz : ((0 : Nat) : Coord) = 0 := rfl
                  rw [hz]
                  grind
                rw [← h0]
                exact hCov.1
              exact Rat.le_trans haStopLeMax (Rat.le_trans hMaxFrameLe hCov')
            have hSwapC := hContig.swap
            have hSwapVL := hSwapC.validList
            have hSwapSort : Warp.sortPieces ((tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0).map Piece.swap) =
                (tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0).map Piece.swap :=
              Warp.validList_sortPieces hSwapVL
            have hSwapNe : (tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0).map Piece.swap ≠ [] := by
              simp [hCov.2]
            rcases hSwapC.mapInterval_ok hSwapNe haStart haOrder haStopLeEnd with
              ⟨pre, hMap, hPre1, hPreOrder, hPre2⟩
            refine ⟨pre, ?_, hPre1, hPreOrder, hPre2⟩
            change Warp.mapInterval (.pieces (Warp.sortPieces ((tempoPieces ((0, m₀) :: rest) fps tpqn tUpper 0).map Piece.swap)))
              a.start a.stop = .ok (.ok pre)
            rw [hSwapSort]
            exact hMap
          · exfalso
            have hFalse : (((0, m₀) :: rest).all validStepBool &&
                strictlyAscendingNat (((0, m₀) :: rest).map Prod.fst)) = false := by
              cases hb1 : ((0, m₀) :: rest).all validStepBool
              · rfl
              · cases hb2 : strictlyAscendingNat (((0, m₀) :: rest).map Prod.fst)
                · rfl
                · exact False.elim (hcond ⟨hb1, hb2⟩)
            rw [hFalse] at hSteps
            cases hSteps

private theorem checkTempoSteps_idempotent {steps : Option (List TempoStep)} {s : List TempoStep}
    (h : checkTempoSteps steps = .ok s) : checkTempoSteps (some s) = .ok s := by
  cases steps with
  | none => simp [checkTempoSteps] at h
  | some xs =>
      cases xs with
      | nil => simp [checkTempoSteps] at h
      | cons s₀ rest =>
          rcases s₀ with ⟨t₀, m₀⟩
          cases t₀ with
          | succ _ => simp [checkTempoSteps] at h
          | zero =>
              simp only [checkTempoSteps] at h
              split at h
              · next hc =>
                  cases h
                  have hc' : (((0, m₀) :: rest).all validStepBool &&
                      strictlyAscendingNat (List.map Prod.fst ((0, m₀) :: rest))) = true := by
                    simpa [List.all_cons] using hc
                  simp only [checkTempoSteps, hc', ↓reduceIte]
              · cases h

/-- `tempoShift` 在合法参数下必返回合法 `Warp`。 -/
theorem tempoShift_valid (stepsOld stepsNew : Option (List TempoStep))
    {frameRate : Coord} {tpqn : Nat} (anchors : List (Anchor.Metric CoordDomain))
    {sOld sNew : List TempoStep}
    (hRate : 0 < frameRate) (htpqn : 0 < tpqn)
    (hOld : checkTempoSteps stepsOld = .ok sOld) (hNew : checkTempoSteps stepsNew = .ok sNew) :
    ∃ w, tempoShift stepsOld stepsNew frameRate tpqn anchors = .ok w ∧ w.Valid := by
  have hCast : castFrameRate frameRate = .ok frameRate := by simp [castFrameRate, hRate]
  have hOld' := checkTempoSteps_idempotent hOld
  have hNew' := checkTempoSteps_idempotent hNew
  by_cases heq : sOld = sNew
  · refine ⟨.identity, ?_, trivial⟩
    simp [tempoShift, bind, Except.bind, hCast, hOld, hNew, heq]
  · let upper := [sOld, sNew].foldl
      (fun acc steps => max acc (tickPreimageBound anchors steps frameRate tpqn)) (0 : Coord)
    rcases tempoWarp_valid upper hOld' hRate htpqn with ⟨tOld, htOld, htOldV⟩
    rcases tempoWarp_valid upper hNew' hRate htpqn with ⟨tNew, htNew, htNewV⟩
    refine ⟨Warp.compose tNew (Warp.invert tOld), ?_,
      Warp.compose_valid htNewV (Warp.invert_valid htOldV)⟩
    have hbeq : (sOld == sNew) = false := beq_false_of_ne heq
    simp only [tempoShift, bind, Except.bind, hCast, hOld, hNew, hbeq]
    change (if false = true then Except.ok Warp.identity
      else do
        let tOld ← tempoWarp sOld frameRate tpqn upper
        let tNew ← tempoWarp sNew frameRate tpqn upper
        Except.ok (Warp.compose tNew (Warp.invert tOld))) =
      Except.ok (Warp.compose tNew (Warp.invert tOld))
    rw [htOld, htNew]
    rfl

/--
`buildFrameOverTick`（`W_frame = T_new ∘ W_tick ∘ T_old⁻¹`）的端到端合法性定理：
只要批内局部意图合法，且上下文提供正帧率、正 TPQN 与合法前后 tempo 阶梯，
构造必成功并返回满足 `Warp.Valid` 的跨坐标系 Warp。
-/
theorem buildFrameOverTick_valid {Id : Type} [DecidableEq Id]
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordDomain))
    (ctx : FrameContext) (version : Version) (ops : List (Op Id))
    (hIntents : ∀ i ∈ batchIntents trackSpans version ops, i.Valid)
    (hRate : 0 < ctx.frameRate) (htpqn : 0 < ctx.tpqn)
    (hTempo : ∀ p, ctx.tempoPairAt version = some p →
      (∃ sOld, checkTempoSteps (some p.1) = .ok sOld) ∧
      (∃ sNew, checkTempoSteps (some p.2) = .ok sNew)) :
    (∃ sOld sNew, ctx.tempoPairAt version = some (sOld, sNew)) ∨
      batchIntents trackSpans version ops = [] →
    ∃ w, buildFrameOverTick trackSpans anchors ctx version ops = .ok w ∧ w.Valid := by
  intro hHasTempo
  cases hBatch : batchIntents trackSpans version ops with
  | nil =>
      exact ⟨.identity, by simp [buildFrameOverTick, hBatch], trivial⟩
  | cons i₀ rest =>
      rcases hHasTempo with ⟨sOld0, sNew0, hPair⟩ | hEmpty
      · rcases hTempo (sOld0, sNew0) hPair with ⟨⟨sOld, hOld⟩, ⟨sNew, hNew⟩⟩
        have hCast : castFrameRate ctx.frameRate = .ok ctx.frameRate := by
          simp [castFrameRate, hRate]
        let intents := i₀ :: rest
        have hIntV : ∀ i ∈ intents, i.Valid := by
          intro i hi; apply hIntents; rw [hBatch]; exact hi
        let dom := frameDomain trackSpans anchors intents [sOld, sNew] ctx.frameRate ctx.tpqn
        rcases warpFromIntents_valid intents dom.1 dom.2 hIntV with ⟨wTick, hwTick, hwTickV⟩
        rcases tempoWarp_valid dom.2 (checkTempoSteps_idempotent hOld) hRate htpqn with ⟨tOld, htOld, htOldV⟩
        rcases tempoWarp_valid dom.2 (checkTempoSteps_idempotent hNew) hRate htpqn with ⟨tNew, htNew, htNewV⟩
        refine ⟨Warp.compose tNew (Warp.compose wTick (Warp.invert tOld)), ?_,
          Warp.compose_valid htNewV (Warp.compose_valid hwTickV (Warp.invert_valid htOldV))⟩
        simp only [buildFrameOverTick, hBatch, hPair, hOld, hNew, hCast, bind, Except.bind]
        change (do
          let wTick ← warpFromIntents intents dom.1 dom.2
          let tOld ← tempoWarp sOld ctx.frameRate ctx.tpqn dom.2
          let tNew ← tempoWarp sNew ctx.frameRate ctx.tpqn dom.2
          Except.ok (Warp.compose tNew (Warp.compose wTick (Warp.invert tOld)))) =
          Except.ok (Warp.compose tNew (Warp.compose wTick (Warp.invert tOld)))
        rw [hwTick, htOld, htNew]
        rfl
      · rw [hBatch] at hEmpty; cases hEmpty

end WarpProvider
end NeumeCore
