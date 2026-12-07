import NeumeCore.Temporal.Warp
import NeumeCore.Temporal.Theorems

set_option autoImplicit false

namespace NeumeCore
namespace Warp

/-! ## A1：`evalAt` 与 `invert` / `compose` 的一般对应关系 -/

theorem evalPieces_some_mem {x y : Coord} : ∀ {ps : List Piece},
    evalPieces ps x = some y →
    ∃ p ∈ ps, p.oldStart ≤ x ∧ x ≤ p.oldStop ∧ y = p.eval x
  | [], h => by simp [evalPieces] at h
  | p :: ps, h => by
      simp only [evalPieces] at h
      by_cases hcond : p.oldStart ≤ x ∧ x ≤ p.oldStop
      · rw [ite_eq_left hcond] at h
        cases h
        exact ⟨p, by simp, hcond.1, hcond.2, rfl⟩
      · rw [ite_eq_right hcond] at h
        rcases evalPieces_some_mem h with ⟨q, hq, hq1, hq2, hqe⟩
        exact ⟨q, by simp [hq], hq1, hq2, hqe⟩

theorem evalAt_some_mem {ps : List Piece} (hV : ValidList ps) {x y : Coord}
    (h : evalAt (.pieces ps) x = some y) :
    ∃ p ∈ ps, p.oldStart ≤ x ∧ x ≤ p.oldStop ∧ p.newStart ≤ y ∧ y ≤ p.newStop ∧ y = p.eval x := by
  rcases evalPieces_some_mem h with ⟨p, hp, hx1, hx2, hy⟩
  have hpV : p.Valid := hV.1 p hp
  have hlow : p.newStart ≤ p.eval x := by
    rw [← Piece.eval_oldStart p]
    exact Piece.eval_mono hpV hx1
  have hhigh : p.eval x ≤ p.newStop := by
    rw [← Piece.eval_oldStop hpV]
    exact Piece.eval_mono hpV hx2
  refine ⟨p, hp, hx1, hx2, ?_, ?_, hy⟩
  · simpa [hy] using hlow
  · simpa [hy] using hhigh

private theorem evalPieces_eq_of_unique {p : Piece} {x : Coord} : ∀ {ps : List Piece},
    (∀ q ∈ ps, q.oldStart ≤ x ∧ x ≤ q.oldStop → q = p) →
    p ∈ ps →
    p.oldStart ≤ x ∧ x ≤ p.oldStop →
    evalPieces ps x = some (p.eval x)
  | [], _, hmem, _ => by simp at hmem
  | q :: qs, huniq, hmem, hx => by
      simp only [evalPieces]
      by_cases hqx : q.oldStart ≤ x ∧ x ≤ q.oldStop
      · have hqp : q = p := huniq q (by simp) hqx
        subst q
        simp [hqx]
      · simp only [hqx, ↓reduceIte]
        have hmem' : p ∈ qs := by
          simp only [List.mem_cons] at hmem
          cases hmem with
          | inl hpq =>
              subst q
              exact False.elim (hqx hx)
          | inr hqs => exact hqs
        exact evalPieces_eq_of_unique (fun r hr hrx => huniq r (by simp [hr]) hrx) hmem' hx

/-- 在合法分段 Warp 某一段的严格内点处，`evalAt` 必由该段唯一求值。 -/
theorem evalAt_interior {ps : List Piece} (hV : ValidList ps) {p : Piece} (hp : p ∈ ps)
    {x : Coord} (hx1 : p.oldStart < x) (hx2 : x < p.oldStop) :
    evalAt (.pieces ps) x = some (p.eval x) := by
  refine evalPieces_eq_of_unique ?_ hp ⟨Rat.le_of_lt hx1, Rat.le_of_lt hx2⟩
  intro q hq hqx
  rcases validList_trichotomy hV hp hq with heq | hpq | hqp
  · exact heq.symm
  · exfalso; grind
  · exfalso; grind

/-- 在严格内点处，`invert` 与 `evalAt` 精确互逆。 -/
theorem evalAt_invert_of_interior {ps : List Piece} (hV : ValidList ps) {p : Piece} (hp : p ∈ ps)
    {x : Coord} (hx1 : p.oldStart < x) (hx2 : x < p.oldStop) :
    evalAt (.pieces ps) x = some (p.eval x) ∧
      evalAt (invert (.pieces ps)) (p.eval x) = some x := by
  have hpV : p.Valid := hV.1 p hp
  have hEv : evalAt (.pieces ps) x = some (p.eval x) := evalAt_interior hV hp hx1 hx2
  have hSwapV : ValidList (ps.map Piece.swap) := validList_map_swap hV
  have hSort : sortPieces (ps.map Piece.swap) = ps.map Piece.swap := validList_sortPieces hSwapV
  have hSwapMem : p.swap ∈ ps.map Piece.swap := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hy1 : p.swap.oldStart < p.eval x := by
    change p.newStart < p.eval x
    rw [← Piece.eval_oldStart p]
    exact Piece.eval_strictMono hpV hx1
  have hy2 : p.eval x < p.swap.oldStop := by
    change p.eval x < p.newStop
    rw [← Piece.eval_oldStop hpV]
    exact Piece.eval_strictMono hpV hx2
  have hInv : evalAt (invert (.pieces ps)) (p.eval x) = some (p.swap.eval (p.eval x)) := by
    change evalAt (.pieces (sortPieces (ps.map Piece.swap))) (p.eval x) = some (p.swap.eval (p.eval x))
    rw [hSort]
    exact evalAt_interior hSwapV hSwapMem hy1 hy2
  rw [Piece.swap_eval, Piece.evalInverse_eval hpV] at hInv
  exact ⟨hEv, hInv⟩

/-- 复合点求值的可靠性：任意定义在 `compose outer inner` 上的点，必同时落在内、外某两段并按顺次求值。 -/
theorem evalAt_compose_sound {outerPieces innerPieces : List Piece}
    (ho : ValidList outerPieces) (hi : ValidList innerPieces) {x z : Coord}
    (h : evalAt (compose (.pieces outerPieces) (.pieces innerPieces)) x = some z) :
    ∃ p ∈ innerPieces, ∃ q ∈ outerPieces,
      p.oldStart ≤ x ∧ x ≤ p.oldStop ∧
      q.oldStart ≤ p.eval x ∧ p.eval x ≤ q.oldStop ∧
      z = q.eval (p.eval x) := by
  have hComp : ValidList (innerPieces.flatMap fun p => outerPieces.filterMap (composePair p)) :=
    composeList_validList ho hi
  rw [compose_pieces_eq, validList_sortPieces hComp] at h
  rcases evalPieces_some_mem h with ⟨r, hr, hrx1, hrx2, hrz⟩
  rw [List.mem_flatMap] at hr
  rcases hr with ⟨p, hp, hrq⟩
  rw [List.mem_filterMap] at hrq
  rcases hrq with ⟨q, hq, hcp⟩
  simp only [composePair] at hcp
  split at hcp
  · next hlh =>
      cases hcp
      have hpV : p.Valid := hi.1 p hp
      have hqV : q.Valid := ho.1 q hq
      have hxLo : max p.newStart q.oldStart ≤ p.eval x := by
        have := Piece.eval_mono hpV hrx1
        simpa [Piece.subPiece, Piece.eval_evalInverse hpV] using this
      have hxHi : p.eval x ≤ min p.newStop q.oldStop := by
        have := Piece.eval_mono hpV hrx2
        simpa [Piece.subPiece, Piece.eval_evalInverse hpV] using this
      have hpx1 : p.oldStart ≤ x := by
        have : p.oldStart ≤ p.evalInverse (max p.newStart q.oldStart) := by
          rw [← Piece.evalInverse_newStart p]
          exact Piece.evalInverse_mono hpV (by grind)
        exact Rat.le_trans this hrx1
      have hpx2 : x ≤ p.oldStop := by
        have : p.evalInverse (min p.newStop q.oldStop) ≤ p.oldStop := by
          rw [← Piece.evalInverse_newStop hpV]
          exact Piece.evalInverse_mono hpV (by grind)
        exact Rat.le_trans hrx2 this
      have hzEq : z = q.eval (p.eval x) := by
        rw [hrz]
        exact Piece.subPiece_eval hpV hqV hlh x
      exact ⟨p, hp, q, hq, hpx1, hpx2, by grind, by grind, hzEq⟩
  · cases hcp

/--
内点上的点式复合律：当 `x` 严格落在 `inner` 某段内部，且其像 `inner(x)` 严格落在 `outer` 某段内部时，
`evalAt (compose outer inner) x = (evalAt inner x).bind (evalAt outer)` 精确成立。
-/
theorem evalAt_compose_interior {outerPieces innerPieces : List Piece}
    (ho : ValidList outerPieces) (hi : ValidList innerPieces)
    {p : Piece} (hp : p ∈ innerPieces) {q : Piece} (hq : q ∈ outerPieces)
    {x : Coord} (hx1 : p.oldStart < x) (hx2 : x < p.oldStop)
    (hy1 : q.oldStart < p.eval x) (hy2 : p.eval x < q.oldStop) :
    evalAt (compose (.pieces outerPieces) (.pieces innerPieces)) x =
        some (q.eval (p.eval x)) ∧
      (evalAt (.pieces innerPieces) x).bind (evalAt (.pieces outerPieces)) =
        some (q.eval (p.eval x)) := by
  have hpV : p.Valid := hi.1 p hp
  have hqV : q.Valid := ho.1 q hq
  have hComp : ValidList (innerPieces.flatMap fun p => outerPieces.filterMap (composePair p)) :=
    composeList_validList ho hi
  have hlo : max p.newStart q.oldStart < p.eval x := by
    have : p.newStart < p.eval x := by
      rw [← Piece.eval_oldStart p]
      exact Piece.eval_strictMono hpV hx1
    grind
  have hhi : p.eval x < min p.newStop q.oldStop := by
    have : p.eval x < p.newStop := by
      rw [← Piece.eval_oldStop hpV]
      exact Piece.eval_strictMono hpV hx2
    grind
  have hlh : max p.newStart q.oldStart < min p.newStop q.oldStop := by grind
  let r := Piece.subPiece p q (max p.newStart q.oldStart) (min p.newStop q.oldStop)
  have hrMem : r ∈ innerPieces.flatMap fun p' => outerPieces.filterMap (composePair p') := by
    rw [List.mem_flatMap]
    refine ⟨p, hp, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨q, hq, ?_⟩
    simp [composePair, hlh, r]
  have hrx1 : r.oldStart < x := by
    have : p.evalInverse (max p.newStart q.oldStart) < p.evalInverse (p.eval x) :=
      Piece.evalInverse_strictMono hpV hlo
    simpa [r, Piece.subPiece, Piece.evalInverse_eval hpV] using this
  have hrx2 : x < r.oldStop := by
    have : p.evalInverse (p.eval x) < p.evalInverse (min p.newStop q.oldStop) :=
      Piece.evalInverse_strictMono hpV hhi
    simpa [r, Piece.subPiece, Piece.evalInverse_eval hpV] using this
  have hLHS : evalAt (compose (.pieces outerPieces) (.pieces innerPieces)) x = some (r.eval x) := by
    rw [compose_pieces_eq, validList_sortPieces hComp]
    exact evalAt_interior hComp hrMem hrx1 hrx2
  rw [Piece.subPiece_eval hpV hqV hlh] at hLHS
  have hRHS1 : evalAt (.pieces innerPieces) x = some (p.eval x) :=
    evalAt_interior hi hp hx1 hx2
  have hRHS2 : evalAt (.pieces outerPieces) (p.eval x) = some (q.eval (p.eval x)) :=
    evalAt_interior ho hq hy1 hy2
  exact ⟨hLHS, by simp [hRHS1, hRHS2]⟩

/-! ## A2：`mapInterval` 覆盖片段与缺口划分律 -/

private theorem fragments_invariants_aux {start stop : Coord} (hss : start ≤ stop) :
    ∀ {ps : List Piece},
    ValidList ps →
    (∀ f ∈ fragments ps start stop,
      f.piece ∈ ps ∧ start ≤ f.lo ∧ f.lo ≤ f.hi ∧ f.hi ≤ stop ∧
        f.piece.oldStart ≤ f.lo ∧ f.hi ≤ f.piece.oldStop ∧ (start < stop → f.lo < f.hi)) ∧
      (fragments ps start stop).Pairwise (fun f₁ f₂ => f₁.hi ≤ f₂.lo)
  | [], _ => by simp [fragments]
  | p :: ps, hV => by
      have hpV : p.Valid := hV.1 p (by simp)
      have hTailV : ValidList ps := by
        rcases hV with ⟨hAll, hPair⟩
        rw [List.pairwise_cons] at hPair
        exact ⟨fun q hq => hAll q (by simp [hq]), hPair.2⟩
      have ih := fragments_invariants_aux hss hTailV
      simp only [fragments, List.filterMap_cons]
      by_cases hcond : max p.oldStart start ≤ min p.oldStop stop ∧
          (start = stop ∨ max p.oldStart start < min p.oldStop stop)
      · rw [ite_eq_left hcond]
        have hF : ({ lo := max p.oldStart start, hi := min p.oldStop stop, piece := p } : Fragment).piece ∈ p :: ps ∧
            start ≤ max p.oldStart start ∧ max p.oldStart start ≤ min p.oldStop stop ∧
            min p.oldStop stop ≤ stop ∧ p.oldStart ≤ max p.oldStart start ∧
            min p.oldStop stop ≤ p.oldStop ∧
            (start < stop → max p.oldStart start < min p.oldStop stop) := by
          refine ⟨by simp, by grind, hcond.1, by grind, by grind, by grind, ?_⟩
          intro hlt
          cases hcond.2 with
          | inl heq => exfalso; grind
          | inr hstrict => exact hstrict
        refine ⟨?_, ?_⟩
        · intro f hf
          simp only [List.mem_cons] at hf
          cases hf with
          | inl hfeq => subst f; exact hF
          | inr hfs =>
              have hsub := ih.1 f hfs
              exact ⟨by simp [hsub.1], hsub.2⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, ih.2⟩
          intro f hf
          have hsub := ih.1 f hf
          have hqMem : f.piece ∈ ps := hsub.1
          have hpq : p.oldStop ≤ f.piece.oldStart := by
            rcases hV with ⟨_, hPair⟩
            rw [List.pairwise_cons] at hPair
            exact (hPair.1 f.piece hqMem).1
          have h1 : min p.oldStop stop ≤ p.oldStop := by grind
          have h2 : f.piece.oldStart ≤ f.lo := hsub.2.2.2.2.1
          exact Rat.le_trans h1 (Rat.le_trans hpq h2)
      · rw [ite_eq_right hcond]
        refine ⟨?_, ih.2⟩
        intro f hf
        have hsub := ih.1 f hf
        exact ⟨by simp [hsub.1], hsub.2⟩

theorem fragments_invariants {ps : List Piece} (hV : ValidList ps) {start stop : Coord}
    (hss : start ≤ stop) :
    (∀ f ∈ fragments ps start stop,
      f.piece ∈ ps ∧ start ≤ f.lo ∧ f.lo ≤ f.hi ∧ f.hi ≤ stop ∧
        f.piece.oldStart ≤ f.lo ∧ f.hi ≤ f.piece.oldStop ∧ (start < stop → f.lo < f.hi)) ∧
      (fragments ps start stop).Pairwise (fun f₁ f₂ => f₁.hi ≤ f₂.lo) :=
  fragments_invariants_aux hss hV

private def gapStep (state : List Interval × Coord) (fragment : Fragment) :
    List Interval × Coord :=
  let (acc, cursor) := state
  let acc := if cursor < fragment.lo then acc ++ [(cursor, fragment.lo)] else acc
  (acc, max cursor fragment.hi)

private theorem gaps_eq_foldl (fs : List Fragment) (start stop : Coord) :
    gaps fs start stop =
      let (acc, cursor) := fs.foldl gapStep ([], start)
      if cursor < stop then acc ++ [(cursor, stop)] else acc := rfl

/-- 对任意片段前缀与游标展开 `gaps` 保持的完整不变量：缺口严格非空、有序、与片段互不相交且联合覆盖全区间。 -/
private theorem gaps_loop_invariants : ∀ (fs : List Fragment) (seenFs : List Fragment)
    (acc : List Interval) (start cursor stop : Coord),
    start ≤ cursor →
    cursor ≤ stop →
    (∀ g ∈ acc, start ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ cursor) →
    acc.Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) →
    (∀ f ∈ seenFs, start ≤ f.lo ∧ f.lo ≤ f.hi ∧ f.hi ≤ cursor) →
    (∀ f ∈ seenFs, ∀ g ∈ acc, f.hi ≤ g.1 ∨ g.2 ≤ f.lo) →
    (∀ f ∈ fs, cursor ≤ f.lo ∧ f.lo ≤ f.hi ∧ f.hi ≤ stop) →
    fs.Pairwise (fun f₁ f₂ => f₁.hi ≤ f₂.lo) →
    (∀ x : Coord, start ≤ x ∧ x ≤ cursor →
      (seenFs ≠ [] ∨ start < cursor) →
      (∃ f ∈ seenFs, f.lo ≤ x ∧ x ≤ f.hi) ∨ (∃ g ∈ acc, g.1 ≤ x ∧ x ≤ g.2)) →
    let res := fs.foldl gapStep (acc, cursor)
    let lost := if res.2 < stop then res.1 ++ [(res.2, stop)] else res.1
    (∀ g ∈ lost, start ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ stop) ∧
      lost.Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) ∧
      (∀ f ∈ seenFs ++ fs, ∀ g ∈ lost, f.hi ≤ g.1 ∨ g.2 ≤ f.lo) ∧
      (∀ x : Coord, start ≤ x ∧ x ≤ stop →
        ((seenFs ++ fs) ≠ [] ∨ start < stop) →
        (∃ f ∈ seenFs ++ fs, f.lo ≤ x ∧ x ≤ f.hi) ∨ (∃ g ∈ lost, g.1 ≤ x ∧ x ≤ g.2))
  | [], seenFs, acc, start, cursor, stop, hsc, hcs, hAccB, hAccP, hSeenB, hDisj, _, _, hCov => by
      simp only [List.foldl_nil, List.append_nil]
      by_cases hlt : cursor < stop
      · simp only [hlt, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro g hg
          simp only [List.mem_append, List.mem_singleton] at hg
          cases hg with
          | inl hga =>
              have h := hAccB g hga
              exact ⟨h.1, h.2.1, Rat.le_trans h.2.2 hcs⟩
          | inr hge => subst g; exact ⟨hsc, hlt, Rat.le_refl⟩
        · refine List.pairwise_append.mpr ⟨hAccP, List.pairwise_singleton _ _, ?_⟩
          intro g₁ hg₁ g₂ hg₂
          simp only [List.mem_singleton] at hg₂
          subst g₂
          exact (hAccB g₁ hg₁).2.2
        · intro f hf g hg
          simp only [List.mem_append, List.mem_singleton] at hg
          cases hg with
          | inl hga => exact hDisj f hf g hga
          | inr hge => subst g; exact Or.inl (hSeenB f hf).2.2
        · intro x ⟨hx1, hx2⟩ _
          by_cases hxc : x ≤ cursor
          · by_cases hpre : seenFs ≠ [] ∨ start < cursor
            · rcases hCov x ⟨hx1, hxc⟩ hpre with ⟨f, hf, hf1, hf2⟩ | ⟨g, hg, hg1, hg2⟩
              · exact Or.inl ⟨f, hf, hf1, hf2⟩
              · exact Or.inr ⟨g, by simp [hg], hg1, hg2⟩
            · have hsc_eq : start = cursor :=
                Rat.le_antisymm hsc (Rat.not_lt.mp (fun h => hpre (Or.inr h)))
              have hx_eq : x = cursor := Rat.le_antisymm hxc (hsc_eq ▸ hx1)
              subst x
              exact Or.inr ⟨(cursor, stop), by simp, Rat.le_refl, Rat.le_of_lt hlt⟩
          · have hcx : cursor ≤ x := Rat.le_of_lt (Rat.not_le.mp hxc)
            exact Or.inr ⟨(cursor, stop), by simp, hcx, hx2⟩
      · have heq : cursor = stop := Rat.le_antisymm hcs (Rat.not_lt.mp hlt)
        subst stop
        simp only [hlt, ↓reduceIte]
        refine ⟨hAccB, hAccP, hDisj, ?_⟩
        intro x hx hne
        exact hCov x hx hne
  | f :: fs, seenFs, acc, start, cursor, stop, hsc, hcs, hAccB, hAccP, hSeenB, hDisj, hFsB, hFsP, hCov => by
      rw [List.pairwise_cons] at hFsP
      have hfB := hFsB f (by simp)
      have hRestB : ∀ q ∈ fs, f.hi ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ stop := by
        intro q hq
        exact ⟨hFsP.1 q hq, (hFsB q (by simp [hq])).2⟩
      have hcfhi : cursor ≤ f.hi := Rat.le_trans hfB.1 hfB.2.1
      have hmax : max cursor f.hi = f.hi := by
        rw [Rat.max_def]
        simp [hcfhi]
      have hfhi_stop : f.hi ≤ stop := hfB.2.2
      have hstart_fhi : start ≤ f.hi := Rat.le_trans hsc hcfhi
      have hSeen'B : ∀ q ∈ seenFs ++ [f], start ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ f.hi := by
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        cases hq with
        | inl hqs =>
            have h := hSeenB q hqs
            exact ⟨h.1, h.2.1, Rat.le_trans h.2.2 hcfhi⟩
        | inr hqf => subst q; exact ⟨Rat.le_trans hsc hfB.1, hfB.2.1, Rat.le_refl⟩
      have hAppendAssoc : seenFs ++ (f :: fs) = (seenFs ++ [f]) ++ fs := by simp [List.append_assoc]
      rw [hAppendAssoc]
      simp only [List.foldl_cons, gapStep, hmax]
      by_cases hgap : cursor < f.lo
      · simp only [hgap, ↓reduceIte]
        have hAcc'B : ∀ g ∈ acc ++ [(cursor, f.lo)], start ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ f.hi := by
          intro g hg
          simp only [List.mem_append, List.mem_singleton] at hg
          cases hg with
          | inl hga =>
              have h := hAccB g hga
              exact ⟨h.1, h.2.1, Rat.le_trans h.2.2 hcfhi⟩
          | inr hge => subst g; exact ⟨hsc, hgap, hfB.2.1⟩
        have hAcc'P : (acc ++ [(cursor, f.lo)]).Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) := by
          refine List.pairwise_append.mpr ⟨hAccP, List.pairwise_singleton _ _, ?_⟩
          intro g₁ hg₁ g₂ hg₂
          simp only [List.mem_singleton] at hg₂
          subst g₂
          exact (hAccB g₁ hg₁).2.2
        have hDisj' : ∀ q ∈ seenFs ++ [f], ∀ g ∈ acc ++ [(cursor, f.lo)], q.hi ≤ g.1 ∨ g.2 ≤ q.lo := by
          intro q hq g hg
          simp only [List.mem_append, List.mem_singleton] at hq hg
          cases hq with
          | inl hqs =>
              cases hg with
              | inl hga => exact hDisj q hqs g hga
              | inr hge => subst g; exact Or.inl (hSeenB q hqs).2.2
          | inr hqf =>
              subst q
              cases hg with
              | inl hga =>
                  have h := hAccB g hga
                  exact Or.inr (Rat.le_trans h.2.2 hfB.1)
              | inr hge => subst g; exact Or.inr Rat.le_refl
        have hCov' : ∀ x : Coord, start ≤ x ∧ x ≤ f.hi →
            ((seenFs ++ [f]) ≠ [] ∨ start < f.hi) →
            (∃ q ∈ seenFs ++ [f], q.lo ≤ x ∧ x ≤ q.hi) ∨
              (∃ g ∈ acc ++ [(cursor, f.lo)], g.1 ≤ x ∧ x ≤ g.2) := by
          intro x ⟨hx1, hx2⟩ _
          by_cases hxc : x ≤ cursor
          · by_cases hpre : seenFs ≠ [] ∨ start < cursor
            · rcases hCov x ⟨hx1, hxc⟩ hpre with ⟨q, hq, hq1, hq2⟩ | ⟨g, hg, hg1, hg2⟩
              · exact Or.inl ⟨q, List.mem_append.mpr (Or.inl hq), hq1, hq2⟩
              · exact Or.inr ⟨g, List.mem_append.mpr (Or.inl hg), hg1, hg2⟩
            · have hsc_eq : start = cursor :=
                Rat.le_antisymm hsc (Rat.not_lt.mp (fun hlt => hpre (Or.inr hlt)))
              have hx_eq : x = cursor := Rat.le_antisymm hxc (hsc_eq ▸ hx1)
              subst x
              exact Or.inr ⟨(cursor, f.lo), by simp, Rat.le_refl, Rat.le_of_lt hgap⟩
          · have hcx : cursor ≤ x := Rat.le_of_lt (Rat.not_le.mp hxc)
            by_cases hxf : x ≤ f.lo
            · exact Or.inr ⟨(cursor, f.lo), by simp, hcx, hxf⟩
            · exact Or.inl ⟨f, List.mem_append.mpr (Or.inr (by simp)), Rat.le_of_lt (Rat.not_le.mp hxf), hx2⟩
        exact gaps_loop_invariants fs (seenFs ++ [f]) (acc ++ [(cursor, f.lo)])
          start f.hi stop hstart_fhi hfhi_stop hAcc'B hAcc'P hSeen'B hDisj' hRestB hFsP.2 hCov'
      · simp only [hgap, ↓reduceIte]
        have hclo : f.lo ≤ cursor := Rat.not_lt.mp hgap
        have hce : cursor = f.lo := Rat.le_antisymm hfB.1 hclo
        have hAcc'B : ∀ g ∈ acc, start ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ f.hi := by
          intro g hg
          have h := hAccB g hg
          exact ⟨h.1, h.2.1, Rat.le_trans h.2.2 (Rat.le_trans hfB.1 hfB.2.1)⟩
        have hDisj' : ∀ q ∈ seenFs ++ [f], ∀ g ∈ acc, q.hi ≤ g.1 ∨ g.2 ≤ q.lo := by
          intro q hq g hg
          simp only [List.mem_append, List.mem_singleton] at hq
          cases hq with
          | inl hqs => exact hDisj q hqs g hg
          | inr hqf =>
              subst q
              exact Or.inr (Rat.le_trans (hAccB g hg).2.2 hfB.1)
        have hCov' : ∀ x : Coord, start ≤ x ∧ x ≤ f.hi →
            ((seenFs ++ [f]) ≠ [] ∨ start < f.hi) →
            (∃ q ∈ seenFs ++ [f], q.lo ≤ x ∧ x ≤ q.hi) ∨
              (∃ g ∈ acc, g.1 ≤ x ∧ x ≤ g.2) := by
          intro x ⟨hx1, hx2⟩ _
          by_cases hxc : x ≤ cursor
          · cases seenFs with
            | nil =>
                by_cases hsc_lt : start < cursor
                · rcases hCov x ⟨hx1, hxc⟩ (Or.inr hsc_lt) with ⟨q, hq, _⟩ | ⟨g, hg, hg1, hg2⟩
                  · simp at hq
                  · exact Or.inr ⟨g, hg, hg1, hg2⟩
                · have hsc_eq : start = cursor := Rat.le_antisymm hsc (Rat.not_lt.mp hsc_lt)
                  have hxeq : x = f.lo :=
                    Rat.le_antisymm (hce ▸ hxc) (hce ▸ hsc_eq ▸ hx1)
                  subst x
                  exact Or.inl ⟨f, by simp, Rat.le_refl, hfB.2.1⟩
            | cons s ss =>
                rcases hCov x ⟨hx1, hxc⟩ (Or.inl (by simp)) with ⟨q, hq, hq1, hq2⟩ | ⟨g, hg, hg1, hg2⟩
                · exact Or.inl ⟨q, List.mem_append.mpr (Or.inl hq), hq1, hq2⟩
                · exact Or.inr ⟨g, hg, hg1, hg2⟩
          · have hcx : cursor ≤ x := Rat.le_of_lt (Rat.not_le.mp hxc)
            exact Or.inl ⟨f, List.mem_append.mpr (Or.inr (by simp)), Rat.le_trans hclo hcx, hx2⟩
        exact gaps_loop_invariants fs (seenFs ++ [f]) acc
          start f.hi stop hstart_fhi hfhi_stop hAcc'B hAccP hSeen'B hDisj' hRestB hFsP.2 hCov'

/-- `gaps` 的完整划分定理：缺口与覆盖片段互不相交、各自严格有序，且联合覆盖 `[start, stop]`。 -/
theorem gaps_partition {ps : List Piece} (hV : ValidList ps) {start stop : Coord}
    (hss : start ≤ stop) :
    let fs := fragments ps start stop
    let lost := gaps fs start stop
    (∀ g ∈ lost, start ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ stop) ∧
      lost.Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) ∧
      (∀ f ∈ fs, ∀ g ∈ lost, f.hi ≤ g.1 ∨ g.2 ≤ f.lo) ∧
      (∀ x : Coord, start ≤ x ∧ x ≤ stop →
        (fs ≠ [] ∨ start < stop) →
        (∃ f ∈ fs, f.lo ≤ x ∧ x ≤ f.hi) ∨ (∃ g ∈ lost, g.1 ≤ x ∧ x ≤ g.2)) := by
  have hF := fragments_invariants hV hss
  have hLoop := gaps_loop_invariants (fragments ps start stop) [] [] start start stop
    Rat.le_refl hss
    (fun _ h => by simp at h) .nil
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun f hf => ⟨(hF.1 f hf).2.1, (hF.1 f hf).2.2.1, (hF.1 f hf).2.2.2.1⟩)
    hF.2
    (fun _ _ hne => by simp [Rat.lt_irrefl] at hne)
  simpa [gaps_eq_foldl] using hLoop

theorem lastFragment_mem (fallback : Fragment) : ∀ (fs : List Fragment),
    lastFragment fallback fs ∈ fallback :: fs
  | [] => by simp [lastFragment]
  | f :: fs => by
      have h := lastFragment_mem f fs
      simp only [lastFragment]
      simp only [List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inr (Or.inl heq)
      | inr hfs => exact Or.inr (Or.inr hfs)

/-- 当 `mapInterval` 返回完整覆盖 `.ok img` 时，`[start, stop]` 上每一点都落在覆盖段内并有定义，且像区间有序。 -/
theorem mapInterval_ok_covers_all {ps : List Piece} (hV : ValidList ps)
    {start stop : Coord} (hss : start ≤ stop) {img : Interval}
    (hm : mapInterval (.pieces ps) start stop = .ok (.ok img)) :
    img.1 ≤ img.2 ∧ ∀ x : Coord, start ≤ x ∧ x ≤ stop → evalAt (.pieces ps) x ≠ none := by
  have hnot : ¬ stop < start := Rat.not_lt.mpr hss
  simp only [mapInterval, hnot, ↓reduceIte] at hm
  cases hfs : fragments ps start stop with
  | nil => simp [hfs] at hm
  | cons first rest =>
      simp only [hfs] at hm
      by_cases hEmpty : (gaps (first :: rest) start stop).isEmpty
      · simp only [hEmpty, ↓reduceIte, Except.ok.injEq, Coverage.ok.injEq] at hm
        have hGapsNil : gaps (first :: rest) start stop = [] := by
          cases hg : gaps (first :: rest) start stop
          · rfl
          · simp [hg] at hEmpty
        have hF := fragments_invariants hV hss
        have hPart := gaps_partition hV hss
        dsimp only at hPart
        rw [hfs, hGapsNil] at hPart
        have hFirstMem : first ∈ fragments ps start stop := by simp [hfs]
        have hFirstPieceMem : first.piece ∈ ps := (hF.1 first hFirstMem).1
        have hFirstV : first.piece.Valid := hV.1 first.piece hFirstPieceMem
        have hLastMem : lastFragment first rest ∈ fragments ps start stop := by
          rw [hfs]
          exact lastFragment_mem first rest
        have hLastPieceMem : (lastFragment first rest).piece ∈ ps := (hF.1 _ hLastMem).1
        have hLastV : (lastFragment first rest).piece.Valid := hV.1 _ hLastPieceMem
        have hImgLe : img.1 ≤ img.2 := by
          rw [← hm]
          by_cases hpt : start = stop
          · subst stop
            simp
          · simp only [hpt, ↓reduceIte]
            have hFirstToLast : first = lastFragment first rest ∨
                first.hi ≤ (lastFragment first rest).lo := by
              have hP := hF.2
              rw [hfs, List.pairwise_cons] at hP
              have hmem : lastFragment first rest ∈ first :: rest := lastFragment_mem first rest
              simp only [List.mem_cons] at hmem
              cases hmem with
              | inl heq => exact Or.inl heq.symm
              | inr hrest => exact Or.inr (hP.1 _ hrest)
            have hStartPiece : first.piece.eval start ≤ first.piece.newStop := by
              rw [← Piece.eval_oldStop hFirstV]
              exact Piece.eval_mono hFirstV (Rat.le_trans (hF.1 first hFirstMem).2.1
                (Rat.le_trans (hF.1 first hFirstMem).2.2.1 (hF.1 first hFirstMem).2.2.2.2.2.1))
            have hLastPiece : (lastFragment first rest).piece.newStart ≤
                (lastFragment first rest).piece.eval stop := by
              rw [← Piece.eval_oldStart (lastFragment first rest).piece]
              exact Piece.eval_mono hLastV (Rat.le_trans (hF.1 _ hLastMem).2.2.2.2.1
                (Rat.le_trans (hF.1 _ hLastMem).2.2.1 (by grind)))
            rcases hFirstToLast with heq | hle
            · rw [← heq]
              exact Piece.eval_mono hFirstV hss
            · rcases validList_trichotomy hV hFirstPieceMem hLastPieceMem with heqP | h12 | h21
              · rw [heqP]
                exact Piece.eval_mono hLastV hss
              · exact Rat.le_trans hStartPiece (Rat.le_trans h12.2 hLastPiece)
              · exfalso
                have ha := (hF.1 first hFirstMem).2.2.2.2.2.1
                have hb := (hF.1 _ hLastMem).2.2.2.2.1
                have hc := (hF.1 first hFirstMem).2.2.1
                have hd := (hF.1 _ hLastMem).2.2.1
                have hfl : first.lo < first.hi := (hF.1 first hFirstMem).2.2.2.2.2.2 (by grind)
                have hll : (lastFragment first rest).lo < (lastFragment first rest).hi :=
                  (hF.1 _ hLastMem).2.2.2.2.2.2 (by grind)
                grind
        refine ⟨hImgLe, ?_⟩
        intro x hx
        have hCov := hPart.2.2.2 x hx (Or.inl (by simp))
        rcases hCov with ⟨f, hf, hfx1, hfx2⟩ | ⟨g, hg, _⟩
        · have hf' : f ∈ fragments ps start stop := by rw [hfs]; exact hf
          have hsub := hF.1 f hf'
          have hmem : f.piece ∈ ps := hsub.1
          have hxOld1 : f.piece.oldStart ≤ x := Rat.le_trans hsub.2.2.2.2.1 hfx1
          have hxOld2 : x ≤ f.piece.oldStop := Rat.le_trans hfx2 hsub.2.2.2.2.2.1
          intro hnone
          have hNotNone : ∀ {qs : List Piece},
              (∃ q ∈ qs, q.oldStart ≤ x ∧ x ≤ q.oldStop) → evalPieces qs x ≠ none := by
            intro qs hq
            induction qs with
            | nil =>
                rcases hq with ⟨q, hqm, _⟩
                simp at hqm
            | cons r rs ih =>
                simp only [evalPieces]
                by_cases hr : r.oldStart ≤ x ∧ x ≤ r.oldStop
                · simp [hr]
                · simp only [hr, ↓reduceIte]
                  rcases hq with ⟨q, hqm, hq1, hq2⟩
                  simp only [List.mem_cons] at hqm
                  cases hqm with
                  | inl hqr => subst q; exact False.elim (hr ⟨hq1, hq2⟩)
                  | inr hqrs => exact ih ⟨q, hqrs, hq1, hq2⟩
          exact hNotNone ⟨f.piece, hmem, hxOld1, hxOld2⟩ hnone
        · simp at hg
      · rw [ite_eq_right hEmpty] at hm
        cases hm

/-- 当 `mapInterval` 返回部分覆盖 `.clip covered lost` 时，至少有一个严格正长度缺口，且缺口互不重叠并与覆盖片段分割 `[start, stop]`。 -/
theorem mapInterval_clip_partition {ps : List Piece} (hV : ValidList ps)
    {start stop : Coord} (hss : start ≤ stop) {covered lost : List Interval}
    (hm : mapInterval (.pieces ps) start stop = .ok (.clip covered lost)) :
    lost ≠ [] ∧ covered ≠ [] ∧
      (∀ g ∈ lost, start ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ stop) ∧
      lost.Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) ∧
      (∀ c ∈ covered, c.1 < c.2) ∧
      (∀ x : Coord, start ≤ x ∧ x ≤ stop →
        (∃ f ∈ fragments ps start stop, f.lo ≤ x ∧ x ≤ f.hi) ∨
          (∃ g ∈ lost, g.1 ≤ x ∧ x ≤ g.2)) := by
  have hnot : ¬ stop < start := Rat.not_lt.mpr hss
  simp only [mapInterval, hnot, ↓reduceIte] at hm
  cases hfs : fragments ps start stop with
  | nil => simp [hfs] at hm
  | cons first rest =>
      simp only [hfs] at hm
      by_cases hEmpty : (gaps (first :: rest) start stop).isEmpty
      · simp [hEmpty] at hm
      · rw [ite_eq_right hEmpty] at hm
        simp only [Except.ok.injEq, Coverage.clip.injEq] at hm
        rcases hm with ⟨hCovEq, hLostEq⟩
        have hF := fragments_invariants hV hss
        have hPart := gaps_partition hV hss
        dsimp only at hPart
        have hLostNe : lost ≠ [] := by
          intro hnil
          rw [hLostEq, hnil] at hEmpty
          simp at hEmpty
        have hCovNe : covered ≠ [] := by
          rw [← hCovEq]
          simp
        have hLostG : lost = gaps (fragments ps start stop) start stop := by
          rw [← hLostEq, hfs]
        have hStartLtStop : start < stop := by
          obtain ⟨g, hg⟩ : ∃ g, g ∈ lost := by
            cases hlos : lost with
            | nil => exact False.elim (hLostNe hlos)
            | cons g _ => exact ⟨g, by simp⟩
          rw [hLostG] at hg
          have hgB := hPart.1 g hg
          grind
        refine ⟨hLostNe, hCovNe, ?_, ?_, ?_, ?_⟩
        · rw [hLostG]; exact hPart.1
        · rw [hLostG]; exact hPart.2.1
        · intro c hc
          rw [← hCovEq, List.mem_map] at hc
          rcases hc with ⟨f, hf, hceq⟩
          have hf' : f ∈ fragments ps start stop := by rw [hfs]; exact hf
          have hsub := hF.1 f hf'
          have hfl : f.lo < f.hi := hsub.2.2.2.2.2.2 hStartLtStop
          have hpV : f.piece.Valid := hV.1 f.piece hsub.1
          rw [← hceq]
          exact Piece.eval_strictMono hpV hfl
        · intro x hx
          rw [hLostG, ← hfs]
          exact hPart.2.2.2 x hx (Or.inr hStartLtStop)

/-- 非点区间返回 `.undefined` 当且仅当没有任何分段与 `(start, stop)` 有正长度交集。 -/
theorem mapInterval_undefined_iff {ps : List Piece} (hV : ValidList ps)
    {start stop : Coord} (hlt : start < stop) :
    mapInterval (.pieces ps) start stop = .ok .undefined ↔
      ∀ p ∈ ps, p.oldStop ≤ start ∨ stop ≤ p.oldStart := by
  have hnot : ¬ stop < start := Rat.not_lt.mpr (Rat.le_of_lt hlt)
  have hne : start ≠ stop := by grind
  simp only [mapInterval, hnot, ↓reduceIte]
  constructor
  · intro hm p hp
    cases hfs : fragments ps start stop with
    | nil =>
        by_cases hcon : p.oldStop ≤ start ∨ stop ≤ p.oldStart
        · exact hcon
        · exfalso
          have h1 : start < p.oldStop := by grind
          have h2 : p.oldStart < stop := by grind
          have hpV : p.Valid := hV.1 p hp
          have hlo_hi : max p.oldStart start < min p.oldStop stop := by
            have : p.oldStart < p.oldStop := hpV.1
            grind
          have hMem : { lo := max p.oldStart start, hi := min p.oldStop stop, piece := p } ∈
              fragments ps start stop := by
            rw [fragments, List.mem_filterMap]
            refine ⟨p, hp, ?_⟩
            have hle : max p.oldStart start ≤ min p.oldStop stop := Rat.le_of_lt hlo_hi
            simp [hle, hlo_hi]
          rw [hfs] at hMem
          simp at hMem
    | cons first rest =>
        simp only [hfs] at hm
        split at hm <;> simp at hm
  · intro hdisj
    have hfs : fragments ps start stop = [] := by
      rw [fragments]
      induction ps with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.filterMap_cons]
          have hp := hdisj p (by simp)
          have hcond : ¬ (max p.oldStart start ≤ min p.oldStop stop ∧
              (start = stop ∨ max p.oldStart start < min p.oldStop stop)) := by
            intro ⟨hle, hdis⟩
            cases hp with
            | inl h1 =>
                cases hdis with
                | inl heq => exact hne heq
                | inr hlt2 => grind
            | inr h2 =>
                cases hdis with
                | inl heq => exact hne heq
                | inr hlt2 => grind
          simp only [hcond, ↓reduceIte]
          exact ih (by
            rcases hV with ⟨hAll, hPair⟩
            cases hPair with
            | cons _ htail => exact ⟨fun q hq => hAll q (by simp [hq]), htail⟩)
            (fun q hq => hdisj q (by simp [hq]))
    simp [hfs]

end Warp
end NeumeCore
