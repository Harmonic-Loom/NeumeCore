import NeumeCore.Temporal.Warp

namespace NeumeCore

/-! ## 基础恒等律与特定端点性质 -/

/-- 恒等 Warp 对任意有理坐标都是全定义映射。 -/
theorem Warp.evalAt_identity (x : Coord) : Warp.evalAt .identity x = some x := rfl

/-- 左恒等复合律不需要 Warp 合法性假设。 -/
theorem Warp.compose_identity_left (warp : Warp) : Warp.compose .identity warp = warp := by
  cases warp <;> rfl

/-- 右恒等复合律不需要 Warp 合法性假设。 -/
theorem Warp.compose_identity_right (warp : Warp) : Warp.compose warp .identity = warp := by
  cases warp <;> rfl

theorem Warp.invert_identity : Warp.invert .identity = .identity := rfl

/-- 恒等 Warp 的区间传输就是原区间。 -/
theorem Warp.mapInterval_identity (start stop : Coord) (h : start ≤ stop) :
    Warp.mapInterval .identity start stop = .ok (.ok (start, stop)) := by
  have notReversed : ¬ stop < start := Rat.not_lt.mpr h
  simp [Warp.mapInterval, notReversed]

/-- 一段映射在旧起点处必取新起点；合法 Warp 仍需另行满足 `Piece.Valid`。 -/
theorem Piece.eval_oldStart (p : Piece) : p.eval p.oldStart = p.newStart := by
  simp [Piece.eval, Rat.sub_self, Rat.div_def, Rat.zero_mul, Rat.add_zero]

/-- 反解在新起点处必取旧起点。 -/
theorem Piece.evalInverse_newStart (p : Piece) : p.evalInverse p.newStart = p.oldStart := by
  simp [Piece.evalInverse, Rat.sub_self, Rat.div_def, Rat.zero_mul, Rat.add_zero]

private def tangentInner : Warp := .pieces [{
  oldStart := 0, oldStop := 1, newStart := 0, newStop := 1
}]

private def tangentOuter : Warp := .pieces [{
  oldStart := 1, oldStop := 2, newStart := 10, newStop := 20
}]

/--
Tamale 复合不是普通点式函数复合：定义域交集只有点 `1` 时，整个复合结果为空。
这条具体定理钉死 `lo < hi`，防止未来重构误改成 `lo ≤ hi`。
-/
theorem compose_drops_zero_length_tangent :
    Warp.compose tangentOuter tangentInner = .pieces [] := by native_decide

/-- 因而普通点式复合本可定义的相切点，在 Tamale 语义下仍未定义。 -/
theorem tangent_point_is_undefined :
    Warp.evalAt (Warp.compose tangentOuter tangentInner) 1 = none := by native_decide

/-! ## `Piece` 仿射双射与单调性引理 -/

namespace Piece

/-- 交换单段的旧/新区间，用于把 `eval` 与 `evalInverse` 的证明统一起来。 -/
@[reducible]
def swap (p : Piece) : Piece :=
  { oldStart := p.newStart
    oldStop := p.newStop
    newStart := p.oldStart
    newStop := p.oldStop }

theorem swap_swap (p : Piece) : p.swap.swap = p := by
  cases p
  rfl

theorem swap_valid_iff {p : Piece} : p.swap.Valid ↔ p.Valid := by
  simp [Piece.Valid, and_comm]

theorem swap_eval (p : Piece) (y : Coord) : p.swap.eval y = p.evalInverse y := rfl

theorem swap_evalInverse (p : Piece) (x : Coord) : p.swap.evalInverse x = p.eval x := rfl

private theorem sub_pos_of_lt {a b : Coord} (h : a < b) : 0 < b - a :=
  (Rat.lt_iff_sub_pos a b).mp h

private theorem ne_zero_of_lt {a b : Coord} (h : a < b) : b - a ≠ 0 :=
  Rat.ne_of_gt (sub_pos_of_lt h)

theorem eval_oldStop {p : Piece} (hp : p.Valid) : p.eval p.oldStop = p.newStop := by
  have hden : p.oldStop - p.oldStart ≠ 0 := ne_zero_of_lt hp.1
  simp only [Piece.eval, Rat.div_def]
  rw [Rat.mul_comm (p.oldStop - p.oldStart) (p.newStop - p.newStart),
    Rat.mul_assoc, Rat.mul_inv_cancel _ hden]
  grind

theorem evalInverse_newStop {p : Piece} (hp : p.Valid) : p.evalInverse p.newStop = p.oldStop := by
  simpa [swap_eval] using eval_oldStop (swap_valid_iff.mpr hp)

theorem eval_strictMono {p : Piece} (hp : p.Valid) {x₁ x₂ : Coord} (hx : x₁ < x₂) :
    p.eval x₁ < p.eval x₂ := by
  have hold : 0 < p.oldStop - p.oldStart := sub_pos_of_lt hp.1
  have hnew : 0 < p.newStop - p.newStart := sub_pos_of_lt hp.2
  have hdx : x₁ - p.oldStart < x₂ - p.oldStart := by grind
  have hmul : (x₁ - p.oldStart) * (p.newStop - p.newStart) <
      (x₂ - p.oldStart) * (p.newStop - p.newStart) :=
    Rat.mul_lt_mul_of_pos_right hdx hnew
  have hinv : 0 < (p.oldStop - p.oldStart)⁻¹ := Rat.inv_pos.mpr hold
  have hdiv : (x₁ - p.oldStart) * (p.newStop - p.newStart) * (p.oldStop - p.oldStart)⁻¹ <
      (x₂ - p.oldStart) * (p.newStop - p.newStart) * (p.oldStop - p.oldStart)⁻¹ :=
    Rat.mul_lt_mul_of_pos_right hmul hinv
  simp only [Piece.eval, Rat.div_def]
  exact Rat.add_lt_add_left.mpr hdiv

theorem eval_mono {p : Piece} (hp : p.Valid) {x₁ x₂ : Coord} (hx : x₁ ≤ x₂) :
    p.eval x₁ ≤ p.eval x₂ := by
  by_cases hlt : x₁ < x₂
  · exact Rat.le_of_lt (eval_strictMono hp hlt)
  · have heq : x₁ = x₂ := by grind
    subst heq
    exact Rat.le_refl

theorem eval_lt_iff {p : Piece} (hp : p.Valid) {x₁ x₂ : Coord} :
    p.eval x₁ < p.eval x₂ ↔ x₁ < x₂ := by
  constructor
  · intro h
    by_cases hle : x₂ ≤ x₁
    · exfalso
      have := eval_mono hp hle
      grind
    · exact Rat.not_le.mp hle
  · exact eval_strictMono hp

theorem eval_le_iff {p : Piece} (hp : p.Valid) {x₁ x₂ : Coord} :
    p.eval x₁ ≤ p.eval x₂ ↔ x₁ ≤ x₂ := by
  constructor
  · intro h
    by_cases hlt : x₂ < x₁
    · exfalso
      have := eval_strictMono hp hlt
      grind
    · exact Rat.not_lt.mp hlt
  · exact eval_mono hp

theorem evalInverse_strictMono {p : Piece} (hp : p.Valid) {y₁ y₂ : Coord} (hy : y₁ < y₂) :
    p.evalInverse y₁ < p.evalInverse y₂ := by
  simpa [swap_eval] using eval_strictMono (swap_valid_iff.mpr hp) hy

theorem evalInverse_mono {p : Piece} (hp : p.Valid) {y₁ y₂ : Coord} (hy : y₁ ≤ y₂) :
    p.evalInverse y₁ ≤ p.evalInverse y₂ := by
  simpa [swap_eval] using eval_mono (swap_valid_iff.mpr hp) hy

theorem evalInverse_lt_iff {p : Piece} (hp : p.Valid) {y₁ y₂ : Coord} :
    p.evalInverse y₁ < p.evalInverse y₂ ↔ y₁ < y₂ := by
  simpa [swap_eval] using eval_lt_iff (swap_valid_iff.mpr hp)

theorem evalInverse_le_iff {p : Piece} (hp : p.Valid) {y₁ y₂ : Coord} :
    p.evalInverse y₁ ≤ p.evalInverse y₂ ↔ y₁ ≤ y₂ := by
  simpa [swap_eval] using eval_le_iff (swap_valid_iff.mpr hp)

theorem evalInverse_eval {p : Piece} (hp : p.Valid) (x : Coord) :
    p.evalInverse (p.eval x) = x := by
  have hold0 : p.oldStop - p.oldStart ≠ 0 := ne_zero_of_lt hp.1
  have hnew0 : p.newStop - p.newStart ≠ 0 := ne_zero_of_lt hp.2
  simp only [Piece.eval, Piece.evalInverse]
  have hdiff : p.newStart + (x - p.oldStart) * (p.newStop - p.newStart) / (p.oldStop - p.oldStart) -
      p.newStart = (x - p.oldStart) * (p.newStop - p.newStart) / (p.oldStop - p.oldStart) := by grind
  rw [hdiff, Rat.div_def, Rat.div_def]
  have hcalc : (x - p.oldStart) * (p.newStop - p.newStart) * (p.oldStop - p.oldStart)⁻¹ *
      (p.oldStop - p.oldStart) * (p.newStop - p.newStart)⁻¹ = x - p.oldStart := by
    calc
      (x - p.oldStart) * (p.newStop - p.newStart) * (p.oldStop - p.oldStart)⁻¹ *
          (p.oldStop - p.oldStart) * (p.newStop - p.newStart)⁻¹
        = (x - p.oldStart) * (p.newStop - p.newStart) *
            ((p.oldStop - p.oldStart)⁻¹ * (p.oldStop - p.oldStart)) *
            (p.newStop - p.newStart)⁻¹ := by grind
      _ = (x - p.oldStart) * (p.newStop - p.newStart) * 1 * (p.newStop - p.newStart)⁻¹ := by
            rw [Rat.mul_comm (p.oldStop - p.oldStart)⁻¹ (p.oldStop - p.oldStart),
              Rat.mul_inv_cancel _ hold0]
      _ = (x - p.oldStart) * ((p.newStop - p.newStart) * (p.newStop - p.newStart)⁻¹) := by grind
      _ = x - p.oldStart := by rw [Rat.mul_inv_cancel _ hnew0]; grind
  rw [hcalc]
  grind

theorem eval_evalInverse {p : Piece} (hp : p.Valid) (y : Coord) :
    p.eval (p.evalInverse y) = y := by
  simpa [swap_eval, swap_evalInverse] using evalInverse_eval (swap_valid_iff.mpr hp) y

theorem eval_max {p : Piece} (hp : p.Valid) (a b : Coord) :
    p.eval (max a b) = max (p.eval a) (p.eval b) := by
  rw [Rat.max_def, Rat.max_def]
  by_cases h : a ≤ b
  · have h' : p.eval a ≤ p.eval b := eval_mono hp h
    simp [h, h']
  · have h' : ¬ p.eval a ≤ p.eval b := fun he => h ((eval_le_iff hp).mp he)
    simp [h, h']

theorem eval_min {p : Piece} (hp : p.Valid) (a b : Coord) :
    p.eval (min a b) = min (p.eval a) (p.eval b) := by
  rw [Rat.min_def, Rat.min_def]
  by_cases h : a ≤ b
  · have h' : p.eval a ≤ p.eval b := eval_mono hp h
    simp [h, h']
  · have h' : ¬ p.eval a ≤ p.eval b := fun he => h ((eval_le_iff hp).mp he)
    simp [h, h']

theorem evalInverse_max {p : Piece} (hp : p.Valid) (a b : Coord) :
    p.evalInverse (max a b) = max (p.evalInverse a) (p.evalInverse b) := by
  simpa [swap_eval] using eval_max (swap_valid_iff.mpr hp) a b

theorem evalInverse_min {p : Piece} (hp : p.Valid) (a b : Coord) :
    p.evalInverse (min a b) = min (p.evalInverse a) (p.evalInverse b) := by
  simpa [swap_eval] using eval_min (swap_valid_iff.mpr hp) a b

/-- 两段在正交集 `[lo, hi]` 上形成的复合子段。 -/
@[reducible]
def subPiece (inner outer : Piece) (lo hi : Coord) : Piece :=
  { oldStart := inner.evalInverse lo
    oldStop := inner.evalInverse hi
    newStart := outer.eval lo
    newStop := outer.eval hi }

theorem subPiece_valid {inner outer : Piece} (hi1 : inner.Valid) (ho : outer.Valid)
    {lo hi : Coord} (hlh : lo < hi) : (subPiece inner outer lo hi).Valid :=
  ⟨evalInverse_strictMono hi1 hlh, eval_strictMono ho hlh⟩

theorem subPiece_eval {inner outer : Piece} (hi1 : inner.Valid) (ho : outer.Valid)
    {lo hi : Coord} (hlh : lo < hi) (z : Coord) :
    (subPiece inner outer lo hi).eval z = outer.eval (inner.eval z) := by
  have h1 : inner.newStop - inner.newStart ≠ 0 := ne_zero_of_lt hi1.2
  have h2 : outer.oldStop - outer.oldStart ≠ 0 := ne_zero_of_lt ho.1
  have hlh0 : hi - lo ≠ 0 := ne_zero_of_lt hlh
  have hden1 : inner.evalInverse hi - inner.evalInverse lo ≠ 0 :=
    ne_zero_of_lt (evalInverse_strictMono hi1 hlh)
  -- 先消去 `subPiece` 的差分表达，转化为 `inner` 与 `outer` 的斜率乘积。
  have holdDiff : inner.evalInverse hi - inner.evalInverse lo =
      (hi - lo) * (inner.oldStop - inner.oldStart) / (inner.newStop - inner.newStart) := by
    simp only [Piece.evalInverse]
    grind
  have hzDiff : z - inner.evalInverse lo =
      (inner.eval z - lo) * (inner.oldStop - inner.oldStart) / (inner.newStop - inner.newStart) := by
    have hz : z = inner.evalInverse (inner.eval z) := (evalInverse_eval hi1 z).symm
    have hsub : inner.evalInverse (inner.eval z) - inner.evalInverse lo =
        (inner.eval z - lo) * (inner.oldStop - inner.oldStart) / (inner.newStop - inner.newStart) := by
      simp only [Piece.evalInverse]
      grind
    rw [← hz] at hsub
    exact hsub
  have hnewDiff : outer.eval hi - outer.eval lo =
      (hi - lo) * (outer.newStop - outer.newStart) / (outer.oldStop - outer.oldStart) := by
    simp only [Piece.eval]
    grind
  have hold0 : inner.oldStop - inner.oldStart ≠ 0 := ne_zero_of_lt hi1.1
  have hdef : (subPiece inner outer lo hi).eval z =
      outer.eval lo + (z - inner.evalInverse lo) * (outer.eval hi - outer.eval lo) /
        (inner.evalInverse hi - inner.evalInverse lo) := rfl
  rw [hdef, hzDiff, hnewDiff, holdDiff]
  -- 纯有理恒等化简
  simp only [Rat.div_def]
  have step1 :
      (inner.eval z - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹ *
        ((hi - lo) * (outer.newStop - outer.newStart) * (outer.oldStop - outer.oldStart)⁻¹) *
        ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹
      = (inner.eval z - lo) * (outer.newStop - outer.newStart) * (outer.oldStop - outer.oldStart)⁻¹ := by
    have hinv_prod :
        ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹ =
          (hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart) := by
      have hne : (hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹ ≠ 0 := by
        intro hzero
        have : (hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹ *
            (inner.newStop - inner.newStart) = 0 := by rw [hzero]; grind
        rw [Rat.mul_assoc, Rat.mul_comm (inner.newStop - inner.newStart)⁻¹ _,
          Rat.mul_inv_cancel _ h1] at this
        have : hi - lo = 0 ∨ inner.oldStop - inner.oldStart = 0 := by
          by_cases hA : hi - lo = 0
          · exact Or.inl hA
          · right
            have hinvA := Rat.mul_inv_cancel _ hA
            have h2' : (hi - lo)⁻¹ * ((hi - lo) * (inner.oldStop - inner.oldStart)) = 0 := by
              have : (hi - lo) * (inner.oldStop - inner.oldStart) = 0 := by grind
              rw [this]; grind
            grind
        cases this with
        | inl hA => exact hlh0 hA
        | inr hB => exact hold0 hB
      -- 通过 `a * b = 1` 验证逆元形式，无需依赖 `Rat.mul_inv`
      have hmul1 :
          ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹) *
            ((hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart)) = 1 := by
        calc
          ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹) *
              ((hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart))
            = ((hi - lo) * (hi - lo)⁻¹) *
                ((inner.oldStop - inner.oldStart) * (inner.oldStop - inner.oldStart)⁻¹) *
                ((inner.newStop - inner.newStart)⁻¹ * (inner.newStop - inner.newStart)) := by grind
          _ = 1 * 1 * 1 := by
                rw [Rat.mul_inv_cancel _ hlh0, Rat.mul_inv_cancel _ hold0,
                  Rat.mul_comm (inner.newStop - inner.newStart)⁻¹ _, Rat.mul_inv_cancel _ h1]
          _ = 1 := by grind
      have huniq := congrArg (· * ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹) hmul1
      -- 左乘其逆
      calc
        ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹
          = 1 * ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹ := by grind
        _ = ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹) *
              ((hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart)) *
              ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹ := by
                rw [← hmul1]
        _ = ((hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart)) *
              (((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹) *
               ((hi - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹)⁻¹) := by grind
        _ = (hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart) := by
              rw [Rat.mul_inv_cancel _ hne]; grind
    rw [hinv_prod]
    calc
      (inner.eval z - lo) * (inner.oldStop - inner.oldStart) * (inner.newStop - inner.newStart)⁻¹ *
          ((hi - lo) * (outer.newStop - outer.newStart) * (outer.oldStop - outer.oldStart)⁻¹) *
          ((hi - lo)⁻¹ * (inner.oldStop - inner.oldStart)⁻¹ * (inner.newStop - inner.newStart))
        = (inner.eval z - lo) * (outer.newStop - outer.newStart) * (outer.oldStop - outer.oldStart)⁻¹ *
            ((hi - lo) * (hi - lo)⁻¹) *
            ((inner.oldStop - inner.oldStart) * (inner.oldStop - inner.oldStart)⁻¹) *
            ((inner.newStop - inner.newStart)⁻¹ * (inner.newStop - inner.newStart)) := by grind
      _ = (inner.eval z - lo) * (outer.newStop - outer.newStart) * (outer.oldStop - outer.oldStart)⁻¹ *
            1 * 1 * 1 := by
            rw [Rat.mul_inv_cancel _ hlh0, Rat.mul_inv_cancel _ hold0,
              Rat.mul_comm (inner.newStop - inner.newStart)⁻¹ _, Rat.mul_inv_cancel _ h1]
      _ = (inner.eval z - lo) * (outer.newStop - outer.newStart) * (outer.oldStop - outer.oldStart)⁻¹ := by grind
  rw [step1]
  simp only [Piece.eval, Rat.div_def]
  grind

theorem subPiece_evalInverse {inner outer : Piece} (hi1 : inner.Valid) (ho : outer.Valid)
    {lo hi : Coord} (hlh : lo < hi) (w : Coord) :
    (subPiece inner outer lo hi).evalInverse w = inner.evalInverse (outer.evalInverse w) := by
  have hswap : (subPiece inner outer lo hi).swap = subPiece outer.swap inner.swap lo hi := rfl
  rw [← swap_eval, hswap]
  exact subPiece_eval (swap_valid_iff.mpr ho) (swap_valid_iff.mpr hi1) hlh w

end Piece

/-! ## `Warp.Valid` 刻画与 `sortPieces` 不变式 -/

namespace Warp

/--
分段列表合法性的高阶等价刻画：每段自身严格递增，且任意前后两段在旧域与新像上均单调不重叠。
相比递归的 `validPieces`，此谓词更便于对 `map` / `flatMap` / `filterMap` 做组合推理。
-/
def ValidList (ps : List Piece) : Prop :=
  (∀ p ∈ ps, p.Valid) ∧
  ps.Pairwise (fun p q => p.oldStop ≤ q.oldStart ∧ p.newStop ≤ q.newStart)

theorem validPieces_iff_validList : ∀ (ps : List Piece),
    validPieces ps = true ↔ ValidList ps
  | [] => by simp [validPieces, ValidList]
  | [p] => by simp [validPieces, ValidList]
  | p :: q :: rest => by
      have ih := validPieces_iff_validList (q :: rest)
      simp only [validPieces, Bool.and_eq_true, decide_eq_true_eq, ih, ValidList,
        List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro ⟨⟨hp, _, hold, hnew⟩, hAll, hHead, hTail⟩
        refine ⟨⟨hp, hAll⟩, ⟨⟨hold, hnew⟩, ?_⟩, hHead, hTail⟩
        intro r hr
        have hqr := hHead r hr
        have hq : q.Valid := hAll.1
        exact ⟨by grind, by grind⟩
      · intro ⟨⟨hp, hAll⟩, ⟨⟨hold, hnew⟩, _⟩, hHead, hTail⟩
        refine ⟨⟨hp, ?_, hold, hnew⟩, hAll, hHead, hTail⟩
        have : p.oldStart < p.oldStop := hp.1
        grind

theorem valid_pieces_iff (ps : List Piece) : Warp.Valid (.pieces ps) ↔ ValidList ps :=
  validPieces_iff_validList ps

private theorem insertPiece_append_of_le (p : Piece) : ∀ (acc : List Piece),
    (∀ q ∈ acc, q.oldStart ≤ p.oldStart) →
    insertPiece p acc = acc ++ [p]
  | [], _ => rfl
  | q :: qs, h => by
      have hqp : q.oldStart ≤ p.oldStart := h q (by simp)
      have hnot : ¬ p.oldStart < q.oldStart := Rat.not_lt.mpr hqp
      simp only [insertPiece, ite_eq_right hnot, List.cons_append]
      congr 1
      exact insertPiece_append_of_le p qs (fun r hr => h r (by simp [hr]))

private theorem foldl_insertPiece_of_pairwise : ∀ (ps acc : List Piece),
    ps.Pairwise (fun p q => p.oldStart ≤ q.oldStart) →
    (∀ a ∈ acc, ∀ p ∈ ps, a.oldStart ≤ p.oldStart) →
    ps.foldl (fun acc p => insertPiece p acc) acc = acc ++ ps
  | [], acc, _, _ => by simp
  | p :: ps, acc, hsorted, hacc => by
      cases hsorted with
      | cons hhead htail =>
          simp only [List.foldl_cons]
          have hins : insertPiece p acc = acc ++ [p] :=
            insertPiece_append_of_le p acc (fun a ha => hacc a ha p (by simp))
          rw [hins]
          have hacc' : ∀ a ∈ acc ++ [p], ∀ r ∈ ps, a.oldStart ≤ r.oldStart := by
            intro a ha r hr
            simp only [List.mem_append, List.mem_singleton] at ha
            cases ha with
            | inl ha_acc => exact hacc a ha_acc r (by simp [hr])
            | inr hap =>
                subst a
                exact hhead r hr
          rw [foldl_insertPiece_of_pairwise ps (acc ++ [p]) htail hacc']
          simp

theorem sortPieces_eq_self {ps : List Piece}
    (h : ps.Pairwise (fun p q => p.oldStart ≤ q.oldStart)) : sortPieces ps = ps := by
  simpa [sortPieces] using foldl_insertPiece_of_pairwise ps [] h (by intro a ha; simp at ha)

theorem validList_pairwise_oldStart {ps : List Piece} (h : ValidList ps) :
    ps.Pairwise (fun p q => p.oldStart ≤ q.oldStart) := by
  rcases h with ⟨hAll, hPair⟩
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
      cases hPair with
      | cons hhead htail =>
          apply List.Pairwise.cons
          · intro q hq
            have hp : p.Valid := hAll p (by simp)
            have hpq := hhead q hq
            have : p.oldStart < p.oldStop := hp.1
            grind
          · exact ih (fun r hr => hAll r (by simp [hr])) htail

theorem validList_pairwise_lt_oldStart {ps : List Piece} (h : ValidList ps) :
    ps.Pairwise (fun p q => p.oldStart < q.oldStart) := by
  rcases h with ⟨hAll, hPair⟩
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
      cases hPair with
      | cons hhead htail =>
          apply List.Pairwise.cons
          · intro q hq
            have hp : p.Valid := hAll p (by simp)
            have hpq := hhead q hq
            have : p.oldStart < p.oldStop := hp.1
            grind
          · exact ih (fun r hr => hAll r (by simp [hr])) htail

theorem validList_sortPieces {ps : List Piece} (h : ValidList ps) : sortPieces ps = ps :=
  sortPieces_eq_self (validList_pairwise_oldStart h)

private theorem castSegments_of_validList : ∀ (ps : List Piece),
    (∀ p ∈ ps, p.Valid) →
    castSegments (ps.map fun p => ((p.oldStart, p.oldStop), (p.newStart, p.newStop))) = .ok ps
  | [], _ => rfl
  | p :: ps, h => by
      have hp : p.oldStart < p.oldStop ∧ p.newStart < p.newStop := h p (by simp)
      have ih := castSegments_of_validList ps (fun q hq => h q (by simp [hq]))
      simp only [List.map_cons, castSegments, ite_eq_left hp, ih]

private theorem checkLayout_of_validList : ∀ (ps : List Piece),
    ValidList ps → checkLayout ps = .ok ()
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: rest, h => by
      have hpq : p.oldStop ≤ q.oldStart ∧ p.newStop ≤ q.newStart := by
        rcases h with ⟨_, hPair⟩
        rw [List.pairwise_cons] at hPair
        exact hPair.1 q (by simp)
      have hTail : ValidList (q :: rest) := by
        rcases h with ⟨hAll, hPair⟩
        rw [List.pairwise_cons] at hPair
        exact ⟨fun r hr => hAll r (by simp [hr]), hPair.2⟩
      have h1 : ¬ q.oldStart < p.oldStop := Rat.not_lt.mpr hpq.1
      have h2 : ¬ q.newStart < p.newStop := Rat.not_lt.mpr hpq.2
      simp only [checkLayout, h1, h2, ↓reduceIte]
      exact checkLayout_of_validList (q :: rest) hTail

/-- 任何满足 `ValidList` 的分段列表通过 `fromSegments` 装配都会精确返回原分段且合法。 -/
theorem fromSegments_of_validList {ps : List Piece} (h : ValidList ps) :
    Warp.fromSegments (ps.map fun p => ((p.oldStart, p.oldStop), (p.newStart, p.newStop))) =
      .ok (.pieces ps) := by
  simp only [Warp.fromSegments, castSegments_of_validList ps h.1, validList_sortPieces h,
    checkLayout_of_validList ps h]

/-! ## `Warp.invert` 的一般性质 -/

theorem validList_map_swap {ps : List Piece} (h : ValidList ps) :
    ValidList (ps.map Piece.swap) := by
  rcases h with ⟨hAll, hPair⟩
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨p, hp, rfl⟩
    exact Piece.swap_valid_iff.mpr (hAll p hp)
  · rw [List.pairwise_map]
    exact hPair.imp fun {p q} hpq => ⟨hpq.2, hpq.1⟩

/-- 合法 Warp 求逆后仍合法。 -/
theorem invert_valid {w : Warp} (hw : w.Valid) : (Warp.invert w).Valid := by
  cases w with
  | identity => exact trivial
  | pieces ps =>
      have hV : ValidList ps := (valid_pieces_iff ps).mp hw
      have hSwap : ValidList (ps.map Piece.swap) := validList_map_swap hV
      have hSort : sortPieces (ps.map Piece.swap) = ps.map Piece.swap := validList_sortPieces hSwap
      change validPieces (sortPieces (ps.map Piece.swap)) = true
      rw [hSort]
      exact (validPieces_iff_validList _).mpr hSwap

/-- 合法 Warp 上求逆是对合：`invert (invert w) = w`。 -/
theorem invert_invert {w : Warp} (hw : w.Valid) : Warp.invert (Warp.invert w) = w := by
  cases w with
  | identity => rfl
  | pieces ps =>
      have hV : ValidList ps := (valid_pieces_iff ps).mp hw
      have hSwap : ValidList (ps.map Piece.swap) := validList_map_swap hV
      have hSort1 : sortPieces (ps.map Piece.swap) = ps.map Piece.swap := validList_sortPieces hSwap
      have hSort2 : sortPieces ps = ps := validList_sortPieces hV
      change Warp.pieces (sortPieces ((sortPieces (ps.map Piece.swap)).map Piece.swap)) =
        Warp.pieces ps
      rw [hSort1, List.map_map]
      have hId : (Piece.swap ∘ Piece.swap) = id := by
        funext p
        exact Piece.swap_swap p
      rw [hId, List.map_id, hSort2]

/-! ## `Warp.compose` 的一般性质 -/

private theorem flatMap_eq {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem filterMap_eq {α β : Type} (l : List α) {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filterMap_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem compose_empty_left (w : Warp) :
    Warp.compose (.pieces []) w = .pieces [] := by
  cases w with
  | identity => rfl
  | pieces ps =>
      simp only [Warp.compose, List.foldl_nil]
      have hnil : (ps.flatMap fun _ => ([] : List Piece)) = [] := by
        induction ps <;> simp [*]
      rw [hnil]
      rfl

theorem compose_empty_right (w : Warp) :
    Warp.compose w (.pieces []) = .pieces [] := by
  cases w <;> rfl

/-- 两段复合的单对局部核。 -/
@[reducible]
def composePair (inner outer : Piece) : Option Piece :=
  let lo := max inner.newStart outer.oldStart
  let hi := min inner.newStop outer.oldStop
  if lo < hi then some (Piece.subPiece inner outer lo hi) else none

private theorem foldl_composePair_eq (inner : Piece) (outers : List Piece) (acc : List Piece) :
    outers.foldl (fun acc outerPiece =>
      let lo := max inner.newStart outerPiece.oldStart
      let hi := min inner.newStop outerPiece.oldStop
      if lo < hi then
        acc ++ [{
          oldStart := inner.evalInverse lo
          oldStop := inner.evalInverse hi
          newStart := outerPiece.eval lo
          newStop := outerPiece.eval hi
        }]
      else
        acc) acc = acc ++ outers.filterMap (composePair inner) := by
  induction outers generalizing acc with
  | nil => simp
  | cons q qs ih =>
      simp only [List.foldl_cons, List.filterMap_cons, composePair]
      by_cases h : max inner.newStart q.oldStart < min inner.newStop q.oldStop
      · simp only [h, ↓reduceIte]
        rw [ih (acc ++ [Piece.subPiece inner q (max inner.newStart q.oldStart) (min inner.newStop q.oldStop)])]
        simp [List.append_assoc]
      · simp only [h, ↓reduceIte]
        exact ih acc

/-- 用标准的 `flatMap` + `filterMap` 改写分段 `compose`，便于代数推理。 -/
theorem compose_pieces_eq (outerPieces innerPieces : List Piece) :
    Warp.compose (.pieces outerPieces) (.pieces innerPieces) =
      .pieces (sortPieces (innerPieces.flatMap fun innerPiece =>
        outerPieces.filterMap (composePair innerPiece))) := by
  simp only [Warp.compose]
  congr 2
  refine flatMap_eq innerPieces ?_
  intro innerPiece _
  exact foldl_composePair_eq innerPiece outerPieces []

theorem validList_trichotomy {ps : List Piece} (hV : ValidList ps)
    {a b : Piece} (ha : a ∈ ps) (hb : b ∈ ps) :
    a = b ∨
      (a.oldStop ≤ b.oldStart ∧ a.newStop ≤ b.newStart) ∨
      (b.oldStop ≤ a.oldStart ∧ b.newStop ≤ a.newStart) := by
  have hPair := hV.2
  clear hV
  induction hPair with
  | nil => simp at ha
  | @cons p ps hhead htail ih =>
      simp only [List.mem_cons] at ha hb
      cases ha with
      | inl hap =>
          subst a
          cases hb with
          | inl hbp => exact Or.inl hbp.symm
          | inr hbs => exact Or.inr (Or.inl (hhead b hbs))
      | inr has =>
          cases hb with
          | inl hbp =>
              subst b
              exact Or.inr (Or.inr (hhead a has))
          | inr hbs => exact ih has hbs

theorem composeList_validList {outerPieces innerPieces : List Piece}
    (ho : ValidList outerPieces) (hi : ValidList innerPieces) :
    ValidList (innerPieces.flatMap fun p => outerPieces.filterMap (composePair p)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [List.mem_flatMap] at hr
    rcases hr with ⟨p, hp, hrq⟩
    rw [List.mem_filterMap] at hrq
    rcases hrq with ⟨q, hq, hcp⟩
    simp only [composePair] at hcp
    split at hcp
    · next hlh =>
        cases hcp
        exact Piece.subPiece_valid (hi.1 p hp) (ho.1 q hq) hlh
    · cases hcp
  · rw [List.pairwise_flatMap]
    constructor
    · intro p hp
      rw [List.pairwise_filterMap]
      refine ho.2.imp_of_mem ?_
      intro q₁ q₂ hq₁ hq₂ hq r₁ hcp₁ r₂ hcp₂
      simp only [composePair] at hcp₁ hcp₂
      split at hcp₁
      · next hlh₁ =>
          cases hcp₁
          split at hcp₂
          · next hlh₂ =>
              cases hcp₂
              have hpv : p.Valid := hi.1 p hp
              have hq₁v : q₁.Valid := ho.1 q₁ hq₁
              have hq₂v : q₂.Valid := ho.1 q₂ hq₂
              have hhi_lo : min p.newStop q₁.oldStop ≤ max p.newStart q₂.oldStart := by
                have h1 : min p.newStop q₁.oldStop ≤ q₁.oldStop := by grind
                have h2 : q₂.oldStart ≤ max p.newStart q₂.oldStart := by grind
                exact Rat.le_trans h1 (Rat.le_trans hq.1 h2)
              refine ⟨?_, ?_⟩
              · exact Piece.evalInverse_mono hpv hhi_lo
              · have hleft : q₁.eval (min p.newStop q₁.oldStop) ≤ q₁.newStop := by
                  rw [← Piece.eval_oldStop hq₁v]
                  exact Piece.eval_mono hq₁v (by grind)
                have hright : q₂.newStart ≤ q₂.eval (max p.newStart q₂.oldStart) := by
                  rw [← Piece.eval_oldStart q₂]
                  exact Piece.eval_mono hq₂v (by grind)
                exact Rat.le_trans hleft (Rat.le_trans hq.2 hright)
          · cases hcp₂
      · cases hcp₁
    · refine hi.2.imp_of_mem ?_
      intro p₁ p₂ hp₁ hp₂ hp r₁ hr₁ r₂ hr₂
      rw [List.mem_filterMap] at hr₁ hr₂
      rcases hr₁ with ⟨q₁, hq₁, hcp₁⟩
      rcases hr₂ with ⟨q₂, hq₂, hcp₂⟩
      simp only [composePair] at hcp₁ hcp₂
      split at hcp₁
      · next hlh₁ =>
          cases hcp₁
          split at hcp₂
          · next hlh₂ =>
              cases hcp₂
              have hp₁v : p₁.Valid := hi.1 p₁ hp₁
              have hp₂v : p₂.Valid := hi.1 p₂ hp₂
              have hq₁v : q₁.Valid := ho.1 q₁ hq₁
              have hq₂v : q₂.Valid := ho.1 q₂ hq₂
              have hhi₁ : min p₁.newStop q₁.oldStop ≤ p₁.newStop := by grind
              have hlo₂ : p₂.newStart ≤ max p₂.newStart q₂.oldStart := by grind
              refine ⟨?_, ?_⟩
              · have h1 : p₁.evalInverse (min p₁.newStop q₁.oldStop) ≤ p₁.oldStop := by
                  rw [← Piece.evalInverse_newStop hp₁v]
                  exact Piece.evalInverse_mono hp₁v hhi₁
                have h2 : p₂.oldStart ≤ p₂.evalInverse (max p₂.newStart q₂.oldStart) := by
                  rw [← Piece.evalInverse_newStart p₂]
                  exact Piece.evalInverse_mono hp₂v hlo₂
                exact Rat.le_trans h1 (Rat.le_trans hp.1 h2)
              · have hcross : min p₁.newStop q₁.oldStop ≤ max p₂.newStart q₂.oldStart :=
                  Rat.le_trans hhi₁ (Rat.le_trans hp.2 hlo₂)
                rcases validList_trichotomy ho hq₁ hq₂ with heq | h12 | h21
                · subst q₂
                  have hle : min p₁.newStop q₁.oldStop ≤ max p₂.newStart q₁.oldStart := hcross
                  exact Piece.eval_mono hq₁v hle
                · have h1 : q₁.eval (min p₁.newStop q₁.oldStop) ≤ q₁.newStop := by
                    rw [← Piece.eval_oldStop hq₁v]
                    exact Piece.eval_mono hq₁v (by grind)
                  have h2 : q₂.newStart ≤ q₂.eval (max p₂.newStart q₂.oldStart) := by
                    rw [← Piece.eval_oldStart q₂]
                    exact Piece.eval_mono hq₂v (by grind)
                  exact Rat.le_trans h1 (Rat.le_trans h12.2 h2)
                · exfalso
                  have hq1_le : q₁.oldStart ≤ max p₁.newStart q₁.oldStart := by grind
                  have hq2_le : min p₂.newStop q₂.oldStop ≤ q₂.oldStop := by grind
                  grind
          · cases hcp₂
      · cases hcp₁

/-- 两个合法 Warp 复合后仍合法。 -/
theorem compose_valid {outer inner : Warp} (ho : outer.Valid) (hi : inner.Valid) :
    (Warp.compose outer inner).Valid := by
  cases outer with
  | identity => simpa [Warp.compose_identity_left] using hi
  | pieces outerPieces =>
      cases inner with
      | identity => simpa [Warp.compose_identity_right] using ho
      | pieces innerPieces =>
          rw [compose_pieces_eq]
          have ho' : ValidList outerPieces := (valid_pieces_iff outerPieces).mp ho
          have hi' : ValidList innerPieces := (valid_pieces_iff innerPieces).mp hi
          have hComp : ValidList (innerPieces.flatMap fun p => outerPieces.filterMap (composePair p)) :=
            composeList_validList ho' hi'
          rw [validList_sortPieces hComp]
          exact (valid_pieces_iff _).mpr hComp

private theorem eq_of_perm_pairwise_lt : ∀ {l₁ l₂ : List Piece},
    l₁.Pairwise (fun a b => a.oldStart < b.oldStart) →
    l₂.Pairwise (fun a b => a.oldStart < b.oldStart) →
    l₁.Perm l₂ →
    l₁ = l₂
  | [], l₂, _, _, hperm => by
      cases l₂ with
      | nil => rfl
      | cons b bs =>
          have : b ∈ ([] : List Piece) := hperm.mem_iff.mpr (by simp)
          simp at this
  | a :: as, [], _, _, hperm => by
      have : a ∈ ([] : List Piece) := hperm.mem_iff.mp (by simp)
      simp at this
  | a :: as, b :: bs, h1, h2, hperm => by
      rw [List.pairwise_cons] at h1 h2
      by_cases hab : a = b
      · subst b
        congr 1
        exact eq_of_perm_pairwise_lt h1.2 h2.2 (List.Perm.cons_inv hperm)
      · exfalso
        have ha : a ∈ b :: bs := hperm.mem_iff.mp (by simp)
        have hb : b ∈ a :: as := hperm.mem_iff.mpr (by simp)
        simp only [List.mem_cons] at ha hb
        have ha' : a ∈ bs := ha.resolve_left hab
        have hb' : b ∈ as := hb.resolve_left (Ne.symm hab)
        have hlt1 : a.oldStart < b.oldStart := h1.1 b hb'
        have hlt2 : b.oldStart < a.oldStart := h2.1 a ha'
        grind

private theorem perm_append_left_swap {α : Type} (A B C : List α) :
    (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := by
  have h1 : (A ++ (B ++ C)).Perm ((A ++ B) ++ C) := by
    rw [List.append_assoc]
  have h2 : ((A ++ B) ++ C).Perm ((B ++ A) ++ C) :=
    List.Perm.append_right C List.perm_append_comm
  have h3 : ((B ++ A) ++ C).Perm (B ++ (A ++ C)) := by
    rw [List.append_assoc]
  exact h1.trans (h2.trans h3)

private theorem perm_filterMap_append_flatMap {α β γ : Type}
    (x : α) (xs : List α) (ys : List β) (g : α → β → Option γ) :
    (ys.filterMap (g x) ++ ys.flatMap (fun y => xs.filterMap (fun x' => g x' y))).Perm
      (ys.flatMap fun y => (x :: xs).filterMap (fun x' => g x' y)) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      cases hx : g x y with
      | none =>
          exact (perm_append_left_swap _ _ _).trans (List.Perm.append_left _ ih)
      | some z =>
          simp only [List.cons_append]
          exact List.Perm.cons z ((perm_append_left_swap _ _ _).trans (List.Perm.append_left _ ih))

private theorem perm_flatMap_filterMap_swap {α β γ : Type}
    (xs : List α) (ys : List β) (g : α → β → Option γ) :
    (xs.flatMap fun x => ys.filterMap (g x)).Perm
      (ys.flatMap fun y => xs.filterMap (fun x => g x y)) := by
  induction xs with
  | nil =>
      simp only [List.flatMap_nil, List.filterMap_nil]
      have hnil : (ys.flatMap fun _ => ([] : List γ)) = [] := by
        induction ys <;> simp [*]
      rw [hnil]
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      have h1 : (ys.filterMap (g x) ++ xs.flatMap fun x' => ys.filterMap (g x')).Perm
          (ys.filterMap (g x) ++ ys.flatMap fun y => xs.filterMap (fun x' => g x' y)) :=
        List.Perm.append_left (ys.filterMap (g x)) ih
      exact h1.trans (perm_filterMap_append_flatMap x xs ys g)

private theorem composePair_swap (p₁ p₂ : Piece) :
    (composePair p₁ p₂).map Piece.swap = composePair p₂.swap p₁.swap := by
  have hmax : max p₁.newStart p₂.oldStart = max p₂.oldStart p₁.newStart := by grind
  have hmin : min p₁.newStop p₂.oldStop = min p₂.oldStop p₁.newStop := by grind
  by_cases h : max p₁.newStart p₂.oldStart < min p₁.newStop p₂.oldStop
  · have h' : max p₂.oldStart p₁.newStart < min p₂.oldStop p₁.newStop := by rw [← hmax, ← hmin]; exact h
    simp only [composePair, h, h', ↓reduceIte, Option.map]
    congr 1
    simp only [Piece.subPiece, Piece.eval, Piece.evalInverse, Piece.swap, hmax, hmin]
  · have h' : ¬ max p₂.oldStart p₁.newStart < min p₂.oldStop p₁.newStop := by rw [← hmax, ← hmin]; exact h
    simp only [composePair, h, h', ↓reduceIte, Option.map]

/-- 复合的逆等于逆的反向复合：`invert (compose w2 w1) = compose (invert w1) (invert w2)`。 -/
theorem compose_invert {w₂ w₁ : Warp} (hw₂ : w₂.Valid) (hw₁ : w₁.Valid) :
    Warp.invert (Warp.compose w₂ w₁) = Warp.compose (Warp.invert w₁) (Warp.invert w₂) := by
  cases w₂ with
  | identity =>
      simp [Warp.compose_identity_left, Warp.invert_identity, Warp.compose_identity_right]
  | pieces ps₂ =>
      cases w₁ with
      | identity =>
          simp [Warp.compose_identity_left, Warp.invert_identity, Warp.compose_identity_right]
      | pieces ps₁ =>
          have hv₂ : ValidList ps₂ := (valid_pieces_iff ps₂).mp hw₂
          have hv₁ : ValidList ps₁ := (valid_pieces_iff ps₁).mp hw₁
          have hComp : ValidList (ps₁.flatMap fun p₁ => ps₂.filterMap (composePair p₁)) :=
            composeList_validList hv₂ hv₁
          have hCompSwap : ValidList ((ps₁.flatMap fun p₁ => ps₂.filterMap (composePair p₁)).map Piece.swap) :=
            validList_map_swap hComp
          have hInv₁ : ValidList (ps₁.map Piece.swap) := validList_map_swap hv₁
          have hInv₂ : ValidList (ps₂.map Piece.swap) := validList_map_swap hv₂
          have hRhsComp : ValidList ((ps₂.map Piece.swap).flatMap fun q₂ =>
              (ps₁.map Piece.swap).filterMap (composePair q₂)) :=
            composeList_validList hInv₁ hInv₂
          rw [compose_pieces_eq]
          change Warp.pieces (sortPieces ((sortPieces (ps₁.flatMap fun p₁ =>
              ps₂.filterMap (composePair p₁))).map Piece.swap)) =
            Warp.compose (Warp.pieces (sortPieces (ps₁.map Piece.swap)))
              (Warp.pieces (sortPieces (ps₂.map Piece.swap)))
          rw [validList_sortPieces hComp, validList_sortPieces hCompSwap]
          rw [validList_sortPieces hInv₁, validList_sortPieces hInv₂]
          rw [compose_pieces_eq, validList_sortPieces hRhsComp]
          congr 1
          have hLhsEq :
              (ps₁.flatMap fun p₁ => ps₂.filterMap (composePair p₁)).map Piece.swap =
                ps₁.flatMap fun p₁ => ps₂.filterMap fun p₂ => composePair p₂.swap p₁.swap := by
            rw [List.map_flatMap]
            refine flatMap_eq ps₁ ?_
            intro p₁ _
            rw [List.map_filterMap]
            refine filterMap_eq ps₂ ?_
            intro p₂ _
            exact composePair_swap p₁ p₂
          have hRhsEq :
              (ps₂.map Piece.swap).flatMap (fun q₂ =>
                  (ps₁.map Piece.swap).filterMap (composePair q₂)) =
                ps₂.flatMap fun p₂ => ps₁.filterMap fun p₁ => composePair p₂.swap p₁.swap := by
            rw [List.flatMap_map]
            refine flatMap_eq ps₂ ?_
            intro p₂ _
            rw [List.filterMap_map]
            rfl
          have hRhsSwapValid : ValidList (ps₂.flatMap fun p₂ => ps₁.filterMap fun p₁ =>
              composePair p₂.swap p₁.swap) := by
            rw [← hRhsEq]
            exact hRhsComp
          have hLhsSwapValid : ValidList (ps₁.flatMap fun p₁ => ps₂.filterMap fun p₂ =>
              composePair p₂.swap p₁.swap) := by
            rw [← hLhsEq]
            exact hCompSwap
          rw [hLhsEq, hRhsEq]
          exact eq_of_perm_pairwise_lt
            (validList_pairwise_lt_oldStart hLhsSwapValid)
            (validList_pairwise_lt_oldStart hRhsSwapValid)
            (perm_flatMap_filterMap_swap ps₁ ps₂ (fun p₁ p₂ => composePair p₂.swap p₁.swap))

private theorem composePair_assoc {p₁ p₂ p₃ : Piece}
    (hp₁ : p₁.Valid) (hp₂ : p₂.Valid) (hp₃ : p₃.Valid) :
    (composePair p₁ p₂).bind (fun r₁₂ => composePair r₁₂ p₃) =
      (composePair p₂ p₃).bind (fun r₂₃ => composePair p₁ r₂₃) := by
  let L := max (p₂.eval p₁.newStart) (max p₂.newStart p₃.oldStart)
  let H := min (p₂.eval p₁.newStop) (min p₂.newStop p₃.oldStop)
  let target : Option Piece :=
    if L < H then
      some {
        oldStart := p₁.evalInverse (p₂.evalInverse L)
        oldStop := p₁.evalInverse (p₂.evalInverse H)
        newStart := p₃.eval L
        newStop := p₃.eval H
      }
    else
      none
  have hLHS : (composePair p₁ p₂).bind (fun r₁₂ => composePair r₁₂ p₃) = target := by
    simp only [composePair]
    split
    · next h12 =>
        simp only [Option.bind_some, Piece.subPiece]
        have hLo : max (p₂.eval (max p₁.newStart p₂.oldStart)) p₃.oldStart = L := by
          rw [Piece.eval_max hp₂, Piece.eval_oldStart p₂]
          grind
        have hHi : min (p₂.eval (min p₁.newStop p₂.oldStop)) p₃.oldStop = H := by
          rw [Piece.eval_min hp₂, Piece.eval_oldStop hp₂]
          grind
        rw [hLo, hHi]
        split
        · next hLH =>
            simp only [target, hLH, ↓reduceIte]
            congr 1
            have hinvL : (Piece.subPiece p₁ p₂ (max p₁.newStart p₂.oldStart)
                (min p₁.newStop p₂.oldStop)).evalInverse L = p₁.evalInverse (p₂.evalInverse L) :=
              Piece.subPiece_evalInverse hp₁ hp₂ h12 L
            have hinvH : (Piece.subPiece p₁ p₂ (max p₁.newStart p₂.oldStart)
                (min p₁.newStop p₂.oldStop)).evalInverse H = p₁.evalInverse (p₂.evalInverse H) :=
              Piece.subPiece_evalInverse hp₁ hp₂ h12 H
            simp only [Piece.subPiece] at hinvL hinvH ⊢
            rw [hinvL, hinvH]
        · next hnot =>
            simp only [target, hnot, ↓reduceIte]
    · next hnot12 =>
        simp only [Option.bind_none]
        have hnotLH : ¬ L < H := by
          intro hLH
          have h1 : p₂.eval (max p₁.newStart p₂.oldStart) ≤ L := by
            rw [Piece.eval_max hp₂, Piece.eval_oldStart p₂]
            grind
          have h2 : H ≤ p₂.eval (min p₁.newStop p₂.oldStop) := by
            rw [Piece.eval_min hp₂, Piece.eval_oldStop hp₂]
            grind
          have hlt : p₂.eval (max p₁.newStart p₂.oldStart) < p₂.eval (min p₁.newStop p₂.oldStop) := by
            grind
          exact hnot12 ((Piece.eval_lt_iff hp₂).mp hlt)
        simp only [target, hnotLH, ↓reduceIte]
  have hRHS : (composePair p₂ p₃).bind (fun r₂₃ => composePair p₁ r₂₃) = target := by
    simp only [composePair]
    split
    · next h23 =>
        simp only [Option.bind_some, Piece.subPiece]
        have hLoEval : p₂.eval (max p₁.newStart (p₂.evalInverse (max p₂.newStart p₃.oldStart))) = L := by
          rw [Piece.eval_max hp₂, Piece.eval_evalInverse hp₂]
        have hHiEval : p₂.eval (min p₁.newStop (p₂.evalInverse (min p₂.newStop p₃.oldStop))) = H := by
          rw [Piece.eval_min hp₂, Piece.eval_evalInverse hp₂]
        have hCond :
            (max p₁.newStart (p₂.evalInverse (max p₂.newStart p₃.oldStart)) <
              min p₁.newStop (p₂.evalInverse (min p₂.newStop p₃.oldStop))) ↔ L < H := by
          rw [← Piece.eval_lt_iff hp₂, hLoEval, hHiEval]
        by_cases hLH : L < H
        · have hR : max p₁.newStart (p₂.evalInverse (max p₂.newStart p₃.oldStart)) <
              min p₁.newStop (p₂.evalInverse (min p₂.newStop p₃.oldStop)) := hCond.mpr hLH
          simp only [hR, hLH, target, ↓reduceIte]
          congr 1
          have hevL : (Piece.subPiece p₂ p₃ (max p₂.newStart p₃.oldStart)
              (min p₂.newStop p₃.oldStop)).eval
                (max p₁.newStart (p₂.evalInverse (max p₂.newStart p₃.oldStart))) = p₃.eval L := by
            rw [Piece.subPiece_eval hp₂ hp₃ h23, hLoEval]
          have hevH : (Piece.subPiece p₂ p₃ (max p₂.newStart p₃.oldStart)
              (min p₂.newStop p₃.oldStop)).eval
                (min p₁.newStop (p₂.evalInverse (min p₂.newStop p₃.oldStop))) = p₃.eval H := by
            rw [Piece.subPiece_eval hp₂ hp₃ h23, hHiEval]
          have hL' : p₂.evalInverse L =
              max p₁.newStart (p₂.evalInverse (max p₂.newStart p₃.oldStart)) := by
            rw [← hLoEval, Piece.evalInverse_eval hp₂]
          have hH' : p₂.evalInverse H =
              min p₁.newStop (p₂.evalInverse (min p₂.newStop p₃.oldStop)) := by
            rw [← hHiEval, Piece.evalInverse_eval hp₂]
          simp only [Piece.subPiece] at hevL hevH ⊢
          rw [hevL, hevH, hL', hH']
        · have hnotR : ¬ max p₁.newStart (p₂.evalInverse (max p₂.newStart p₃.oldStart)) <
              min p₁.newStop (p₂.evalInverse (min p₂.newStop p₃.oldStop)) := by
            intro hr
            exact hLH (hCond.mp hr)
          simp only [hnotR, hLH, target, ↓reduceIte]
    · next hnot23 =>
        simp only [Option.bind_none]
        have hnotLH : ¬ L < H := by
          intro hLH
          have h1 : max p₂.newStart p₃.oldStart ≤ L := by grind
          have h2 : H ≤ min p₂.newStop p₃.oldStop := by grind
          exact hnot23 (by grind)
        simp only [target, hnotLH, ↓reduceIte]
  exact hLHS.trans hRHS.symm

private theorem filterMap_flatMap_eq {α β γ : Type}
    (xs : List α) (f : α → List β) (g : β → Option γ) :
    (xs.flatMap f).filterMap g = xs.flatMap fun x => (f x).filterMap g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.filterMap_append, ih]

private theorem filterMap_filterMap_eq {α β γ : Type}
    (xs : List α) (f : α → Option β) (g : β → Option γ) :
    (xs.filterMap f).filterMap g = xs.filterMap fun x => (f x).bind g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filterMap_cons]
      cases f x with
      | none => simpa using ih
      | some b =>
          simp only [List.filterMap_cons, Option.bind_some]
          cases g b with
          | none => simpa using ih
          | some c => simpa using congrArg (c :: ·) ih

private theorem flatMap_filterMap_eq {α β γ : Type}
    (xs : List α) (f : α → Option β) (g : β → List γ) :
    (xs.filterMap f).flatMap g = xs.flatMap fun x => match f x with | none => [] | some b => g b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      cases f x with
      | none => simpa using ih
      | some b => simpa using congrArg (g b ++ ·) ih

/--
合法 Warp 上的复合满足严格结合律：`compose w3 (compose w2 w1) = compose (compose w3 w2) w1`。
两端点边界与零长度交集丢弃规则在两种括号下保持完全一致。
-/
theorem compose_assoc {w₁ w₂ w₃ : Warp}
    (hw₁ : w₁.Valid) (hw₂ : w₂.Valid) (hw₃ : w₃.Valid) :
    Warp.compose w₃ (Warp.compose w₂ w₁) = Warp.compose (Warp.compose w₃ w₂) w₁ := by
  cases w₁ with
  | identity =>
      simp [Warp.compose_identity_right]
  | pieces ps₁ =>
      cases w₂ with
      | identity =>
          simp [Warp.compose_identity_left, Warp.compose_identity_right]
      | pieces ps₂ =>
          cases w₃ with
          | identity =>
              simp [Warp.compose_identity_left]
          | pieces ps₃ =>
              have hv₁ : ValidList ps₁ := (valid_pieces_iff ps₁).mp hw₁
              have hv₂ : ValidList ps₂ := (valid_pieces_iff ps₂).mp hw₂
              have hv₃ : ValidList ps₃ := (valid_pieces_iff ps₃).mp hw₃
              have hv₁₂ : ValidList (ps₁.flatMap fun p₁ => ps₂.filterMap (composePair p₁)) :=
                composeList_validList hv₂ hv₁
              have hv₂₃ : ValidList (ps₂.flatMap fun p₂ => ps₃.filterMap (composePair p₂)) :=
                composeList_validList hv₃ hv₂
              have hvL : ValidList ((ps₁.flatMap fun p₁ => ps₂.filterMap (composePair p₁)).flatMap
                  fun r₁₂ => ps₃.filterMap (composePair r₁₂)) :=
                composeList_validList hv₃ hv₁₂
              have hvR : ValidList (ps₁.flatMap fun p₁ =>
                  (ps₂.flatMap fun p₂ => ps₃.filterMap (composePair p₂)).filterMap (composePair p₁)) :=
                composeList_validList hv₂₃ hv₁
              rw [compose_pieces_eq ps₂ ps₁, validList_sortPieces hv₁₂]
              rw [compose_pieces_eq ps₃ _, validList_sortPieces hvL]
              rw [compose_pieces_eq ps₃ ps₂, validList_sortPieces hv₂₃]
              rw [compose_pieces_eq _ ps₁, validList_sortPieces hvR]
              congr 1
              rw [List.flatMap_assoc]
              refine flatMap_eq ps₁ ?_
              intro p₁ hp₁
              rw [flatMap_filterMap_eq, filterMap_flatMap_eq]
              refine flatMap_eq ps₂ ?_
              intro p₂ hp₂
              rw [filterMap_filterMap_eq]
              cases h12 : composePair p₁ p₂ with
              | none =>
                  have hnil : (ps₃.filterMap fun _ => (none : Option Piece)) = [] := by
                    induction ps₃ <;> simp [*]
                  have hzero : ps₃.filterMap (fun p₃ => (composePair p₂ p₃).bind (composePair p₁)) = [] := by
                    rw [← hnil]
                    refine filterMap_eq ps₃ ?_
                    intro p₃ hp₃
                    have h := composePair_assoc (hv₁.1 p₁ hp₁) (hv₂.1 p₂ hp₂) (hv₃.1 p₃ hp₃)
                    rw [h12] at h
                    exact h.symm
                  simp [hzero]
              | some r₁₂ =>
                  simp only
                  refine filterMap_eq ps₃ ?_
                  intro p₃ hp₃
                  have h := composePair_assoc (hv₁.1 p₁ hp₁) (hv₂.1 p₂ hp₂) (hv₃.1 p₃ hp₃)
                  rw [h12] at h
                  exact h

end Warp

end NeumeCore
