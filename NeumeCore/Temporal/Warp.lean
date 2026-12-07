import NeumeCore.Temporal.Types

namespace NeumeCore

/-- 一段严格递增的线性映射；单段与整段布局合法性分别由 `Piece.Valid`、`Warp.Valid` 陈述。 -/
structure Piece where
  oldStart : Coord
  oldStop  : Coord
  newStart : Coord
  newStop  : Coord
  deriving Repr, DecidableEq

inductive Warp where
  | identity
  | pieces (pieces : List Piece)
  deriving Repr, DecidableEq

inductive AssemblyError where
  | invalidSegment
  | segmentsOverlap
  | nonMonotone
  deriving Repr, DecidableEq

inductive Coverage where
  | ok (interval : Interval)
  | clip (covered lost : List Interval)
  | undefined
  deriving Repr, DecidableEq

inductive IntervalError where
  | invalidInterval
  deriving Repr, DecidableEq

namespace Piece

/-- 与 `Tamale.Warp.from_segments/1` 相同的单段严格递增要求。 -/
@[reducible]
def Valid (p : Piece) : Prop := p.oldStart < p.oldStop ∧ p.newStart < p.newStop

/-- 段内精确有理数插值；调用方负责提供 `Valid`。 -/
def eval (p : Piece) (x : Coord) : Coord :=
  p.newStart + (x - p.oldStart) * (p.newStop - p.newStart) / (p.oldStop - p.oldStart)

/-- 在严格单段上把新坐标反解回旧坐标，用于复合时求交集原像。 -/
def evalInverse (p : Piece) (y : Coord) : Coord :=
  p.oldStart + (y - p.newStart) * (p.oldStop - p.oldStart) / (p.newStop - p.newStart)

end Piece

namespace Warp

/-- 合法性的递归布尔核；外层 `Valid` 用 `= true` 暴露为可证明的命题。 -/
def validPieces : List Piece → Bool
  | [] => true
  | [p] => decide p.Valid
  | p :: q :: rest =>
      decide (
        p.Valid ∧
        p.oldStart ≤ q.oldStart ∧
        p.oldStop ≤ q.oldStart ∧
        p.newStop ≤ q.newStart) &&
      validPieces (q :: rest)

/--
合法 Warp：恒等映射合法；分段映射要求每段严格递增，旧定义域按 `oldStart`
排序且不重叠，新像单调且不重叠。相邻段共享端点由 `≤` 明确允许。
-/
@[reducible]
def Valid : Warp → Prop
  | .identity => True
  | .pieces ps => validPieces ps = true

/-- 任意 Warp 的合法性都可执行判定，包括不展开的命名值。 -/
instance (warp : Warp) : Decidable (Warp.Valid warp) :=
  match warp with
  | .identity => isTrue trivial
  | .pieces ps => inferInstanceAs (Decidable (validPieces ps = true))

def insertPiece (p : Piece) : List Piece → List Piece
  | [] => [p]
  | q :: qs => if p.oldStart < q.oldStart then p :: q :: qs else q :: insertPiece p qs

/-- 稳定的旧定义域起点排序；相同起点保持输入顺序。 -/
def sortPieces (pieces : List Piece) : List Piece :=
  pieces.foldl (fun acc p => insertPiece p acc) []

def evalPieces : List Piece → Coord → Option Coord
  | [], _ => none
  | p :: ps, x =>
      if p.oldStart ≤ x ∧ x ≤ p.oldStop then some (p.eval x) else evalPieces ps x

/-- 点传输。共享端点由第一段获胜，未覆盖区域为 `none`。 -/
def evalAt (warp : Warp) (x : Coord) : Option Coord :=
  match warp with
  | .identity => some x
  | .pieces ps => evalPieces ps x

/--
偏复合：`compose outer inner` 先走 `inner`，再走 `outer`。
仅保留长度非零的定义域交集，因此孤立相切点会被丢弃。
-/
def compose (outer inner : Warp) : Warp :=
  match outer, inner with
  | .identity, _ => inner
  | _, .identity => outer
  | .pieces outerPieces, .pieces innerPieces =>
      let composed := innerPieces.flatMap fun innerPiece =>
        outerPieces.foldl (fun acc outerPiece =>
          let lo := max innerPiece.newStart outerPiece.oldStart
          let hi := min innerPiece.newStop outerPiece.oldStop
          if lo < hi then
            acc ++ [{
              oldStart := innerPiece.evalInverse lo
              oldStop := innerPiece.evalInverse hi
              newStart := outerPiece.eval lo
              newStop := outerPiece.eval hi
            }]
          else
            acc) []
      .pieces (sortPieces composed)

/-- 形式逆：交换新旧坐标；原像之外的点仍未定义。 -/
def invert : Warp → Warp
  | .identity => .identity
  | .pieces ps => .pieces (sortPieces (ps.map fun p => {
      oldStart := p.newStart
      oldStop := p.newStop
      newStart := p.oldStart
      newStop := p.oldStop
    }))

def castSegments : List ((Coord × Coord) × (Coord × Coord)) →
    Except AssemblyError (List Piece)
  | [] => .ok []
  | ((oldStart, oldStop), (newStart, newStop)) :: rest =>
      if oldStart < oldStop ∧ newStart < newStop then
        match castSegments rest with
        | .error e => .error e
        | .ok ps => .ok ({ oldStart, oldStop, newStart, newStop } :: ps)
      else
        .error .invalidSegment

def checkLayout : List Piece → Except AssemblyError Unit
  | [] => .ok ()
  | [_] => .ok ()
  | p :: q :: rest =>
      if q.oldStart < p.oldStop then
        .error .segmentsOverlap
      else if q.newStart < p.newStop then
        .error .nonMonotone
      else
        checkLayout (q :: rest)

/-- 从旧/新区间段装配 Warp，并校验定义域不重叠及像单调。 -/
def fromSegments (segments : List ((Coord × Coord) × (Coord × Coord))) :
    Except AssemblyError Warp :=
  match castSegments segments with
  | .error e => .error e
  | .ok ps =>
      let sorted := sortPieces ps
      match checkLayout sorted with
      | .error e => .error e
      | .ok () => .ok (.pieces sorted)

private def AllValid (pieces : List Piece) : Prop :=
  ∀ p ∈ pieces, p.Valid

private theorem mem_insertPiece {p r : Piece} : ∀ {ps : List Piece},
    r ∈ insertPiece p ps → r = p ∨ r ∈ ps
  | [], h => by simpa [insertPiece] using h
  | q :: qs, h => by
      by_cases hp : p.oldStart < q.oldStart
      · simpa [insertPiece, hp] using h
      · rw [insertPiece, ite_eq_right hp] at h
        simp only [List.mem_cons] at h
        cases h with
        | inl hr => exact Or.inr (List.mem_cons.mpr (Or.inl hr))
        | inr hr =>
            cases mem_insertPiece hr with
            | inl hrp => exact Or.inl hrp
            | inr hrqs => exact Or.inr (List.mem_cons.mpr (Or.inr hrqs))

private theorem pairwise_insertPiece (p : Piece) : ∀ {ps : List Piece},
    ps.Pairwise (fun p q => p.oldStart ≤ q.oldStart) →
    (insertPiece p ps).Pairwise (fun p q => p.oldStart ≤ q.oldStart)
  | [], _ => by simp [insertPiece]
  | q :: qs, h => by
      cases h with
      | cons hhead htail =>
          by_cases hp : p.oldStart < q.oldStart
          · rw [insertPiece, ite_eq_left hp]
            apply List.Pairwise.cons
            · intro r hr
              simp only [List.mem_cons] at hr
              cases hr with
              | inl hrq =>
                  subst r
                  exact Rat.le_of_lt hp
              | inr hrqs =>
                  exact Rat.le_trans (Rat.le_of_lt hp) (hhead r hrqs)
            · exact List.Pairwise.cons hhead htail
          · rw [insertPiece, ite_eq_right hp]
            apply List.Pairwise.cons
            · intro r hr
              cases mem_insertPiece hr with
              | inl hrp =>
                  subst r
                  exact Rat.not_lt.mp hp
              | inr hrqs => exact hhead r hrqs
            · exact pairwise_insertPiece p htail

private theorem foldl_insert_invariants : ∀ (pieces acc : List Piece),
    AllValid pieces → AllValid acc →
    acc.Pairwise (fun p q => p.oldStart ≤ q.oldStart) →
    AllValid (pieces.foldl (fun acc p => insertPiece p acc) acc) ∧
      (pieces.foldl (fun acc p => insertPiece p acc) acc).Pairwise
        (fun p q => p.oldStart ≤ q.oldStart)
  | [], _, _, hacc, hsorted => ⟨hacc, hsorted⟩
  | p :: ps, acc, hp, hacc, hsorted =>
      foldl_insert_invariants ps (insertPiece p acc)
        (fun r hr => hp r (by simp only [List.mem_cons]; exact Or.inr hr))
        (fun r hr => by
          cases mem_insertPiece hr with
          | inl hrp =>
              subst r
              exact hp p (by simp)
          | inr hracc => exact hacc r hracc)
        (pairwise_insertPiece p hsorted)

private theorem sortPieces_invariants {pieces : List Piece} (h : AllValid pieces) :
    AllValid (sortPieces pieces) ∧
      (sortPieces pieces).Pairwise (fun p q => p.oldStart ≤ q.oldStart) := by
  exact foldl_insert_invariants pieces [] h (by intro p hp; simp at hp) .nil

private theorem castSegments_allValid : ∀ {segments ps},
    castSegments segments = .ok ps → AllValid ps
  | [], _, h => by
      cases h
      intro p hp
      simp at hp
  | ((oldStart, oldStop), (newStart, newStop)) :: rest, _, h => by
      by_cases hv : oldStart < oldStop ∧ newStart < newStop
      · simp only [castSegments, ite_eq_left hv] at h
        cases hrest : castSegments rest with
        | error e =>
            rw [hrest] at h
            cases h
        | ok qs =>
            rw [hrest] at h
            cases h
            intro p hp
            simp only [List.mem_cons] at hp
            cases hp with
            | inl hpp =>
                subst p
                exact hv
            | inr hpqs => exact castSegments_allValid hrest p hpqs
      · simp [castSegments, hv] at h

private theorem validPieces_of_checked : ∀ (pieces : List Piece),
    AllValid pieces → pieces.Pairwise (fun p q => p.oldStart ≤ q.oldStart) →
    checkLayout pieces = .ok () → validPieces pieces = true
  | [], _, _, _ => rfl
  | [p], hvalid, _, _ => by
      have hp : p.Valid := hvalid p (by simp)
      simp [validPieces, hp]
  | p :: q :: rest, hvalid, hsorted, hchecked => by
      cases hsorted with
      | cons hhead htail =>
          by_cases hold : q.oldStart < p.oldStop
          · simp [checkLayout, hold] at hchecked
          · by_cases hnew : q.newStart < p.newStop
            · simp [checkLayout, hold, hnew] at hchecked
            · have hp : p.Valid := hvalid p (by simp)
              have hpq : p.oldStart ≤ q.oldStart := hhead q (by simp)
              have hvalidTail : AllValid (q :: rest) := by
                intro r hr
                exact hvalid r (List.mem_cons.mpr (Or.inr hr))
              have hcheckedTail : checkLayout (q :: rest) = .ok () := by
                simpa [checkLayout, hold, hnew] using hchecked
              have hrec := validPieces_of_checked (q :: rest) hvalidTail htail hcheckedTail
              have hold' : p.oldStop ≤ q.oldStart := Rat.not_lt.mp hold
              have hnew' : p.newStop ≤ q.newStart := Rat.not_lt.mp hnew
              simp [validPieces, hp, hpq, hold', hnew', hrec]

/-- 成功装配的 Warp 满足完整合法性谓词。 -/
theorem fromSegments_valid
    {segments : List ((Coord × Coord) × (Coord × Coord))} {warp : Warp}
    (h : fromSegments segments = .ok warp) : warp.Valid := by
  unfold fromSegments at h
  cases hcast : castSegments segments with
  | error e => simp [hcast] at h
  | ok ps =>
      simp only [hcast] at h
      cases hlayout : checkLayout (sortPieces ps) with
      | error e => simp [hlayout] at h
      | ok u =>
          cases u
          simp only [hlayout] at h
          cases h
          have hs := sortPieces_invariants (castSegments_allValid hcast)
          exact validPieces_of_checked (sortPieces ps) hs.1 hs.2 hlayout

def fromSpan (oldSpan newSpan : Interval) : Except AssemblyError Warp :=
  fromSegments [(oldSpan, newSpan)]

structure Fragment where
  lo : Coord
  hi : Coord
  piece : Piece
  deriving Repr, DecidableEq

def fragments (pieces : List Piece) (start stop : Coord) : List Fragment :=
  pieces.filterMap fun p =>
    let lo := max p.oldStart start
    let hi := min p.oldStop stop
    if lo ≤ hi ∧ (start = stop ∨ lo < hi) then some { lo, hi, piece := p } else none

def gaps (fragments : List Fragment) (start stop : Coord) : List Interval :=
  let step (state : List Interval × Coord) (fragment : Fragment) :=
    let (acc, cursor) := state
    let acc := if cursor < fragment.lo then acc ++ [(cursor, fragment.lo)] else acc
    (acc, max cursor fragment.hi)
  let (acc, cursor) := fragments.foldl step ([], start)
  if cursor < stop then acc ++ [(cursor, stop)] else acc

def lastFragment (fallback : Fragment) : List Fragment → Fragment
  | [] => fallback
  | fragment :: rest => lastFragment fragment rest

/--
区间传输：完整覆盖、部分覆盖和完全丢失分别为 `ok`、`clip`、`undefined`。
非点区间在跳跃边界的起点使用提供正长度覆盖的后一段；点区间沿用 `at` 的首段规则。
-/
def mapInterval (warp : Warp) (start stop : Coord) : Except IntervalError Coverage :=
  if stop < start then
    .error .invalidInterval
  else
    match warp with
    | .identity => .ok (.ok (start, stop))
    | .pieces ps =>
        let fs := fragments ps start stop
        match fs with
        | [] => .ok .undefined
        | first :: rest =>
            let lost := gaps fs start stop
            if lost.isEmpty then
              let last := if start = stop then first else lastFragment first rest
              .ok (.ok (first.piece.eval start, last.piece.eval stop))
            else
              let covered := fs.map fun fragment =>
                (fragment.piece.eval fragment.lo, fragment.piece.eval fragment.hi)
              .ok (.clip covered lost)

end Warp
end NeumeCore
