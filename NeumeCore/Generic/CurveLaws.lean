import NeumeCore.Generic.Curve

/-! 曲线基本操作、稳定排序成员保持、合并错误传播与容差边界的定理。 -/

set_option autoImplicit false

namespace NeumeCore.Generic.Curve

variable {Key Value Value₂ Err : Type}

theorem keys_mapValue (f : Value → Value₂) (c : Curve Key Value) :
    keys (mapValue f c) = keys c := by
  simp [keys, mapValue, List.map_map, Function.comp_def]

theorem keys_empty : keys (empty : Curve Key Value) = [] := by
  rfl

theorem validateKeys_nil (valid : Key → Except Err Unit) :
    validateKeys valid (empty : Curve Key Value) = .ok () := by
  rfl

theorem validatePoints_ok_iff (valid : Key → Except Err Unit) (ps : List (Key × Value)) :
    validatePoints valid ps = .ok () ↔ ∀ p ∈ ps, valid p.1 = .ok () := by
  induction ps with
  | nil => simp [validatePoints]
  | cons p rest ih =>
      simp only [validatePoints]
      generalize hr : valid p.1 = r
      cases r with
      | error e => simp [hr]
      | ok u => cases u; simp [hr, ih]

theorem validateKeys_ok_iff (valid : Key → Except Err Unit) (c : Curve Key Value) :
    validateKeys valid c = .ok () ↔ ∀ p ∈ c.points, valid p.1 = .ok () :=
  validatePoints_ok_iff valid c.points

theorem length_insertSortedBy (le : Key → Key → Bool) (p : Key × Value)
    (ps : List (Key × Value)) :
    (insertSortedBy le p ps).length = ps.length + 1 := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
      simp only [insertSortedBy]
      split
      · simp
      · simp [ih, Nat.add_assoc]

theorem length_sortByKey (le : Key → Key → Bool) (ps : List (Key × Value)) :
    (sortByKey le ps).length = ps.length := by
  simp only [sortByKey]
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [ih, length_insertSortedBy]

theorem mem_insertSortedBy (le : Key → Key → Bool) (p q : Key × Value)
    (ps : List (Key × Value)) :
    q ∈ insertSortedBy le p ps ↔ q = p ∨ q ∈ ps := by
  induction ps with
  | nil => simp [insertSortedBy]
  | cons hd rest ih =>
      simp only [insertSortedBy]
      split <;> simp [ih, or_left_comm]

theorem mem_sortByKey (le : Key → Key → Bool) (q : Key × Value)
    (ps : List (Key × Value)) :
    q ∈ sortByKey le ps ↔ q ∈ ps := by
  induction ps with
  | nil => simp [sortByKey]
  | cons p rest ih =>
      change q ∈ insertSortedBy le p (sortByKey le rest) ↔ q ∈ p :: rest
      rw [mem_insertSortedBy, ih]
      simp

theorem mem_keys_sortByKey [DecidableEq Key] (le : Key → Key → Bool)
    (k : Key) (ps : List (Key × Value)) :
    k ∈ keys { points := sortByKey le ps } ↔ k ∈ keys { points := ps } := by
  simp only [keys, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (mem_sortByKey le p ps).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (mem_sortByKey le p ps).mpr hp, rfl⟩

theorem mergeWith_empty_source [DecidableEq Key] (le : Key → Key → Bool)
    (combine : Key → Value → Value → Except Err Value) (target : Curve Key Value) :
    mergeWith le combine target empty = .ok { points := sortByKey le target.points } := by
  simp [mergeWith, empty, Except.map]

theorem mergeWith_error [DecidableEq Key] (le : Key → Key → Bool)
    (combine : Key → Value → Value → Except Err Value)
    (target : Curve Key Value) (k : Key) (tv sv : Value) (err : Err)
    (hlookup : lookupEntry k target.points = some tv)
    (hconflict : combine k tv sv = .error err) :
    mergeWith le combine target { points := [(k, sv)] } = .error err := by
  simp [mergeWith, mergeStep, Except.bind, Except.map, hlookup, hconflict]

theorem mergeWith_singleton_error [DecidableEq Key] (le : Key → Key → Bool)
    (combine : Key → Value → Value → Except Err Value)
    (target : Curve Key Value) (k : Key) (tv sv : Value) (err : Err)
    (hlookup : lookupEntry k target.points = some tv)
    (hconflict : combine k tv sv = .error err) :
    mergeWith le combine target { points := [(k, sv)] } = .error err :=
  mergeWith_error le combine target k tv sv err hlookup hconflict

theorem mergeWith_preserves_target_on_keep [DecidableEq Key] (le : Key → Key → Bool)
    (combine : Key → Value → Value → Except Err Value)
    (k : Key) (tv sv : Value) (hkeep : combine k tv sv = .ok tv) :
    mergeWith le combine { points := [(k, tv)] } { points := [(k, sv)] } =
      .ok { points := [(k, tv)] } := by
  simp [mergeWith, mergeStep, Except.bind, Except.map, lookupEntry, replaceEntry,
    sortByKey, insertSortedBy, hkeep]

theorem mergeWith_new_key [DecidableEq Key] (le : Key → Key → Bool)
    (combine : Key → Value → Value → Except Err Value)
    (k k' : Key) (tv sv : Value) (hne : k' ≠ k) :
    mergeWith le combine { points := [(k', tv)] } { points := [(k, sv)] } =
      .ok { points := sortByKey le [(k', tv), (k, sv)] } := by
  simp [mergeWith, mergeStep, Except.bind, Except.map, lookupEntry, hne]

theorem coordAccepts_iff (tolerance targetVal sourceVal : Coord) :
    coordAccepts tolerance targetVal sourceVal = true ↔
      targetVal - tolerance ≤ sourceVal ∧ sourceVal ≤ targetVal + tolerance := by
  simp [coordAccepts]

theorem coordAccepts_center (tolerance targetVal : Coord) (ht : 0 ≤ tolerance) :
    coordAccepts tolerance targetVal targetVal = true := by
  rw [coordAccepts_iff]
  constructor <;> grind

theorem coordAccepts_lower_boundary (tolerance targetVal : Coord) (ht : 0 ≤ tolerance) :
    coordAccepts tolerance targetVal (targetVal - tolerance) = true := by
  rw [coordAccepts_iff]
  constructor <;> grind

theorem coordAccepts_upper_boundary (tolerance targetVal : Coord) (ht : 0 ≤ tolerance) :
    coordAccepts tolerance targetVal (targetVal + tolerance) = true := by
  rw [coordAccepts_iff]
  constructor <;> grind

theorem coordAccepts_outside_rejects (tolerance targetVal sourceVal : Coord)
    (h : sourceVal < targetVal - tolerance ∨ targetVal + tolerance < sourceVal) :
    coordAccepts tolerance targetVal sourceVal = false := by
  simp [coordAccepts]
  grind

end NeumeCore.Generic.Curve
