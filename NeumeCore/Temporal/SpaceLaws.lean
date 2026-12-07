import NeumeCore.Temporal.Space
import NeumeCore.Temporal.Transport

set_option autoImplicit false

namespace NeumeCore

/-- 单个操作的结构性良构条件：保证日志中不出现空 `split` / 平凡 `merge` / 倒置 `retime`。 -/
def Op.WellFormed {Id : Type} : Op Id → Prop
  | .split _ children => 2 ≤ children.length
  | .merge ids _ => 2 ≤ ids.length
  | .retime _ oldSpan newSpan => oldSpan.1 < oldSpan.2 ∧ newSpan.1 < newSpan.2
  | _ => True

/-- 线性身份空间的完整状态与日志不变量。 -/
structure Space.Valid {Id : Type} [DecidableEq Id] (space : Space Id) : Prop where
  idsNodup : space.ids.Nodup
  seenNodup : space.seen.Nodup
  idsSubSeen : ∀ id ∈ space.ids, id ∈ space.seen
  baseLeVersion : space.baseVersion ≤ space.version
  logVersions : space.log.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1)
  logBounds : ∀ e ∈ space.log, space.baseVersion < e.1 ∧ e.1 ≤ space.version
  logWellFormed : ∀ e ∈ space.log, e.2 ≠ [] ∧ ∀ op ∈ e.2, Op.WellFormed op

namespace Space

/-! ## 列表与 `Nodup` 基础引理 -/

private theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact False.elim (h rfl)

private theorem listMember_iff {Id : Type} [DecidableEq Id] (xs : List Id) (id : Id) :
    listMember xs id = true ↔ id ∈ xs := by
  induction xs with
  | nil => simp [listMember]
  | cons x xs ih =>
      simp only [listMember, List.mem_cons]
      by_cases hx : x = id
      · subst x; simp
      · have hne : id ≠ x := Ne.symm hx
        simp [hx, hne, ih]

private theorem noDuplicates_iff_nodup {Id : Type} [DecidableEq Id] (xs : List Id) :
    noDuplicates xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [noDuplicates]
  | cons x xs ih =>
      simp only [noDuplicates, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨?_, ih.mp h2⟩
        intro hx
        have := (listMember_iff xs x).mpr hx
        rw [this] at h1
        cases h1
      · intro ⟨h1, h2⟩
        refine ⟨?_, ih.mpr h2⟩
        exact bool_eq_false_of_ne_true (fun hm => h1 ((listMember_iff xs x).mp hm))

private theorem findSeen_none_iff {Id : Type} [DecidableEq Id] (seen : List Id) :
    ∀ (xs : List Id), findSeen seen xs = none ↔ ∀ x ∈ xs, ¬ x ∈ seen
  | [] => by simp [findSeen]
  | x :: xs => by
      simp only [findSeen, List.mem_cons]
      by_cases hm : listMember seen x = true
      · have hx : x ∈ seen := (listMember_iff seen x).mp hm
        simp [hm, hx]
      · have hmf : listMember seen x = false := bool_eq_false_of_ne_true hm
        have hnx : ¬ x ∈ seen := fun h => hm ((listMember_iff seen x).mpr h)
        have ih := findSeen_none_iff seen xs
        simp [hmf, hnx, ih]

private theorem mem_deleteFirst_imp {Id : Type} [DecidableEq Id] (a : Id) :
    ∀ {xs : List Id} {x : Id}, x ∈ deleteFirst a xs → x ∈ xs
  | [], _, h => by simp [deleteFirst] at h
  | y :: ys, x, h => by
      simp only [deleteFirst] at h
      by_cases hy : y = a
      · simp only [hy, ↓reduceIte] at h
        exact List.mem_cons.mpr (Or.inr h)
      · simp only [hy, ↓reduceIte, List.mem_cons] at h
        cases h with
        | inl hxy => exact List.mem_cons.mpr (Or.inl hxy)
        | inr hys => exact List.mem_cons.mpr (Or.inr (mem_deleteFirst_imp a hys))

private theorem deleteFirst_nodup {Id : Type} [DecidableEq Id] (a : Id) :
    ∀ {xs : List Id}, xs.Nodup → (deleteFirst a xs).Nodup
  | [], h => h
  | y :: ys, h => by
      rw [List.nodup_cons] at h
      simp only [deleteFirst]
      by_cases hy : y = a
      · simp [hy, h.2]
      · simp only [hy, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => h.1 (mem_deleteFirst_imp a hm), deleteFirst_nodup a h.2⟩

private theorem deleteFirst_not_mem {Id : Type} [DecidableEq Id] (a : Id) :
    ∀ {xs : List Id}, xs.Nodup → ¬ a ∈ deleteFirst a xs
  | [], _ => by simp [deleteFirst]
  | y :: ys, h => by
      rw [List.nodup_cons] at h
      simp only [deleteFirst]
      by_cases hy : y = a
      · subst y
        simpa using h.1
      · simp only [hy, ↓reduceIte, List.mem_cons]
        intro hm
        cases hm with
        | inl hay => exact hy hay.symm
        | inr hys => exact deleteFirst_not_mem a h.2 hys

private theorem mem_deleteAll_imp {Id : Type} [DecidableEq Id] :
    ∀ (dels xs : List Id) {x : Id}, x ∈ deleteAll xs dels → x ∈ xs
  | [], xs, _, h => by simpa [deleteAll] using h
  | d :: ds, xs, x, h => by
      simp only [deleteAll] at h
      exact mem_deleteFirst_imp d (mem_deleteAll_imp ds (deleteFirst d xs) h)

private theorem deleteAll_nodup {Id : Type} [DecidableEq Id] :
    ∀ (dels xs : List Id), xs.Nodup → (deleteAll xs dels).Nodup
  | [], xs, h => by simpa [deleteAll] using h
  | d :: ds, xs, h => by
      simp only [deleteAll]
      exact deleteAll_nodup ds (deleteFirst d xs) (deleteFirst_nodup d h)

private theorem mem_insertAfter_some {Id : Type} [DecidableEq Id] (anchor id : Id) :
    ∀ (xs : List Id) {x : Id},
    x ∈ insertAfter xs (some anchor) id → x = id ∨ x ∈ xs
  | [], x, h => by simp [insertAfter] at h
  | y :: ys, x, h => by
      simp only [insertAfter, List.flatMap_cons, List.mem_append] at h
      cases h with
      | inl hy =>
          by_cases hya : y = anchor
          · simp only [hya, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hy
            cases hy with
            | inl hxy => exact Or.inr (by simp [hxy, hya])
            | inr hxi => exact Or.inl hxi
          · simp only [hya, ↓reduceIte, List.mem_singleton] at hy
            exact Or.inr (by simp [hy])
      | inr hys =>
          cases mem_insertAfter_some anchor id ys hys with
          | inl hxi => exact Or.inl hxi
          | inr hxys => exact Or.inr (List.mem_cons.mpr (Or.inr hxys))

private theorem insertAfter_eq_of_not_mem {Id : Type} [DecidableEq Id] (anchor id : Id) :
    ∀ (xs : List Id), ¬ anchor ∈ xs → insertAfter xs (some anchor) id = xs
  | [], _ => rfl
  | y :: ys, hNot => by
      simp only [List.mem_cons, not_or] at hNot
      have hne : y ≠ anchor := fun h => hNot.1 h.symm
      have ih := insertAfter_eq_of_not_mem anchor id ys hNot.2
      simp only [insertAfter, List.flatMap_cons, hne, ↓reduceIte, List.singleton_append]
      exact congrArg (y :: ·) (by simpa [insertAfter] using ih)

private theorem insertAfter_some_nodup {Id : Type} [DecidableEq Id] (anchor id : Id) :
    ∀ (xs : List Id), xs.Nodup → ¬ id ∈ xs → (insertAfter xs (some anchor) id).Nodup
  | [], _, _ => by simp [insertAfter]
  | y :: ys, hNodup, hNotMem => by
      rw [List.nodup_cons] at hNodup
      simp only [List.mem_cons, not_or] at hNotMem
      have ih := insertAfter_some_nodup anchor id ys hNodup.2 hNotMem.2
      simp only [insertAfter, List.flatMap_cons]
      by_cases hya : y = anchor
      · have hnotAnchor : ¬ anchor ∈ ys := by rw [← hya]; exact hNodup.1
        have hTailEq : List.flatMap (fun x => if x = anchor then [x, id] else [x]) ys = ys :=
          insertAfter_eq_of_not_mem anchor id ys hnotAnchor
        simp only [hya, ↓reduceIte, List.cons_append, hTailEq]
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, hNotMem.2, hNodup.2⟩
        intro hmem
        simp only [List.mem_cons] at hmem
        cases hmem with
        | inl hai =>
            have : y = id := hya.trans hai
            exact hNotMem.1 this.symm
        | inr hys => exact hnotAnchor hys
      · simp only [hya, ↓reduceIte, List.singleton_append, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hmem
        cases mem_insertAfter_some anchor id ys hmem with
        | inl hyi => exact hNotMem.1 hyi.symm
        | inr hys => exact hNodup.1 hys

private theorem mem_split_flatMap {Id : Type} [DecidableEq Id] (id : Id) (children : List Id) :
    ∀ (xs : List Id) {x : Id},
    x ∈ (xs.flatMap fun y => if y = id then children else [y]) →
    x ∈ children ∨ x ∈ xs
  | [], x, h => by simp at h
  | y :: ys, x, h => by
      simp only [List.flatMap_cons, List.mem_append] at h
      cases h with
      | inl hy =>
          by_cases hyid : y = id
          · simp only [hyid, ↓reduceIte] at hy
            exact Or.inl hy
          · simp only [hyid, ↓reduceIte, List.mem_singleton] at hy
            exact Or.inr (by simp [hy])
      | inr hys =>
          cases mem_split_flatMap id children ys hys with
          | inl hxc => exact Or.inl hxc
          | inr hxys => exact Or.inr (List.mem_cons.mpr (Or.inr hxys))

private theorem split_flatMap_nodup {Id : Type} [DecidableEq Id] (seen : List Id)
    (id : Id) (children : List Id)
    (hcNodup : children.Nodup) (hcHead : children.head? = some id)
    (hRestDisj : ∀ c ∈ children.drop 1, ¬ c ∈ seen) :
    ∀ (xs : List Id), xs.Nodup → (∀ x ∈ xs, x ∈ seen) →
    (xs.flatMap fun y => if y = id then children else [y]).Nodup
  | [], _, _ => by simp
  | y :: ys, hNodup, hSub => by
      rw [List.nodup_cons] at hNodup
      have hSubTail : ∀ x ∈ ys, x ∈ seen := fun x hx => hSub x (by simp [hx])
      have ih := split_flatMap_nodup seen id children hcNodup hcHead hRestDisj ys hNodup.2 hSubTail
      simp only [List.flatMap_cons]
      by_cases hyid : y = id
      · subst y
        rw [ite_eq_left rfl]
        rw [List.nodup_append]
        refine ⟨hcNodup, ih, ?_⟩
        intro a ha b hb hEq
        subst b
        have hYsNoId : ¬ id ∈ ys := hNodup.1
        have haRest : a = id ∨ a ∈ children.drop 1 := by
          cases children with
          | nil => simp at hcHead
          | cons c cs =>
              simp only [List.head?_cons, Option.some.injEq] at hcHead
              subst c
              simpa [List.drop_succ_cons] using ha
        cases haRest with
        | inl haid =>
            subst a
            have hNoIdInYs : ¬ id ∈ (ys.flatMap fun y => if y = id then children else [y]) := by
              clear ha hb ih hNodup hcNodup hSub hSubTail
              induction ys with
              | nil => simp
              | cons z zs ihz =>
                  simp only [List.flatMap_cons, List.mem_append]
                  intro hcon
                  have hne : z ≠ id := fun hz => hYsNoId (by simp [hz])
                  cases hcon with
                  | inl hz =>
                      simp only [hne, ↓reduceIte, List.mem_singleton] at hz
                      exact hne hz.symm
                  | inr hzs =>
                      exact ihz (fun h => hYsNoId (by simp [h])) hzs
            exact hNoIdInYs hb
        | inr haDrop =>
            rcases mem_split_flatMap id children ys hb with haC | hys
            · have hIdInYs : id ∈ ys := by
                have hSubYs : ∀ x ∈ ys, x ∈ seen := fun x hx => hSub x (by simp [hx])
                clear ha hNodup hcNodup hSub hSubTail ih
                induction ys with
                | nil => simp at hb
                | cons z zs ihz =>
                    simp only [List.flatMap_cons, List.mem_append] at hb
                    by_cases hzd : z = id
                    · simp [hzd]
                    · simp only [hzd, ↓reduceIte, List.mem_singleton] at hb
                      cases hb with
                      | inl hza => exact False.elim (hRestDisj a haDrop (hza ▸ hSubYs z (by simp)))
                      | inr hzs =>
                          exact List.mem_cons.mpr (Or.inr (ihz hzs
                            (fun h => hYsNoId (by simp [h]))
                            (fun w hw => hSubYs w (by simp [hw]))))
              exact hYsNoId hIdInYs
            · exact hRestDisj a haDrop (hSub a (by simp [hys]))
      · simp only [hyid, ↓reduceIte, List.singleton_append, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hmem
        cases mem_split_flatMap id children ys hmem with
        | inl hyc =>
            have hyRest : y ∈ children.drop 1 := by
              cases children with
              | nil => simp at hcHead
              | cons c cs =>
                  simp only [List.head?_cons, Option.some.injEq] at hcHead
                  subst c
                  simp only [List.mem_cons] at hyc
                  cases hyc with
                  | inl h => exact False.elim (hyid h)
                  | inr h => simpa [List.drop_succ_cons] using h
            exact hRestDisj y hyRest (hSub y (by simp))
        | inr hyys => exact hNodup.1 hyys

/-! ## `Space.Valid` 保持定理与墓碑单调性 -/

/-- 从合法创世 ID 列表构造的空间满足 `Space.Valid`。 -/
theorem new_valid {Id : Type} [DecidableEq Id] {ids : List Id} {space : Space Id}
    (h : Space.new ids = .ok space) : space.Valid := by
  simp only [Space.new] at h
  by_cases hnd : noDuplicates ids = true
  · simp only [hnd, ↓reduceIte, Except.ok.injEq] at h
    subst space
    have hNodup : ids.Nodup := (noDuplicates_iff_nodup ids).mp hnd
    exact {
      idsNodup := hNodup
      seenNodup := hNodup
      idsSubSeen := fun _ hx => hx
      baseLeVersion := Nat.le_refl 0
      logVersions := .nil
      logBounds := fun _ hm => by simp at hm
      logWellFormed := fun _ hm => by simp at hm
    }
  · have hndf : noDuplicates ids = false := bool_eq_false_of_ne_true hnd
    simp [hndf] at h

/-- 单个成功操作保持状态集合不变量，且单调扩展 `seen` 墓碑集合并保证操作良构。 -/
theorem applyOne_invariants {Id : Type} [DecidableEq Id]
    {ids seen ids' seen' : List Id} {op : Op Id}
    (hIdsNodup : ids.Nodup) (hSeenNodup : seen.Nodup) (hSub : ∀ id ∈ ids, id ∈ seen)
    (h : applyOne ids seen op = .ok (ids', seen')) :
    ids'.Nodup ∧ seen'.Nodup ∧ (∀ id ∈ ids', id ∈ seen') ∧
      (∀ id ∈ seen, id ∈ seen') ∧ Op.WellFormed op := by
  cases op with
  | insert id afterId =>
      simp only [applyOne] at h
      by_cases hseen : listMember seen id = true
      · simp only [hseen, ↓reduceIte] at h
        split at h <;> cases h
      · have hseenF : listMember seen id = false := bool_eq_false_of_ne_true hseen
        have hNotSeen : ¬ id ∈ seen := fun hm => hseen ((listMember_iff seen id).mpr hm)
        have hNotIds : ¬ id ∈ ids := fun hm => hNotSeen (hSub id hm)
        simp only [hseenF, Bool.false_eq_true, ↓reduceIte] at h
        have hSeen'Nodup : (seen ++ [id]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hSeenNodup, List.nodup_cons.mpr ⟨by simp, .nil⟩, fun a ha b hb hab => ?_⟩
          simp at hb; subst b; subst a; exact hNotSeen ha
        cases afterId with
        | none =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h1, h2⟩
            subst ids'; subst seen'
            refine ⟨List.nodup_cons.mpr ⟨hNotIds, hIdsNodup⟩, hSeen'Nodup, ?_, ?_, trivial⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl hxi => subst x; simp
              | inr hxids => exact List.mem_append.mpr (Or.inl (hSub x hxids))
            · intro x hx; exact List.mem_append.mpr (Or.inl hx)
        | some anchor =>
            by_cases hanc : listMember ids anchor = true
            · simp only [hanc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨h1, h2⟩
              subst ids'; subst seen'
              refine ⟨insertAfter_some_nodup anchor id ids hIdsNodup hNotIds, hSeen'Nodup, ?_, ?_, trivial⟩
              · intro x hx
                cases mem_insertAfter_some anchor id ids hx with
                | inl hxi => subst x; simp
                | inr hxids => exact List.mem_append.mpr (Or.inl (hSub x hxids))
              · intro x hx; exact List.mem_append.mpr (Or.inl hx)
            · have hancF : listMember ids anchor = false := bool_eq_false_of_ne_true hanc
              simp [hancF] at h
  | delete id =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · simp only [hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨h1, h2⟩
        subst ids'; subst seen'
        exact ⟨deleteFirst_nodup id hIdsNodup, hSeenNodup,
          fun x hx => hSub x (mem_deleteFirst_imp id hx), fun _ hx => hx, trivial⟩
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h
  | split id children =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · have hmF : (!listMember ids id) = false := by simp [hm]
        simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : children.length < 2
        · simp [hlen] at h
        · have hlenGe : 2 ≤ children.length := Nat.le_of_not_lt hlen
          simp only [hlen, ↓reduceIte] at h
          by_cases hhead : children.head? = some id
          · have hheadF : (children.head? != some id) = false := by simp [hhead]
            simp only [hheadF, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hnd : noDuplicates children = true
            · have hcNodup : children.Nodup := (noDuplicates_iff_nodup children).mp hnd
              have hndF : (!noDuplicates children) = false := by simp [hnd]
              simp only [hndF, Bool.false_eq_true, ↓reduceIte] at h
              cases hfs : findSeen seen children.tail with
              | some reused =>
                  have hfs' : findSeen seen (children.drop 1) = some reused := by
                    cases children <;> exact hfs
                  rw [hfs'] at h
                  cases h
              | none =>
                  have hfs' : findSeen seen (children.drop 1) = none := by
                    cases children <;> exact hfs
                  rw [hfs'] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨h1, h2⟩
                  subst ids'; subst seen'
                  have hRestDisj : ∀ c ∈ children.drop 1, ¬ c ∈ seen :=
                    (findSeen_none_iff seen (children.drop 1)).mp hfs'
                  have hDropNodup : (children.drop 1).Nodup := by
                    cases children with
                    | nil => simp at hlenGe
                    | cons c cs => exact (List.nodup_cons.mp hcNodup).2
                  have hSeen'Nodup : (seen ++ children.drop 1).Nodup := by
                    rw [List.nodup_append]
                    exact ⟨hSeenNodup, hDropNodup, fun a ha b hb hab => by
                      subst b; exact hRestDisj a hb ha⟩
                  have hChildrenSub : ∀ c ∈ children, c ∈ seen ++ children.drop 1 := by
                    intro c hc
                    cases children with
                    | nil => simp at hc
                    | cons c0 cs =>
                        simp only [List.head?_cons, Option.some.injEq] at hhead
                        subst c0
                        simp only [List.mem_cons] at hc
                        cases hc with
                        | inl hcid =>
                            subst c
                            exact List.mem_append.mpr (Or.inl (hSub id ((listMember_iff ids id).mp hm)))
                        | inr hcs =>
                            exact List.mem_append.mpr (Or.inr (by simpa [List.drop_succ_cons] using hcs))
                  refine ⟨split_flatMap_nodup seen id children hcNodup hhead hRestDisj ids hIdsNodup hSub,
                    hSeen'Nodup, ?_, ?_, hlenGe⟩
                  · intro x hx
                    cases mem_split_flatMap id children ids hx with
                    | inl hxc => exact hChildrenSub x hxc
                    | inr hxids => exact List.mem_append.mpr (Or.inl (hSub x hxids))
                  · intro x hx; exact List.mem_append.mpr (Or.inl hx)
            · have hndF : noDuplicates children = false := bool_eq_false_of_ne_true hnd
              simp [hndF] at h
          · have hheadT : (children.head? != some id) = true := by
              cases hh : children.head? with
              | none => simp
              | some c =>
                  have hne : c ≠ id := fun heq => hhead (by rw [hh, heq])
                  simp [hne]
            simp [hheadT] at h
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h
  | merge mergeIds into =>
      simp only [applyOne] at h
      by_cases hlen : mergeIds.length < 2
      · simp [hlen] at h
      · have hlenGe : 2 ≤ mergeIds.length := Nat.le_of_not_lt hlen
        simp only [hlen, ↓reduceIte] at h
        by_cases hhd : mergeIds.head? = some into
        · have hhdF : (mergeIds.head? != some into) = false := by simp [hhd]
          simp only [hhdF, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hnd : noDuplicates mergeIds = true
          · have hndF : (!noDuplicates mergeIds) = false := by simp [hnd]
            simp only [hndF, Bool.false_eq_true, ↓reduceIte] at h
            cases hUnk : findUnknown ids mergeIds with
            | some _ => simp [hUnk] at h
            | none =>
                simp only [hUnk] at h
                by_cases hadj : adjacentRun ids mergeIds = true
                · have hadjF : (!adjacentRun ids mergeIds) = false := by simp [hadj]
                  simp only [hadjF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨h1, h2⟩
                  subst ids'; subst seen'
                  exact ⟨deleteAll_nodup (mergeIds.drop 1) ids hIdsNodup, hSeenNodup,
                    fun x hx => hSub x (mem_deleteAll_imp (mergeIds.drop 1) ids hx),
                    fun _ hx => hx, hlenGe⟩
                · have hadjF : adjacentRun ids mergeIds = false := bool_eq_false_of_ne_true hadj
                  simp [hadjF] at h
          · have hndF : noDuplicates mergeIds = false := bool_eq_false_of_ne_true hnd
            simp [hndF] at h
        · have hhdT : (mergeIds.head? != some into) = true := by
            cases hh : mergeIds.head? with
            | none => simp
            | some c =>
                have hne : c ≠ into := fun heq => hhd (by rw [hh, heq])
                simp [hne]
          simp [hhdT] at h
  | move id afterId =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · have hmF : (!listMember ids id) = false := by simp [hm]
        simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hself : afterId = some id
        · simp [hself] at h
        · simp only [hself, ↓reduceIte] at h
          have hDelNodup := deleteFirst_nodup id hIdsNodup
          have hDelNotMem := deleteFirst_not_mem id hIdsNodup
          cases afterId with
          | none =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨h1, h2⟩
              subst ids'; subst seen'
              refine ⟨List.nodup_cons.mpr ⟨hDelNotMem, hDelNodup⟩, hSeenNodup, ?_, fun _ hx => hx, trivial⟩
              intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl hxi => subst x; exact hSub id ((listMember_iff ids id).mp hm)
              | inr hxdel => exact hSub x (mem_deleteFirst_imp id hxdel)
          | some anchor =>
              by_cases hanc : listMember ids anchor = true
              · have hancF : (!listMember ids anchor) = false := by simp [hanc]
                simp only [hancF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨h1, h2⟩
                subst ids'; subst seen'
                refine ⟨insertAfter_some_nodup anchor id (deleteFirst id ids) hDelNodup hDelNotMem,
                  hSeenNodup, ?_, fun _ hx => hx, trivial⟩
                intro x hx
                cases mem_insertAfter_some anchor id (deleteFirst id ids) hx with
                | inl hxi => subst x; exact hSub id ((listMember_iff ids id).mp hm)
                | inr hxdel => exact hSub x (mem_deleteFirst_imp id hxdel)
              · have hancF : listMember ids anchor = false := bool_eq_false_of_ne_true hanc
                simp [hancF] at h
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h
  | retime id oldSpan newSpan =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · have hmF : (!listMember ids id) = false := by simp [hm]
        simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hV1 : validSpan oldSpan = true
        · by_cases hV2 : validSpan newSpan = true
          · have hsp : (!validSpan oldSpan || !validSpan newSpan) = false := by simp [hV1, hV2]
            simp only [hsp, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h1, h2⟩
            subst ids'; subst seen'
            simp only [validSpan, decide_eq_true_eq] at hV1 hV2
            exact ⟨hIdsNodup, hSeenNodup, hSub, fun _ hx => hx, ⟨hV1, hV2⟩⟩
          · have hV2F : validSpan newSpan = false := bool_eq_false_of_ne_true hV2
            simp [hV2F] at h
        · have hV1F : validSpan oldSpan = false := bool_eq_false_of_ne_true hV1
          simp [hV1F] at h
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h

private theorem runOps_invariants {Id : Type} [DecidableEq Id] :
    ∀ {ops : List (Op Id)} {ids seen ids' seen' : List Id},
    ids.Nodup → seen.Nodup → (∀ id ∈ ids, id ∈ seen) →
    runOps ids seen ops = .ok (ids', seen') →
    ids'.Nodup ∧ seen'.Nodup ∧ (∀ id ∈ ids', id ∈ seen') ∧
      (∀ id ∈ seen, id ∈ seen') ∧ (∀ op ∈ ops, Op.WellFormed op)
  | [], ids, seen, ids', seen', hi, hs, hsub, h => by
      simp only [runOps, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
      exact ⟨hi, hs, hsub, fun _ hx => hx, fun _ hm => by simp at hm⟩
  | op :: rest, ids, seen, ids', seen', hi, hs, hsub, h => by
      simp only [runOps] at h
      cases h1 : applyOne ids seen op with
      | error e => simp [h1] at h
      | ok p =>
          rw [h1] at h
          have hstep := applyOne_invariants hi hs hsub h1
          have htail := runOps_invariants hstep.1 hstep.2.1 hstep.2.2.1 h
          refine ⟨htail.1, htail.2.1, htail.2.2.1, fun x hx => htail.2.2.2.1 x (hstep.2.2.2.1 x hx), ?_⟩
          intro q hq
          simp only [List.mem_cons] at hq
          cases hq with
          | inl heq => subst q; exact hstep.2.2.2.2
          | inr hrest => exact htail.2.2.2.2 q hrest

/-- 原子批次操作保持 `Space.Valid` 与 `seen` 墓碑单调性。 -/
theorem applyBatch_valid {Id : Type} [DecidableEq Id] {space space' : Space Id} {ops : List (Op Id)}
    (hV : space.Valid) (h : Space.applyBatch space ops = .ok space') :
    space'.Valid ∧ (∀ id ∈ space.seen, id ∈ space'.seen) ∧
      space.baseVersion = space'.baseVersion ∧ space.version ≤ space'.version := by
  cases ops with
  | nil =>
      simp only [Space.applyBatch, Except.ok.injEq] at h
      subst space'
      exact ⟨hV, fun _ hx => hx, rfl, Nat.le_refl _⟩
  | cons op rest =>
      simp only [Space.applyBatch] at h
      cases hr : runOps space.ids space.seen (op :: rest) with
      | error e => simp [hr] at h
      | ok p =>
          rw [hr] at h
          simp only [Except.ok.injEq] at h
          subst space'
          have hRun := runOps_invariants hV.idsNodup hV.seenNodup hV.idsSubSeen hr
          have hLogV : (space.log ++ [(space.version + 1, op :: rest)]).Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) := by
            rw [List.pairwise_append]
            refine ⟨hV.logVersions, List.pairwise_singleton _ _, ?_⟩
            intro e₁ he₁ e₂ he₂
            simp only [List.mem_singleton] at he₂
            subst e₂
            exact Nat.lt_succ_of_le (hV.logBounds e₁ he₁).2
          have hLogB : ∀ e ∈ space.log ++ [(space.version + 1, op :: rest)],
              space.baseVersion < e.1 ∧ e.1 ≤ space.version + 1 := by
            intro e he
            simp only [List.mem_append, List.mem_singleton] at he
            cases he with
            | inl hlog =>
                have hb := hV.logBounds e hlog
                exact ⟨hb.1, Nat.le_succ_of_le hb.2⟩
            | inr heq =>
                subst e
                exact ⟨Nat.lt_succ_of_le hV.baseLeVersion, Nat.le_refl _⟩
          have hLogWF : ∀ e ∈ space.log ++ [(space.version + 1, op :: rest)],
              e.2 ≠ [] ∧ ∀ q ∈ e.2, Op.WellFormed q := by
            intro e he
            simp only [List.mem_append, List.mem_singleton] at he
            cases he with
            | inl hlog => exact hV.logWellFormed e hlog
            | inr heq =>
                subst e
                exact ⟨by simp, hRun.2.2.2.2⟩
          exact ⟨{
            idsNodup := hRun.1
            seenNodup := hRun.2.1
            idsSubSeen := hRun.2.2.1
            baseLeVersion := Nat.le_succ_of_le hV.baseLeVersion
            logVersions := hLogV
            logBounds := hLogB
            logWellFormed := hLogWF
          }, hRun.2.2.2.1, rfl, Nat.le_succ _⟩

theorem applyOp_valid {Id : Type} [DecidableEq Id] {space space' : Space Id} {op : Op Id}
    (hV : space.Valid) (h : Space.applyOp space op = .ok space') :
    space'.Valid ∧ (∀ id ∈ space.seen, id ∈ space'.seen) := by
  have hB := applyBatch_valid hV (by simpa [Space.applyOp] using h)
  exact ⟨hB.1, hB.2.1⟩

/-- 日志截断保持 `Space.Valid`，且不改变活动 ID、墓碑集和头版本。 -/
theorem truncate_valid {Id : Type} [DecidableEq Id] (space : Space Id) (oldestLive : Version)
    (hV : space.Valid) :
    (Space.truncate space oldestLive).Valid ∧
      (Space.truncate space oldestLive).ids = space.ids ∧
      (Space.truncate space oldestLive).seen = space.seen ∧
      (Space.truncate space oldestLive).version = space.version := by
  simp only [Space.truncate]
  let v := min (max oldestLive space.baseVersion) space.version
  have hvLe : v ≤ space.version := Nat.min_le_right _ _
  have hFilterPair : (space.log.filter fun entry => decide (entry.1 > v)).Pairwise
      (fun e₁ e₂ => e₁.1 < e₂.1) :=
    List.Pairwise.sublist List.filter_sublist hV.logVersions
  exact ⟨{
    idsNodup := hV.idsNodup
    seenNodup := hV.seenNodup
    idsSubSeen := hV.idsSubSeen
    baseLeVersion := hvLe
    logVersions := hFilterPair
    logBounds := fun e he => by
      simp only [List.mem_filter, decide_eq_true_eq] at he
      exact ⟨he.2, (hV.logBounds e he.1).2⟩
    logWellFormed := fun e he => by
      simp only [List.mem_filter, decide_eq_true_eq] at he
      exact hV.logWellFormed e he.1
  }, trivial, trivial, trivial⟩

/-! ## 墓碑不可复活定理：已删除 ID 永不回到活动集合 -/

private theorem applyOne_no_resurrect {Id : Type} [DecidableEq Id]
    {ids seen ids' seen' : List Id} {op : Op Id} {target : Id}
    (hTargetSeen : target ∈ seen) (hTargetNotIds : ¬ target ∈ ids)
    (h : applyOne ids seen op = .ok (ids', seen')) :
    target ∈ seen' ∧ ¬ target ∈ ids' := by
  cases op with
  | insert id afterId =>
      simp only [applyOne] at h
      by_cases hseen : listMember seen id = true
      · simp only [hseen, ↓reduceIte] at h
        split at h <;> cases h
      · have hseenF : listMember seen id = false := bool_eq_false_of_ne_true hseen
        have hne : id ≠ target := fun heq => by
          subst heq
          exact hseen ((listMember_iff seen id).mpr hTargetSeen)
        simp only [hseenF, Bool.false_eq_true, ↓reduceIte] at h
        cases afterId with
        | none =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
            refine ⟨List.mem_append.mpr (Or.inl hTargetSeen), ?_⟩
            intro hm
            simp only [List.mem_cons] at hm
            cases hm with
            | inl h => exact hne h.symm
            | inr h => exact hTargetNotIds h
        | some anchor =>
            by_cases hanc : listMember ids anchor = true
            · simp only [hanc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
              refine ⟨List.mem_append.mpr (Or.inl hTargetSeen), ?_⟩
              intro hm
              cases mem_insertAfter_some anchor id ids hm with
              | inl h => exact hne h.symm
              | inr h => exact hTargetNotIds h
            · have hancF : listMember ids anchor = false := bool_eq_false_of_ne_true hanc
              simp [hancF] at h
  | delete id =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · simp only [hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
        exact ⟨hTargetSeen, fun hmem => hTargetNotIds (mem_deleteFirst_imp id hmem)⟩
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h
  | split id children =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · have hmF : (!listMember ids id) = false := by simp [hm]
        simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : children.length < 2
        · simp [hlen] at h
        · simp only [hlen, ↓reduceIte] at h
          by_cases hhead : children.head? = some id
          · have hheadF : (children.head? != some id) = false := by simp [hhead]
            simp only [hheadF, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hnd : noDuplicates children = true
            · have hndF : (!noDuplicates children) = false := by simp [hnd]
              simp only [hndF, Bool.false_eq_true, ↓reduceIte] at h
              cases hfs : findSeen seen children.tail with
              | some reused =>
                  have hfs' : findSeen seen (children.drop 1) = some reused := by
                    cases children <;> exact hfs
                  rw [hfs'] at h
                  cases h
              | none =>
                  have hfs' : findSeen seen (children.drop 1) = none := by
                    cases children <;> exact hfs
                  rw [hfs'] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
                  have hRestDisj : ∀ c ∈ children.drop 1, ¬ c ∈ seen :=
                    (findSeen_none_iff seen (children.drop 1)).mp hfs'
                  refine ⟨List.mem_append.mpr (Or.inl hTargetSeen), ?_⟩
                  intro hmem
                  cases mem_split_flatMap id children ids hmem with
                  | inl htc =>
                      cases children with
                      | nil => simp at hlen
                      | cons c cs =>
                          simp only [List.head?_cons, Option.some.injEq] at hhead
                          subst c
                          simp only [List.mem_cons] at htc
                          cases htc with
                          | inl heq =>
                              subst target
                              exact hTargetNotIds ((listMember_iff ids id).mp hm)
                          | inr hcs =>
                              exact hRestDisj target (by simpa [List.drop_succ_cons] using hcs) hTargetSeen
                  | inr htids => exact hTargetNotIds htids
            · have hndF : noDuplicates children = false := bool_eq_false_of_ne_true hnd
              simp [hndF] at h
          · have hheadT : (children.head? != some id) = true := by
              cases hh : children.head? with
              | none => simp
              | some c =>
                  have hne : c ≠ id := fun heq => hhead (by rw [hh, heq])
                  simp [hne]
            simp [hheadT] at h
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h
  | merge mergeIds into =>
      simp only [applyOne] at h
      by_cases hlen : mergeIds.length < 2
      · simp [hlen] at h
      · simp only [hlen, ↓reduceIte] at h
        by_cases hhd : mergeIds.head? = some into
        · have hhdF : (mergeIds.head? != some into) = false := by simp [hhd]
          simp only [hhdF, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hnd : noDuplicates mergeIds = true
          · have hndF : (!noDuplicates mergeIds) = false := by simp [hnd]
            simp only [hndF, Bool.false_eq_true, ↓reduceIte] at h
            cases hUnk : findUnknown ids mergeIds with
            | some _ => simp [hUnk] at h
            | none =>
                simp only [hUnk] at h
                by_cases hadj : adjacentRun ids mergeIds = true
                · have hadjF : (!adjacentRun ids mergeIds) = false := by simp [hadj]
                  simp only [hadjF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
                  exact ⟨hTargetSeen, fun hmem => hTargetNotIds (mem_deleteAll_imp (mergeIds.drop 1) ids hmem)⟩
                · have hadjF : adjacentRun ids mergeIds = false := bool_eq_false_of_ne_true hadj
                  simp [hadjF] at h
          · have hndF : noDuplicates mergeIds = false := bool_eq_false_of_ne_true hnd
            simp [hndF] at h
        · have hhdT : (mergeIds.head? != some into) = true := by
            cases hh : mergeIds.head? with
            | none => simp
            | some c =>
                have hne : c ≠ into := fun heq => hhd (by rw [hh, heq])
                simp [hne]
          simp [hhdT] at h
  | move id afterId =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · have hmF : (!listMember ids id) = false := by simp [hm]
        simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
        have hne : id ≠ target := fun heq => by
          subst heq
          exact hTargetNotIds ((listMember_iff ids id).mp hm)
        by_cases hself : afterId = some id
        · simp [hself] at h
        · simp only [hself, ↓reduceIte] at h
          cases afterId with
          | none =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
              refine ⟨hTargetSeen, ?_⟩
              intro hmem
              simp only [List.mem_cons] at hmem
              cases hmem with
              | inl heq => exact hne heq.symm
              | inr hdel => exact hTargetNotIds (mem_deleteFirst_imp id hdel)
          | some anchor =>
              by_cases hanc : listMember ids anchor = true
              · have hancF : (!listMember ids anchor) = false := by simp [hanc]
                simp only [hancF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
                refine ⟨hTargetSeen, ?_⟩
                intro hmem
                cases mem_insertAfter_some anchor id (deleteFirst id ids) hmem with
                | inl heq => exact hne heq.symm
                | inr hdel => exact hTargetNotIds (mem_deleteFirst_imp id hdel)
              · have hancF : listMember ids anchor = false := bool_eq_false_of_ne_true hanc
                simp [hancF] at h
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h
  | retime id oldSpan newSpan =>
      simp only [applyOne] at h
      by_cases hm : listMember ids id = true
      · have hmF : (!listMember ids id) = false := by simp [hm]
        simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hV1 : validSpan oldSpan = true
        · by_cases hV2 : validSpan newSpan = true
          · have hsp : (!validSpan oldSpan || !validSpan newSpan) = false := by simp [hV1, hV2]
            simp only [hsp, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
            exact ⟨hTargetSeen, hTargetNotIds⟩
          · have hV2F : validSpan newSpan = false := bool_eq_false_of_ne_true hV2
            simp [hV2F] at h
        · have hV1F : validSpan oldSpan = false := bool_eq_false_of_ne_true hV1
          simp [hV1F] at h
      · have hmf : listMember ids id = false := bool_eq_false_of_ne_true hm
        simp [hmf] at h

private theorem runOps_no_resurrect {Id : Type} [DecidableEq Id] :
    ∀ {ops : List (Op Id)} {ids seen ids' seen' : List Id} {target : Id},
    target ∈ seen → ¬ target ∈ ids →
    runOps ids seen ops = .ok (ids', seen') →
    target ∈ seen' ∧ ¬ target ∈ ids'
  | [], ids, seen, ids', seen', _, hS, hN, h => by
      simp only [runOps, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩; subst ids'; subst seen'
      exact ⟨hS, hN⟩
  | op :: rest, ids, seen, ids', seen', target, hS, hN, h => by
      simp only [runOps] at h
      cases h1 : applyOne ids seen op with
      | error e => simp [h1] at h
      | ok p =>
          rw [h1] at h
          have hstep := applyOne_no_resurrect hS hN h1
          exact runOps_no_resurrect hstep.1 hstep.2 h

/-- 一旦某个 ID 成为墓碑（存在于 `seen` 但不在 `ids` 中），后续任意合法批次都无法将其复活。 -/
theorem deleted_stays_dead {Id : Type} [DecidableEq Id]
    {space space' : Space Id} {ops : List (Op Id)} {target : Id}
    (hSeen : target ∈ space.seen) (hDead : ¬ target ∈ space.ids)
    (h : Space.applyBatch space ops = .ok space') :
    target ∈ space'.seen ∧ ¬ target ∈ space'.ids := by
  cases ops with
  | nil =>
      simp only [Space.applyBatch, Except.ok.injEq] at h
      subst space'
      exact ⟨hSeen, hDead⟩
  | cons op rest =>
      simp only [Space.applyBatch] at h
      cases hr : runOps space.ids space.seen (op :: rest) with
      | error e => simp [hr] at h
      | ok p =>
          rcases p with ⟨ids', seen'⟩
          rw [hr] at h
          simp only [Except.ok.injEq] at h
          subst space'
          exact runOps_no_resurrect hSeen hDead hr

end Space

namespace Transport

private theorem mergeRefs_singleton_length {Id : Type} [DecidableEq Id]
    (mergeIds : List Id) (into r : Id) :
    (mergeRefs mergeIds into [r] false).length = 1 := by
  simp only [mergeRefs]
  split <;> rfl

private theorem remapAll_never_invalidLog {Id ProviderError : Type} [DecidableEq Id] :
    ∀ {ops : List (Op Id)} {refs : List Id},
    (∀ op ∈ ops, Op.WellFormed op) →
    remapAll (ProviderError := ProviderError) refs ops ≠ .error .invalidLog
  | [], _, _ => by simp [remapAll]
  | op :: rest, refs, hWF => by
      have hopWF := hWF op (by simp)
      have hrestWF : ∀ q ∈ rest, Op.WellFormed q := fun q hq => hWF q (by simp [hq])
      simp only [remapAll]
      cases h1 : remapRefs (ProviderError := ProviderError) refs op with
      | error e =>
          have hne : e ≠ .invalidLog := by
            intro heq
            subst e
            cases op with
            | delete _ => simp only [remapRefs] at h1; split at h1 <;> cases h1
            | insert _ _ => simp only [remapRefs] at h1; split at h1 <;> cases h1
            | split id children =>
                simp only [Op.WellFormed] at hopWF
                cases children with
                | nil => simp at hopWF
                | cons first restC =>
                    simp only [remapRefs] at h1
                    cases hlate : firstLateRef refs restC <;> simp [hlate] at h1
            | merge _ _ => simp [remapRefs] at h1
            | move _ _ => simp [remapRefs] at h1
            | retime _ _ _ => simp [remapRefs] at h1
          simp [hne]
      | ok res =>
          cases res with
          | undefined reason => simp
          | ok refs2 => exact remapAll_never_invalidLog hrestWF

private theorem remapAll_singleton_length {Id ProviderError : Type} [DecidableEq Id] :
    ∀ {ops : List (Op Id)} {r : Id} {refs' : List Id},
    (∀ op ∈ ops, Op.WellFormed op) →
    remapAll (ProviderError := ProviderError) [r] ops = .ok (.ok refs') →
    refs'.length = 1
  | [], r, refs', _, h => by
      simp only [remapAll, Except.ok.injEq, CoreResult.ok.injEq] at h
      subst refs'; rfl
  | op :: rest, r, refs', hWF, h => by
      have hopWF := hWF op (by simp)
      have hrestWF : ∀ q ∈ rest, Op.WellFormed q := fun q hq => hWF q (by simp [hq])
      simp only [remapAll] at h
      cases h1 : remapRefs (ProviderError := ProviderError) [r] op with
      | error e => simp [h1] at h
      | ok res =>
          rw [h1] at h
          cases res with
          | undefined reason => simp at h
          | ok refs2 =>
              have hlen1 : refs2.length = 1 := by
                cases op with
                | delete _ =>
                    simp only [remapRefs] at h1
                    split at h1 <;> cases h1
                    rfl
                | insert _ _ =>
                    simp only [remapRefs] at h1
                    split at h1 <;> cases h1
                    rfl
                | split id children =>
                    simp only [Op.WellFormed] at hopWF
                    cases children with
                    | nil => simp at hopWF
                    | cons first restC =>
                        simp only [remapRefs] at h1
                        cases hlate : firstLateRef [r] restC with
                        | some _ => simp [hlate] at h1
                        | none =>
                            simp only [hlate, Except.ok.injEq, CoreResult.ok.injEq] at h1
                            subst refs2
                            rfl
                | merge mergeIds into =>
                    simp only [remapRefs, Except.ok.injEq, CoreResult.ok.injEq] at h1
                    subst refs2
                    exact mergeRefs_singleton_length mergeIds into r
                | move _ _ =>
                    simp only [remapRefs, Except.ok.injEq, CoreResult.ok.injEq] at h1
                    subst refs2; rfl
                | retime _ _ _ =>
                    simp only [remapRefs, Except.ok.injEq, CoreResult.ok.injEq] at h1
                    subst refs2; rfl
              cases refs2 with
              | nil => simp at hlen1
              | cons r2 tail2 =>
                  cases tail2 with
                  | nil => exact remapAll_singleton_length hrestWF h
                  | cons _ _ => simp at hlen1

private theorem foldWarp_never_invalidLog {Id CoordTag ProviderError : Type} [DecidableEq Id]
    (coord : CoordTag) (space : Space Id) (fromVersion : Version)
    (provider : WarpProvider Id CoordTag ProviderError) :
    foldWarp coord space fromVersion provider ≠ .error .invalidLog := by
  simp only [foldWarp]
  cases hlog : Space.logFrom space fromVersion with
  | error le => cases le <;> simp [remapError]
  | ok entries =>
      suffices h : ∀ (es : List (Entry Id)) (acc : Warp),
          foldWarp.loop coord provider acc es ≠ .error .invalidLog from
        h entries .identity
      intro es
      induction es with
      | nil => intro acc; simp [foldWarp.loop]
      | cons e rest ih =>
          intro acc
          simp only [foldWarp.loop]
          cases provider coord e with
          | error reason => simp
          | ok w => exact ih (Warp.compose w acc)

/-- 在任意满足 `Space.Valid` 的空间上，`Transport.transport` 绝不会产生 `.error .invalidLog`。 -/
theorem never_invalidLog_of_valid {Id CoordTag ProviderError : Type} [DecidableEq Id]
    (anchor : Anchor Id CoordTag) (space : Space Id)
    (provider : WarpProvider Id CoordTag ProviderError) (hV : space.Valid) :
    transport anchor space provider ≠ .error .invalidLog := by
  cases anchor with
  | ordinal ordinal =>
      simp only [transport, ordinalResult, transportOrdinalCore]
      cases hlog : Space.logFrom space ordinal.atVersion with
      | error le => cases le <;> simp [remapError]
      | ok entries =>
          have hEntriesWF : ∀ op ∈ entries.flatMap (fun (_, ops) => ops), Op.WellFormed op := by
            intro op hop
            rw [List.mem_flatMap] at hop
            rcases hop with ⟨e, he, hopE⟩
            simp only [Space.logFrom] at hlog
            split at hlog
            · cases hlog
            · split at hlog
              · cases hlog
              · cases hlog
                simp only [List.mem_filter] at he
                exact (hV.logWellFormed e he.1).2 op hopE
          have hne := remapAll_never_invalidLog (ProviderError := ProviderError)
            (refs := ordinal.refs) hEntriesWF
          cases hr : remapAll (ProviderError := ProviderError) ordinal.refs
              (entries.flatMap fun x => x.snd) with
          | error e =>
              have hne' : e ≠ .invalidLog := fun heq => hne (by rw [hr, heq])
              dsimp only
              rw [hr]
              simp [hne']
          | ok res =>
              dsimp only
              rw [hr]
              cases res with
              | undefined _ => simp
              | ok refs =>
                  simp only [finishOrdinal]
                  cases hm : firstMissing space.ids refs with
                  | some bad => simp
                  | none =>
                      simp only
                      by_cases h1 : (ordinal.adjacent && decide (refs.length < ordinal.refs.length)) = true
                      · simp [h1]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        by_cases h2 : (ordinal.adjacent && !consecutive refs space.ids) = true
                        · simp [h2]
                        · simp [h2]
  | relative relative =>
      simp only [transport, relativeResult, transportRelativeCore, transportOrdinalCore]
      cases hlog : Space.logFrom space relative.atVersion with
      | error le => cases le <;> simp [remapError]
      | ok entries =>
          have hEntriesWF : ∀ op ∈ entries.flatMap (fun (_, ops) => ops), Op.WellFormed op := by
            intro op hop
            rw [List.mem_flatMap] at hop
            rcases hop with ⟨e, he, hopE⟩
            simp only [Space.logFrom] at hlog
            split at hlog
            · cases hlog
            · split at hlog
              · cases hlog
              · cases hlog
                simp only [List.mem_filter] at he
                exact (hV.logWellFormed e he.1).2 op hopE
          have hne := remapAll_never_invalidLog (ProviderError := ProviderError)
            (refs := [relative.ref]) hEntriesWF
          cases hr : remapAll (ProviderError := ProviderError) [relative.ref]
              (entries.flatMap fun x => x.snd) with
          | error e =>
              have hne' : e ≠ .invalidLog := fun heq => hne (by rw [hr, heq])
              dsimp only
              rw [hr]
              simp [hne']
          | ok res =>
              dsimp only
              rw [hr]
              cases res with
              | undefined _ => simp
              | ok refs =>
                  have hlen := remapAll_singleton_length hEntriesWF hr
                  simp only [finishOrdinal]
                  cases hm : firstMissing space.ids refs with
                  | some bad => simp
                  | none =>
                      have hFalse : (false && decide (refs.length < [relative.ref].length)) = false := rfl
                      have hFalse2 : (false && !consecutive refs space.ids) = false := rfl
                      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hFalse2]
                      cases refs with
                      | nil => simp at hlen
                      | cons r1 tail1 =>
                          cases tail1 with
                          | nil => simp
                          | cons _ _ => simp at hlen
  | metric metric =>
      simp only [transport, transportMetric]
      split
      · simp
      · have hne := foldWarp_never_invalidLog metric.coord space metric.atVersion provider
        cases hf : foldWarp metric.coord space metric.atVersion provider with
        | error e =>
            have hne' : e ≠ .invalidLog := fun heq => hne (by rw [hf, heq])
            simp [hne']
        | ok total =>
            cases hmap : Warp.mapInterval total metric.start metric.stop with
            | error e => cases e <;> simp [hmap]
            | ok cov => cases cov <;> simp [hmap]

end Transport
end NeumeCore
