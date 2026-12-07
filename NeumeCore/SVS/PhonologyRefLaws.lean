import NeumeCore.SVS.PhonologyRef

/-!
# NeumeCore.PhonologyRefLaws

D3：stable segment ref 的派生/解析往返、四级失败隔离与机械重定向保义。
证明只消费 D1 的组归属代数与抽象音素 oracle，不引入具体 G2P 或运行时身份。
-/

set_option autoImplicit false

namespace NeumeCore

-- ============================================================
-- 1. Unit 表：键唯一与精确 lookup
-- ============================================================

private theorem mem_dedupUnits_iff :
    ∀ (target : UnitRef) (units : List UnitRef),
      target ∈ dedupUnits units ↔ target ∈ units := by
  intro target units
  induction units generalizing target with
  | nil => simp [dedupUnits]
  | cons unit rest ih =>
      by_cases hmem : unit ∈ dedupUnits rest
      · have hrest : unit ∈ rest := (ih unit).mp hmem
        simp [dedupUnits, hmem, ih]
        intro heq
        subst target
        exact hrest
      · simp [dedupUnits, hmem, ih]

private theorem dedupUnits_nodup :
    ∀ units : List UnitRef, (dedupUnits units).Nodup := by
  intro units
  induction units with
  | nil => exact List.nodup_nil
  | cons unit rest ih =>
      by_cases hmem : unit ∈ dedupUnits rest
      · simpa [dedupUnits, hmem] using ih
      · simp only [dedupUnits, hmem, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨hmem, ih⟩

/-- `unitsFromGroups` 的 unit 键严格无重。 -/
theorem unitsFromGroups_keys_nodup (memberships : List Membership) :
    ((unitsFromGroups memberships).map Prod.fst).Nodup := by
  have hnd := dedupUnits_nodup (memberships.map Membership.headId)
  simpa [unitsFromGroups, List.map_map, Function.comp_def] using hnd

private theorem lookupAssoc_map_units
    (f : UnitRef → List ElemId) (target : UnitRef) :
    ∀ units : List UnitRef, target ∈ units →
      lookupAssoc (units.map fun unit => (unit, f unit)) target = some (f target) := by
  intro units
  induction units with
  | nil => intro hm; cases hm
  | cons unit rest ih =>
      intro hm
      by_cases heq : unit = target
      · subst heq
        simp [lookupAssoc]
      · have htail : target ∈ rest := by
          simp only [List.mem_cons] at hm
          rcases hm with h | h
          · exact absurd h.symm heq
          · exact h
        simp [lookupAssoc, heq, ih htail]

private theorem unitsFromGroups_lookup
    (memberships : List Membership) (membership : Membership)
    (hm : membership ∈ memberships) :
    lookupAssoc (unitsFromGroups memberships) membership.headId =
      some ((membersOfUnit membership.headId memberships).map Membership.id) := by
  apply lookupAssoc_map_units
  apply (mem_dedupUnits_iff membership.headId _).mpr
  exact List.mem_map.mpr ⟨membership, hm, rfl⟩

-- ============================================================
-- 2. 四级失败精确隔离
-- ============================================================

/-- 第一级失败：unit 不存在，直接返回原始 ref。 -/
theorem resolve_unknown_unit {Ph : Type}
    (ref : SegmentRef) (units : List (UnitRef × List ElemId)) (notePhonemes : NotePhonemes Ph)
    (hunit : lookupAssoc units ref.unit = none) :
    resolve ref units notePhonemes = .error ref := by
  simp [resolve, hunit]

/-- 第二级失败：unit 存在，但 member 下标越界。 -/
theorem resolve_member_oob {Ph : Type}
    (ref : SegmentRef) (units : List (UnitRef × List ElemId)) (notePhonemes : NotePhonemes Ph)
    (members : List ElemId) (hunit : lookupAssoc units ref.unit = some members)
    (hoob : members.length ≤ ref.member) :
    resolve ref units notePhonemes = .error ref := by
  have hmember : members[ref.member]? = none := List.getElem?_eq_none hoob
  simp [resolve, hunit, hmember]

/-- 第三级失败：unit/member 指向现存音符，但 oracle 没有其音素序列。 -/
theorem resolve_missing_phonemes {Ph : Type}
    (ref : SegmentRef) (units : List (UnitRef × List ElemId)) (notePhonemes : NotePhonemes Ph)
    (members : List ElemId) (noteId : ElemId)
    (hunit : lookupAssoc units ref.unit = some members)
    (hmember : members[ref.member]? = some noteId)
    (hphonemes : notePhonemes noteId = none) :
    resolve ref units notePhonemes = .error ref := by
  simp [resolve, hunit, hmember, hphonemes]

/-- 第四级失败：音素序列存在，但成员内 index 越界。 -/
theorem resolve_index_oob {Ph : Type}
    (ref : SegmentRef) (units : List (UnitRef × List ElemId)) (notePhonemes : NotePhonemes Ph)
    (members : List ElemId) (noteId : ElemId) (phonemes : List Ph)
    (hunit : lookupAssoc units ref.unit = some members)
    (hmember : members[ref.member]? = some noteId)
    (hphonemes : notePhonemes noteId = some phonemes)
    (hoob : phonemes.length ≤ ref.index) :
    resolve ref units notePhonemes = .error ref := by
  have hindex : phonemes[ref.index]? = none := List.getElem?_eq_none hoob
  simp [resolve, hunit, hmember, hphonemes, hindex]

-- ============================================================
-- 3. 连续编号列表的排序保持与位置往返
-- ============================================================

private def MemberSorted (memberships : List Membership) : Prop :=
  memberships.Pairwise (fun left right => left.memberIndex ≤ right.memberIndex)

private theorem pairwise_of_map_range' :
    ∀ (memberships : List Membership) (start : Nat),
      memberships.map Membership.memberIndex = List.range' start memberships.length →
      MemberSorted memberships := by
  intro memberships
  induction memberships with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons current rest ih =>
      intro start hindices
      cases rest with
      | nil => simp [MemberSorted]
      | cons next tail =>
          have hhead := congrArg List.head? hindices
          have htail := congrArg List.tail hindices
          have hcurrent : current.memberIndex = start := by
            simpa [List.range'] using hhead
          have hrest : (next :: tail).map Membership.memberIndex =
              List.range' (start + 1) (next :: tail).length := by
            simpa [List.range'] using htail
          have hnext : next.memberIndex = start + 1 := by
            have h := congrArg List.head? hrest
            simpa [List.range'] using h
          have hp := ih (start + 1) hrest
          unfold MemberSorted at hp ⊢
          refine List.pairwise_cons.mpr ⟨?_, hp⟩
          intro membership hm
          by_cases heq : membership = next
          · subst membership
            omega
          · have htailMem : membership ∈ tail := by
              simp only [List.mem_cons] at hm
              rcases hm with h | h
              · exact absurd h heq
              · exact h
            have hle := (List.pairwise_cons.mp hp).1 membership htailMem
            omega

private theorem sortByMember_eq_self_of_sorted :
    ∀ memberships : List Membership, MemberSorted memberships →
      sortByMember memberships = memberships := by
  intro memberships
  induction memberships with
  | nil => intro _; rfl
  | cons current rest ih =>
      intro hsorted
      have hp := List.pairwise_cons.mp hsorted
      simp only [sortByMember, ih hp.2]
      cases rest with
      | nil => rfl
      | cons next tail =>
          simp [insertByMember, hp.1 next (by simp)]

private theorem exists_offset_of_map_range' :
    ∀ (memberships : List Membership) (start : Nat) (membership : Membership),
      membership ∈ memberships →
      memberships.map Membership.memberIndex = List.range' start memberships.length →
      ∃ offset, membership.memberIndex = start + offset ∧ memberships[offset]? = some membership := by
  intro memberships
  induction memberships with
  | nil => intro _ _ hm; cases hm
  | cons current rest ih =>
      intro start membership hm hindices
      have hhead := congrArg List.head? hindices
      have htail := congrArg List.tail hindices
      have hcurrent : current.memberIndex = start := by
        simpa [List.range'] using hhead
      have hrest : rest.map Membership.memberIndex = List.range' (start + 1) rest.length := by
        simpa [List.range'] using htail
      by_cases heq : membership = current
      · subst membership
        refine ⟨0, by simp [hcurrent], by simp⟩
      · have hmrest : membership ∈ rest := by
          simp only [List.mem_cons] at hm
          rcases hm with h | h
          · exact absurd h heq
          · exact h
        rcases ih (start + 1) membership hmrest hrest with ⟨offset, hindex, hget⟩
        refine ⟨offset + 1, by omega, ?_⟩
        simpa using hget

private theorem getElem?_of_map_range
    (memberships : List Membership) (membership : Membership)
    (hm : membership ∈ memberships)
    (hindices : memberships.map Membership.memberIndex = List.range memberships.length) :
    memberships[membership.memberIndex]? = some membership := by
  have hrange' : memberships.map Membership.memberIndex = List.range' 0 memberships.length := by
    simpa only [List.range_eq_range'] using hindices
  rcases exists_offset_of_map_range' memberships 0 membership hm hrange' with
    ⟨offset, hindex, hget⟩
  have heq : membership.memberIndex = offset := by omega
  rw [heq]
  exact hget

private theorem segmentOf_unit_member
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup)
    (membership : Membership) (hm : membership ∈ deriveGroups notes) :
    ∃ members,
      lookupAssoc (unitsFromGroups (deriveGroups notes)) membership.headId = some members ∧
      members[membership.memberIndex]? = some membership.id := by
  let group := (deriveGroups notes).filter
    (fun current => decide (current.headId = membership.headId))
  have hgroupIndices : group.map Membership.memberIndex = List.range group.length :=
    deriveGroups_contiguous_indices notes hids membership.headId
  have hpairwise : MemberSorted group := by
    apply pairwise_of_map_range' group 0
    simpa only [List.range_eq_range'] using hgroupIndices
  have hsort : sortByMember group = group := sortByMember_eq_self_of_sorted group hpairwise
  have hmGroup : membership ∈ group := by
    simp [group, hm]
  have hgetGroup : group[membership.memberIndex]? = some membership :=
    getElem?_of_map_range group membership hmGroup hgroupIndices
  have hmember : (group.map Membership.id)[membership.memberIndex]? = some membership.id := by
    rw [List.getElem?_map, hgetGroup]
    rfl
  have hunit := unitsFromGroups_lookup (deriveGroups notes) membership hm
  change lookupAssoc (unitsFromGroups (deriveGroups notes)) membership.headId =
    some ((sortByMember group).map Membership.id) at hunit
  rw [hsort] at hunit
  exact ⟨group.map Membership.id, hunit, hmember⟩

/-- 派生后立即解析的往返律：ref 精确回到原音符的原音素位置。 -/
theorem resolve_segmentOf_roundtrip {Ph : Type}
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup)
    (membership : Membership) (hm : membership ∈ deriveGroups notes)
    (index : Nat) (notePhonemes : NotePhonemes Ph) (phonemes : List Ph)
    (hphonemes : notePhonemes membership.id = some phonemes) (hindex : index < phonemes.length) :
    ∃ phoneme, phonemes[index]? = some phoneme ∧
      resolve (segmentOf membership index) (unitsFromGroups (deriveGroups notes)) notePhonemes =
        .ok phoneme := by
  rcases segmentOf_unit_member notes hids membership hm with ⟨members, hunit, hmember⟩
  let phoneme : Ph := phonemes[index]
  have hphoneme : phonemes[index]? = some phoneme := List.getElem?_eq_getElem hindex
  refine ⟨phoneme, hphoneme, ?_⟩
  simp [resolve, segmentOf, hunit, hmember, hphonemes, hphoneme]

-- ============================================================
-- 4. 机械重定向：锚定身份不变，unit/member 随当前组归属迁移
-- ============================================================

private theorem membership_eq_of_same_id :
    ∀ (memberships : List Membership), (memberships.map Membership.id).Nodup →
      ∀ left right, left ∈ memberships → right ∈ memberships → left.id = right.id → left = right := by
  intro memberships
  induction memberships with
  | nil => intro _ left _ hleft; cases hleft
  | cons current rest ih =>
      intro hnd left right hleft hright hid
      have hp := List.nodup_cons.mp hnd
      simp only [List.mem_cons] at hleft hright
      rcases hleft with hleft | hleft
      · subst left
        rcases hright with hright | hright
        · subst right; rfl
        · exfalso
          apply hp.1
          rw [hid]
          exact List.mem_map.mpr ⟨right, hright, rfl⟩
      · rcases hright with hright | hright
        · subst right
          exfalso
          apply hp.1
          rw [← hid]
          exact List.mem_map.mpr ⟨left, hleft, rfl⟩
        · exact ih hp.2 left right hleft hright hid

private theorem deriveGroups_eq_of_same_id
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup)
    (left right : Membership) (hleft : left ∈ deriveGroups notes)
    (hright : right ∈ deriveGroups notes) (hid : left.id = right.id) : left = right := by
  apply membership_eq_of_same_id (deriveGroups notes) ?_ left right hleft hright hid
  rw [deriveGroups_map_id]
  exact hids

private theorem find?_id_of_unique
    (memberships : List Membership) (membership : Membership) (hm : membership ∈ memberships)
    (hunique : ∀ other ∈ memberships, other.id = membership.id → other = membership) :
    memberships.find? (fun other => decide (other.id = membership.id)) = some membership := by
  induction memberships generalizing membership with
  | nil => cases hm
  | cons current rest ih =>
      by_cases hcurrent : current.id = membership.id
      · have heq := hunique current (by simp) hcurrent
        subst current
        simp
      · have hmrest : membership ∈ rest := by
          simp only [List.mem_cons] at hm
          rcases hm with h | h
          · subst current
            exact absurd rfl hcurrent
          · exact h
        have hrec := ih membership hmrest
          (fun other hother => hunique other (List.mem_cons_of_mem current hother))
        simp [hcurrent, hrec]

/-- 锚定音符仍存活且 ID 唯一时，redirect 精确采用其当前 membership。 -/
theorem redirect_eq_segmentOf
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup)
    (anchorNoteId : ElemId) (membership : Membership) (hm : membership ∈ deriveGroups notes)
    (hid : membership.id = anchorNoteId) (ref : SegmentRef) :
    redirect anchorNoteId (deriveGroups notes) ref = some (segmentOf membership ref.index) := by
  subst anchorNoteId
  have hunique : ∀ other ∈ deriveGroups notes, other.id = membership.id → other = membership := by
    intro other hother hid
    exact deriveGroups_eq_of_same_id notes hids other membership hother hm hid
  have hfind := find?_id_of_unique (deriveGroups notes) membership hm hunique
  simp [redirect, hfind]

/-- 重定向后仍解析到锚定音符的同一成员内音素位置。 -/
theorem redirect_preserves_phoneme_target {Ph : Type}
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup)
    (anchorNoteId : ElemId) (membership : Membership) (hm : membership ∈ deriveGroups notes)
    (hid : membership.id = anchorNoteId) (ref : SegmentRef)
    (notePhonemes : NotePhonemes Ph) (phonemes : List Ph)
    (hphonemes : notePhonemes anchorNoteId = some phonemes) (hindex : ref.index < phonemes.length) :
    ∃ newRef phoneme,
      redirect anchorNoteId (deriveGroups notes) ref = some newRef ∧
      phonemes[ref.index]? = some phoneme ∧
      resolve newRef (unitsFromGroups (deriveGroups notes)) notePhonemes = .ok phoneme := by
  have hredirect := redirect_eq_segmentOf notes hids anchorNoteId membership hm hid ref
  have hphonemes' : notePhonemes membership.id = some phonemes := by
    rw [hid]
    exact hphonemes
  rcases resolve_segmentOf_roundtrip notes hids membership hm ref.index notePhonemes phonemes
      hphonemes' hindex with ⟨phoneme, hphoneme, hresolve⟩
  exact ⟨segmentOf membership ref.index, phoneme, hredirect, hphoneme, hresolve⟩

/-- 音素序列缩短后，重定向不猜测替代目标，而是确定性失败供上层降级。 -/
theorem redirect_out_of_range {Ph : Type}
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup)
    (anchorNoteId : ElemId) (membership : Membership) (hm : membership ∈ deriveGroups notes)
    (hid : membership.id = anchorNoteId) (ref : SegmentRef)
    (notePhonemes : NotePhonemes Ph) (phonemes : List Ph)
    (hphonemes : notePhonemes anchorNoteId = some phonemes)
    (hoob : phonemes.length ≤ ref.index) :
    ∃ newRef,
      redirect anchorNoteId (deriveGroups notes) ref = some newRef ∧
      resolve newRef (unitsFromGroups (deriveGroups notes)) notePhonemes = .error newRef := by
  have hredirect := redirect_eq_segmentOf notes hids anchorNoteId membership hm hid ref
  have hphonemes' : notePhonemes membership.id = some phonemes := by
    rw [hid]
    exact hphonemes
  rcases segmentOf_unit_member notes hids membership hm with ⟨members, hunit, hmember⟩
  have herror := resolve_index_oob (segmentOf membership ref.index)
    (unitsFromGroups (deriveGroups notes)) notePhonemes members membership.id phonemes
    hunit hmember hphonemes' hoob
  exact ⟨segmentOf membership ref.index, hredirect, herror⟩

end NeumeCore
