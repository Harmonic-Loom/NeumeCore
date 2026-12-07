import NeumeCore.SVS.Syllable

/-!
# NeumeCore.SyllableLaws

D1：显式 melisma 分组的机器检查不变量。所有定理都针对任意输入列表，
不依赖具体音符算例；组头、组内序号与删头/出缝/拆分行为均由同一递推派生。
-/

set_option autoImplicit false

namespace NeumeCore

open Syllable

-- ============================================================
-- 1. 单步派生与守恒
-- ============================================================

private theorem nextMembership_eq_head_of_not_continues
    (previous : Option Previous) (item : SyllableItem)
    (hcont : continues previous item = false) :
    nextMembership previous item = headMembership item := by
  simp [nextMembership, hcont]

private theorem nextMembership_id (previous : Option Previous) (item : SyllableItem) :
    (nextMembership previous item).id = item.id := by
  by_cases hcont : continues previous item = true
  · cases previous with
    | none => simp [continues] at hcont
    | some prev => simp [nextMembership, hcont]
  · have hfalse : continues previous item = false := by
      cases h : continues previous item with
      | false => rfl
      | true => exact absurd h hcont
    simp [nextMembership, hfalse, headMembership]

private theorem nextMembership_memberIndex_zero_iff
    (previous : Option Previous) (item : SyllableItem) :
    (nextMembership previous item).memberIndex = 0 ↔
      (nextMembership previous item).isContinuation = false := by
  by_cases hcont : continues previous item = true
  · cases previous with
    | none => simp [continues] at hcont
    | some prev => simp [nextMembership, hcont]
  · have hfalse : continues previous item = false := by
      cases h : continues previous item with
      | false => rfl
      | true => exact absurd h hcont
    simp [nextMembership, hfalse, headMembership]

private theorem nextMembership_head_of_not_continuation
    (previous : Option Previous) (item : SyllableItem)
    (hnot : (nextMembership previous item).isContinuation = false) :
    nextMembership previous item = headMembership item := by
  by_cases hcont : continues previous item = true
  · cases previous with
    | none => simp [continues] at hcont
    | some prev => simp [nextMembership, hcont] at hnot
  · have hfalse : continues previous item = false := by
      cases h : continues previous item with
      | false => rfl
      | true => exact absurd h hcont
    exact nextMembership_eq_head_of_not_continues previous item hfalse

private theorem deriveGroupsFrom_length (previous : Option Previous) :
    ∀ notes : List SyllableItem,
      (deriveGroupsFrom previous notes).length = notes.length := by
  intro notes
  induction notes generalizing previous with
  | nil => rfl
  | cons item rest ih =>
      simp only [deriveGroupsFrom, List.length_cons]
      rw [ih]

/-- 每个输入音符恰好派生一个 membership。 -/
theorem deriveGroups_length (notes : List SyllableItem) :
    (deriveGroups notes).length = notes.length :=
  deriveGroupsFrom_length none notes

private theorem deriveGroupsFrom_map_id (previous : Option Previous) :
    ∀ notes : List SyllableItem,
      (deriveGroupsFrom previous notes).map Membership.id = notes.map SyllableItem.id := by
  intro notes
  induction notes generalizing previous with
  | nil => rfl
  | cons item rest ih =>
      simp only [deriveGroupsFrom, List.map_cons, nextMembership_id]
      rw [ih]

/-- 派生保持音符身份及顺序，不复制、不丢失、不重排。 -/
theorem deriveGroups_map_id (notes : List SyllableItem) :
    (deriveGroups notes).map Membership.id = notes.map SyllableItem.id :=
  deriveGroupsFrom_map_id none notes

private theorem deriveGroupsFrom_memberIndex_zero_iff
    (previous : Option Previous) (notes : List SyllableItem)
    (membership : Membership) (hm : membership ∈ deriveGroupsFrom previous notes) :
    membership.memberIndex = 0 ↔ membership.isContinuation = false := by
  induction notes generalizing previous with
  | nil => cases hm
  | cons item rest ih =>
      simp only [deriveGroupsFrom, List.mem_cons] at hm
      rcases hm with rfl | htail
      · exact nextMembership_memberIndex_zero_iff previous item
      · exact ih (some (previousOf item (nextMembership previous item))) htail

/-- 组内序号为零当且仅当该音符不是生效续音。 -/
theorem deriveGroups_memberIndex_zero_iff
    (notes : List SyllableItem) (membership : Membership)
    (hm : membership ∈ deriveGroups notes) :
    membership.memberIndex = 0 ↔ membership.isContinuation = false :=
  deriveGroupsFrom_memberIndex_zero_iff none notes membership hm

private theorem deriveGroupsFrom_head_of_not_continuation
    (previous : Option Previous) (notes : List SyllableItem)
    (membership : Membership) (hm : membership ∈ deriveGroupsFrom previous notes)
    (hnot : membership.isContinuation = false) :
    membership.headId = membership.id := by
  induction notes generalizing previous with
  | nil => cases hm
  | cons item rest ih =>
      simp only [deriveGroupsFrom, List.mem_cons] at hm
      rcases hm with rfl | htail
      · have heq := nextMembership_head_of_not_continuation previous item hnot
        rw [heq]
        rfl
      · exact ih (some (previousOf item (nextMembership previous item))) htail

/-- 非续音 membership 总是自身所在组的组头。 -/
theorem deriveGroups_head_of_not_continuation
    (notes : List SyllableItem) (membership : Membership)
    (hm : membership ∈ deriveGroups notes) (hnot : membership.isContinuation = false) :
    membership.headId = membership.id :=
  deriveGroupsFrom_head_of_not_continuation none notes membership hm hnot

/-- 非空输入的首音符必为组头，原始续音旗标在没有前驱时静默失效。 -/
theorem deriveGroups_first_is_head (item : SyllableItem) (rest : List SyllableItem) :
    (deriveGroups (item :: rest)).head? = some (headMembership item) := by
  rfl

-- ============================================================
-- 2. 拼接、出缝断组与拆分并组
-- ============================================================

private theorem deriveGroupsFrom_append (previous : Option Previous) :
    ∀ (beforeNotes suffix : List SyllableItem),
      deriveGroupsFrom previous (beforeNotes ++ suffix) =
        deriveGroupsFrom previous beforeNotes ++
          deriveGroupsFrom (finalPrevious previous beforeNotes) suffix := by
  intro beforeNotes
  induction beforeNotes generalizing previous with
  | nil => intro suffix; rfl
  | cons item rest ih =>
      intro suffix
      simp only [List.cons_append, deriveGroupsFrom, finalPrevious]
      rw [ih]

/-- 任意相邻音符出缝时，后项必成为新组头，与原始旗标无关。 -/
theorem deriveGroups_gap_breaks_group
    (beforeNotes : List SyllableItem) (left right : SyllableItem) (suffix : List SyllableItem)
    (hgap : left.endTick ≠ right.startTick) :
    ∃ leftMembership tail,
      deriveGroups (beforeNotes ++ left :: right :: suffix) =
        deriveGroups beforeNotes ++ leftMembership :: headMembership right :: tail := by
  unfold deriveGroups
  rw [deriveGroupsFrom_append]
  simp only [deriveGroupsFrom]
  let previous := finalPrevious none beforeNotes
  let leftMembership := nextMembership previous left
  have hcont : continues (some (previousOf left leftMembership)) right = false := by
    simp [continues, previousOf, hgap]
  refine ⟨leftMembership, deriveGroupsFrom
    (some (previousOf right (headMembership right))) suffix, ?_⟩
  rw [nextMembership_eq_head_of_not_continues _ right hcont]

/-- 拆分音符时，贴接且带旗标的右子继承左子的组头，并恰为下一组内序号。 -/
theorem deriveGroups_split_note_merges
    (beforeNotes : List SyllableItem) (left right : SyllableItem) (suffix : List SyllableItem)
    (hflag : right.flagged = true) (habut : left.endTick = right.startTick) :
    ∃ leftMembership rightMembership tail,
      deriveGroups (beforeNotes ++ left :: right :: suffix) =
        deriveGroups beforeNotes ++ leftMembership :: rightMembership :: tail ∧
      rightMembership.isContinuation = true ∧
      rightMembership.headId = leftMembership.headId ∧
      rightMembership.memberIndex = leftMembership.memberIndex + 1 := by
  unfold deriveGroups
  rw [deriveGroupsFrom_append]
  simp only [deriveGroupsFrom]
  let previous := finalPrevious none beforeNotes
  let leftMembership := nextMembership previous left
  have hcont : continues (some (previousOf left leftMembership)) right = true := by
    simp [continues, previousOf, hflag, habut]
  let rightMembership := nextMembership (some (previousOf left leftMembership)) right
  have hright : rightMembership =
      { id := right.id
        headId := leftMembership.headId
        memberIndex := leftMembership.memberIndex + 1
        isContinuation := true } := by
    simp only [rightMembership, nextMembership, hcont, ↓reduceIte]
    rfl
  refine ⟨leftMembership, rightMembership, deriveGroupsFrom
    (some (previousOf right rightMembership)) suffix, rfl, ?_, ?_, ?_⟩
  · rw [hright]
  · rw [hright]
  · rw [hright]

-- ============================================================
-- 3. 每个 membership 都有真实组头
-- ============================================================

private theorem nextMembership_isContinuation
    (previous : Option Previous) (item : SyllableItem) :
    (nextMembership previous item).isContinuation = continues previous item := by
  by_cases hcont : continues previous item = true
  · cases previous with
    | none => simp [continues] at hcont
    | some prev => simp [nextMembership, hcont]
  · have hfalse : continues previous item = false := by
      cases h : continues previous item with
      | false => rfl
      | true => exact absurd h hcont
    simp [nextMembership, hfalse, headMembership]

private theorem deriveGroupsFrom_head_exists
    (previous : Option Previous) (notes : List SyllableItem) :
    ∀ membership ∈ deriveGroupsFrom previous notes,
      (∃ head ∈ deriveGroupsFrom previous notes,
        head.id = membership.headId ∧ head.isContinuation = false ∧ head.memberIndex = 0) ∨
      (∃ prev, previous = some prev ∧ membership.headId = prev.headId ∧
        membership.isContinuation = true) := by
  induction notes generalizing previous with
  | nil => intro membership hm; cases hm
  | cons item rest ih =>
      intro membership hm
      simp only [deriveGroupsFrom, List.mem_cons] at hm
      let current := nextMembership previous item
      change membership = current ∨
        membership ∈ deriveGroupsFrom (some (previousOf item current)) rest at hm
      change (∃ head ∈ current :: deriveGroupsFrom (some (previousOf item current)) rest,
        head.id = membership.headId ∧ head.isContinuation = false ∧ head.memberIndex = 0) ∨ _
      by_cases hcurrent : current.isContinuation = true
      · have hcont : continues previous item = true := by
          rw [← nextMembership_isContinuation]
          exact hcurrent
        have hprev : ∃ prev, previous = some prev := by
          cases previous with
          | none => simp [continues] at hcont
          | some prev => exact ⟨prev, rfl⟩
        rcases hprev with ⟨prev, hprevious⟩
        subst previous
        rcases hm with rfl | htail
        · exact Or.inr ⟨prev, rfl, by simp [current, nextMembership, hcont], hcurrent⟩
        · rcases ih (some (previousOf item current)) membership htail with
            ⟨head, hhead, hid, hflag, hindex⟩ | ⟨prev', hprev', hhead, hmembership⟩
          · exact Or.inl ⟨head, List.mem_cons_of_mem current hhead, hid, hflag, hindex⟩
          · cases hprev'
            change membership.headId = current.headId at hhead
            exact Or.inr ⟨prev, rfl, by
              rw [hhead]
              simp [current, nextMembership, hcont], hmembership⟩
      · have hfalse : current.isContinuation = false := by
          cases h : current.isContinuation with
          | false => rfl
          | true => exact absurd h hcurrent
        have hcurrentHead : current = headMembership item := by
          exact nextMembership_head_of_not_continuation previous item hfalse
        have hindex : current.memberIndex = 0 := by
          exact (nextMembership_memberIndex_zero_iff previous item).mpr hfalse
        rcases hm with rfl | htail
        · exact Or.inl ⟨current, by simp, by rw [hcurrentHead]; rfl, hfalse, hindex⟩
        · rcases ih (some (previousOf item current)) membership htail with
            ⟨head, hhead, hid, hflag, hheadIndex⟩ | ⟨prev, hprev, hhead, hmembership⟩
          · exact Or.inl ⟨head, List.mem_cons_of_mem current hhead, hid, hflag, hheadIndex⟩
          · cases hprev
            change membership.headId = current.headId at hhead
            exact Or.inl ⟨current, by simp, by rw [hhead, hcurrentHead]; rfl, hfalse, hindex⟩

/-- 任意派生 membership 都能在同一输出中找到其真实组头。 -/
theorem deriveGroups_head_exists
    (notes : List SyllableItem) (membership : Membership)
    (hm : membership ∈ deriveGroups notes) :
    ∃ head ∈ deriveGroups notes,
      head.id = membership.headId ∧ head.isContinuation = false ∧ head.memberIndex = 0 := by
  rcases deriveGroupsFrom_head_exists none notes membership hm with h | ⟨prev, hprev, _⟩
  · exact h
  · cases hprev

-- ============================================================
-- 4. 连续同组 run 与删头自动晋升
-- ============================================================

/-- `run` 中每个音符都带旗标，并与自己的直接前驱贴接。 -/
def SameGroupRun (previous : SyllableItem) : List SyllableItem → Prop
  | [] => True
  | item :: rest =>
      item.flagged = true ∧ previous.endTick = item.startTick ∧ SameGroupRun item rest

/-- 连续续音 run 的规范 membership 投影：同一组头，序号逐项递增。 -/
def continuationMemberships (headId : ElemId) (firstIndex : Nat) :
    List SyllableItem → List Membership
  | [] => []
  | item :: rest =>
      { id := item.id
        headId := headId
        memberIndex := firstIndex
        isContinuation := true } :: continuationMemberships headId (firstIndex + 1) rest

private theorem deriveGroupsFrom_sameGroupRun
    (previousItem : SyllableItem) (previousMembership : Membership)
    (run : List SyllableItem) (hrun : SameGroupRun previousItem run) :
    deriveGroupsFrom (some (previousOf previousItem previousMembership)) run =
      continuationMemberships previousMembership.headId (previousMembership.memberIndex + 1) run := by
  induction run generalizing previousItem previousMembership with
  | nil => rfl
  | cons item rest ih =>
      rcases hrun with ⟨hflag, habut, hrun⟩
      have hcont : continues (some (previousOf previousItem previousMembership)) item = true := by
        simp [continues, previousOf, hflag, habut]
      simp only [deriveGroupsFrom, nextMembership, hcont, ↓reduceIte, continuationMemberships,
        List.cons.injEq]
      refine ⟨by rfl, ?_⟩
      simpa [previousOf] using
        ih item
          { id := item.id
            headId := previousMembership.headId
            memberIndex := previousMembership.memberIndex + 1
            isContinuation := true } hrun

/--
删去组头后，只要首个续音不会贴接到新的外部前驱，它就自动晋升为新组头。
原输出的后续序号为 `2, 3, ...`，新输出为 `1, 2, ...`，且组头身份整体迁移。
-/
theorem deriveGroups_delete_head_promotes
    (previous : Option Previous) (head first : SyllableItem) (rest : List SyllableItem)
    (hhead : nextMembership previous head = headMembership head)
    (hfirst : continues (some (previousOf head (headMembership head))) first = true)
    (hnewPrevious : continues previous first = false)
    (hrun : SameGroupRun first rest) :
    deriveGroupsFrom previous (head :: first :: rest) =
        headMembership head :: continuationMemberships head.id 1 (first :: rest) ∧
      deriveGroupsFrom previous (first :: rest) =
        headMembership first :: continuationMemberships first.id 1 rest := by
  have hfirstParts : first.flagged = true ∧ head.endTick = first.startTick := by
    by_cases hflag : first.flagged = true
    · by_cases habut : head.endTick = first.startTick
      · exact ⟨hflag, habut⟩
      · simp [continues, previousOf, hflag, habut] at hfirst
    · simp [continues, previousOf, hflag] at hfirst
  have horiginalRun : SameGroupRun head (first :: rest) :=
    ⟨hfirstParts.1, hfirstParts.2, hrun⟩
  constructor
  · change nextMembership previous head ::
      deriveGroupsFrom (some (previousOf head (nextMembership previous head))) (first :: rest) = _
    rw [hhead, deriveGroupsFrom_sameGroupRun head (headMembership head) (first :: rest) horiginalRun]
    rfl
  · change nextMembership previous first ::
      deriveGroupsFrom (some (previousOf first (nextMembership previous first))) rest = _
    rw [nextMembership_eq_head_of_not_continues previous first hnewPrevious,
      deriveGroupsFrom_sameGroupRun first (headMembership first) rest hrun]
    rfl

-- ============================================================
-- 5. 同组序号连续（输入 ID 无重）
-- ============================================================

/-- 外部前驱若指向某组头，该组头 ID 不得在未处理的输入中重新出现。 -/
private def PreviousFresh (previous : Option Previous) (notes : List SyllableItem) : Prop :=
  ∀ prev, previous = some prev → prev.headId ∉ notes.map SyllableItem.id

/-- 组头 ID 一旦不再是直接前驱且输入中没有同名新音符，就不可能在后续输出中复活。 -/
private theorem deriveGroupsFrom_headId_not_mem
    (previous : Option Previous) (notes : List SyllableItem) (target : ElemId)
    (habsent : target ∉ notes.map SyllableItem.id)
    (hprevious : ∀ prev, previous = some prev → prev.headId ≠ target) :
    ∀ membership ∈ deriveGroupsFrom previous notes, membership.headId ≠ target := by
  induction notes generalizing previous with
  | nil => intro membership hm; cases hm
  | cons item rest ih =>
      intro membership hm
      simp only [deriveGroupsFrom, List.mem_cons] at hm
      have hitem : item.id ≠ target := by
        intro heq
        apply habsent
        simp [heq]
      have hrest : target ∉ rest.map SyllableItem.id := by
        intro hmem
        exact habsent (List.mem_cons_of_mem item.id hmem)
      have hcurrent : (nextMembership previous item).headId ≠ target := by
        by_cases hcont : continues previous item = true
        · cases previous with
          | none => simp [continues] at hcont
          | some prev =>
              simp only [nextMembership, hcont, ↓reduceIte]
              exact hprevious prev rfl
        · have hfalse : continues previous item = false := by
            cases h : continues previous item with
            | false => rfl
            | true => exact absurd h hcont
          rw [nextMembership_eq_head_of_not_continues previous item hfalse]
          exact hitem
      rcases hm with rfl | htail
      · exact hcurrent
      · exact ih (some (previousOf item (nextMembership previous item))) hrest
          (fun prev hprev => by cases hprev; exact hcurrent) membership htail

private theorem previousFresh_next
    (previous : Option Previous) (item : SyllableItem) (rest : List SyllableItem)
    (hids : ((item :: rest).map SyllableItem.id).Nodup)
    (hfresh : PreviousFresh previous (item :: rest)) :
    PreviousFresh (some (previousOf item (nextMembership previous item))) rest := by
  intro next hnext
  cases hnext
  by_cases hcont : continues previous item = true
  · cases previous with
    | none => simp [continues] at hcont
    | some prev =>
        have hnot := hfresh prev rfl
        simp only [previousOf, nextMembership, hcont, ↓reduceIte]
        intro hmem
        exact hnot (List.mem_cons_of_mem item.id hmem)
  · have hfalse : continues previous item = false := by
      cases h : continues previous item with
      | false => rfl
      | true => exact absurd h hcont
    rw [nextMembership_eq_head_of_not_continues previous item hfalse]
    exact (List.nodup_cons.mp hids).1

/-- 外部前驱参与同一目标组时，首个待派生序号；否则从零开始。 -/
private def groupStart (previous : Option Previous) (target : ElemId) : Nat :=
  match previous with
  | none => 0
  | some prev => if prev.headId = target then prev.memberIndex + 1 else 0

private theorem deriveGroupsFrom_contiguous_indices
    (previous : Option Previous) (notes : List SyllableItem)
    (hids : (notes.map SyllableItem.id).Nodup) (hfresh : PreviousFresh previous notes)
    (target : ElemId) :
    ((deriveGroupsFrom previous notes).filter
      (fun membership => decide (membership.headId = target))).map Membership.memberIndex =
      List.range' (groupStart previous target)
        ((deriveGroupsFrom previous notes).filter
          (fun membership => decide (membership.headId = target))).length := by
  induction notes generalizing previous with
  | nil => rfl
  | cons item rest ih =>
      let current := nextMembership previous item
      change (((current :: deriveGroupsFrom (some (previousOf item current)) rest).filter
        (fun membership => decide (membership.headId = target))).map Membership.memberIndex =
        List.range' (groupStart previous target)
          ((current :: deriveGroupsFrom (some (previousOf item current)) rest).filter
            (fun membership => decide (membership.headId = target))).length)
      have hnextFresh : PreviousFresh (some (previousOf item current)) rest :=
        previousFresh_next previous item rest hids hfresh
      have hi := ih (some (previousOf item current)) (List.nodup_cons.mp hids).2 hnextFresh
      by_cases hmatch : current.headId = target
      · simp only [List.filter_cons, decide_eq_true hmatch, ↓reduceIte,
          List.map_cons, List.length_cons]
        have hnext : groupStart (some (previousOf item current)) target =
            current.memberIndex + 1 := by
          simp [groupStart, previousOf, hmatch]
        rw [hnext] at hi
        by_cases hcont : continues previous item = true
        · cases previous with
          | none => simp [continues] at hcont
          | some prev =>
              have hcurr : current =
                  { id := item.id
                    headId := prev.headId
                    memberIndex := prev.memberIndex + 1
                    isContinuation := true } := by
                simp [current, nextMembership, hcont]
              have htarget : prev.headId = target := by
                rw [hcurr] at hmatch
                exact hmatch
              have hstart : groupStart (some prev) target = current.memberIndex := by
                rw [hcurr]
                simp [groupStart, htarget]
              rw [hstart, hi]
              rfl
        · have hfalse : continues previous item = false := by
            cases h : continues previous item with
            | false => rfl
            | true => exact absurd h hcont
          have hcurr : current = headMembership item :=
            nextMembership_eq_head_of_not_continues previous item hfalse
          have htarget : item.id = target := by
            rw [hcurr] at hmatch
            exact hmatch
          have hstart : groupStart previous target = current.memberIndex := by
            rw [hcurr]
            cases previous with
            | none => rfl
            | some prev =>
                by_cases hp : prev.headId = target
                · have hnot := hfresh prev rfl
                  exfalso
                  apply hnot
                  simp [hp, htarget]
                · simp [groupStart, hp, headMembership]
          rw [hstart, hi]
          rfl
      · simp only [List.filter_cons, decide_eq_false hmatch, Bool.false_eq_true, ↓reduceIte]
        by_cases hcont : continues previous item = true
        · cases previous with
          | none => simp [continues] at hcont
          | some prev =>
              have hcurr : current =
                  { id := item.id
                    headId := prev.headId
                    memberIndex := prev.memberIndex + 1
                    isContinuation := true } := by
                simp [current, nextMembership, hcont]
              have htarget : prev.headId ≠ target := by
                rw [hcurr] at hmatch
                exact hmatch
              have hstart : groupStart (some prev) target = 0 := by
                simp [groupStart, htarget]
              have hnext : groupStart (some (previousOf item current)) target = 0 := by
                simp [groupStart, previousOf, hcurr, htarget]
              rw [hnext] at hi
              simpa only [hstart] using hi
        · have hfalse : continues previous item = false := by
            cases h : continues previous item with
            | false => rfl
            | true => exact absurd h hcont
          have hcurr : current = headMembership item :=
            nextMembership_eq_head_of_not_continues previous item hfalse
          have htarget : item.id ≠ target := by
            rw [hcurr] at hmatch
            exact hmatch
          have hnext : groupStart (some (previousOf item current)) target = 0 := by
            simp [groupStart, previousOf, hcurr, headMembership, htarget]
          rw [hnext] at hi
          cases previous with
          | none => exact hi
          | some prev =>
              by_cases hp : prev.headId = target
              · have habsent : target ∉ rest.map SyllableItem.id := by
                  intro hmem
                  have hnot := hfresh prev rfl
                  apply hnot
                  rw [hp]
                  exact List.mem_cons_of_mem item.id hmem
                have hpreviousNext : ∀ next, some (previousOf item current) = some next →
                    next.headId ≠ target := by
                  intro next hnextEq
                  cases hnextEq
                  exact hmatch
                have hnone := deriveGroupsFrom_headId_not_mem
                  (some (previousOf item current)) rest target habsent hpreviousNext
                have hfilter : (deriveGroupsFrom (some (previousOf item current)) rest).filter
                    (fun membership => decide (membership.headId = target)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro membership hm
                  simp [hnone membership hm]
                simp [hfilter]
              · have hstart : groupStart (some prev) target = 0 := by
                  simp [groupStart, hp]
                simpa only [hstart] using hi

/-- 同一 `headId` 的组成员按原序投影后，序号严格等于 `List.range k`。
输入 ID 无重保证不同时间的两个组不会因同名 ID 被错误拼接。 -/
theorem deriveGroups_contiguous_indices
    (notes : List SyllableItem) (hids : (notes.map SyllableItem.id).Nodup) (target : ElemId) :
    ((deriveGroups notes).filter
      (fun membership => decide (membership.headId = target))).map Membership.memberIndex =
      List.range ((deriveGroups notes).filter
        (fun membership => decide (membership.headId = target))).length := by
  have hfresh : PreviousFresh none notes := by
    intro prev hprev
    cases hprev
  have h := deriveGroupsFrom_contiguous_indices none notes hids hfresh target
  simpa only [deriveGroups, groupStart, List.range_eq_range'] using h

end NeumeCore
