import NeumeCore.SVS.Windowing

/-!
# NeumeCore.WindowingLaws

D2：分窗守恒、覆盖、切分几何、编辑局部性，以及 Pure-FP 风格重放与
健全缓存的等价律。这里证明的是既定分窗语义下的增量正确性，不是整轨声学等价。
-/

set_option autoImplicit false

namespace NeumeCore

open Windowing

-- ============================================================
-- 1. 稳定排序与音符守恒
-- ============================================================

private theorem insertByStart_permutation (note : NoteSpan) :
    ∀ notes : List NoteSpan, (insertByStart note notes).Perm (note :: notes) := by
  intro notes
  induction notes with
  | nil => exact List.Perm.refl _
  | cons current rest ih =>
      by_cases hle : note.startTick ≤ current.startTick
      · simp [insertByStart, hle]
      · simp only [insertByStart, hle, ↓reduceIte]
        exact (List.Perm.cons current ih).trans (List.Perm.swap note current rest)

/-- 稳定排序只改变排列，不丢失或复制音符。 -/
theorem sortByStart_permutation : ∀ notes : List NoteSpan, (sortByStart notes).Perm notes := by
  intro notes
  induction notes with
  | nil => exact List.Perm.refl _
  | cons note rest ih =>
      exact (insertByStart_permutation note (sortByStart rest)).trans (List.Perm.cons note ih)

private theorem mergeSpans_flat_notes (threshold : Nat) :
    ∀ notes : List NoteSpan,
      (mergeSpans threshold notes).flatMap ContentBlock.notes = notes := by
  intro notes
  induction notes with
  | nil => rfl
  | cons note rest ih =>
      cases hmerged : mergeSpans threshold rest with
      | nil =>
          have hrest : rest = [] := by
            rw [← ih, hmerged]
            rfl
          subst rest
          rfl
      | cons next blocks =>
          have htail : next.notes ++ blocks.flatMap ContentBlock.notes = rest := by
            rw [← ih, hmerged]
            rfl
          by_cases hgap : next.startTick - note.endTick < threshold
          · simp [mergeSpans, hmerged, hgap, prependToBlock, htail]
          · simp [mergeSpans, hmerged, hgap, blockOf, htail]

private theorem ownPair_left_notes (threshold beat : Nat) (left right : ContentBlock) :
    (ownPair threshold beat left right).1.notes = left.notes := by
  unfold ownPair
  split <;> split <;> rfl

private theorem ownPair_right_notes (threshold beat : Nat) (left right : ContentBlock) :
    (ownPair threshold beat left right).2.notes = right.notes := by
  unfold ownPair
  split <;> split <;> rfl

private theorem ownershipLoop_flat_notes (threshold beat : Nat) (left : ContentBlock) :
    ∀ rest : List ContentBlock,
      (ownershipLoop threshold beat left rest).flatMap ContentBlock.notes =
        left.notes ++ rest.flatMap ContentBlock.notes := by
  intro rest
  induction rest generalizing left with
  | nil => rfl
  | cons right rest ih =>
      simp only [ownershipLoop, List.flatMap_cons]
      rw [ownPair_left_notes, ih, ownPair_right_notes]

private theorem applyCutOwnership_flat_notes (threshold beat : Nat) :
    ∀ blocks : List ContentBlock,
      (applyCutOwnership threshold beat blocks).flatMap ContentBlock.notes =
        blocks.flatMap ContentBlock.notes := by
  intro blocks
  cases blocks with
  | nil => rfl
  | cons first rest => exact ownershipLoop_flat_notes threshold beat first rest

/-- 内部块精确保持音符及其顺序。 -/
theorem splitBlocksSorted_flat_notes (beat : Nat) (notes : List NoteSpan) :
    (splitBlocksSorted beat notes).flatMap ContentBlock.notes = notes := by
  unfold splitBlocksSorted
  rw [applyCutOwnership_flat_notes, mergeSpans_flat_notes]

/-- 完整分窗是输入音符的置换；排序不会导致漏渲或重复渲染。 -/
theorem splitBlocks_notes_permutation (beat : Nat) (notes : List NoteSpan) :
    ((splitBlocks beat notes).flatMap ContentBlock.notes).Perm notes := by
  unfold splitBlocks
  rw [splitBlocksSorted_flat_notes]
  exact sortByStart_permutation notes

private theorem flatMap_toWindow (blocks : List ContentBlock) :
    (blocks.map toWindow).flatMap Window.noteIds =
      (blocks.flatMap ContentBlock.notes).map NoteSpan.id := by
  induction blocks with
  | nil => rfl
  | cons block rest ih => simp [toWindow, ih, List.map_append]

/-- 已排序输入的窗口 ID 投影逐位守恒。 -/
theorem splitSorted_noteIds_partition (beat : Nat) (notes : List NoteSpan) :
    (splitSorted beat notes).flatMap Window.noteIds = notes.map NoteSpan.id := by
  unfold splitSorted
  rw [flatMap_toWindow, splitBlocksSorted_flat_notes]

/-- 完整窗口 ID 投影是原输入 ID 的置换。 -/
theorem split_noteIds_permutation (beat : Nat) (notes : List NoteSpan) :
    ((split beat notes).flatMap Window.noteIds).Perm (notes.map NoteSpan.id) := by
  unfold split
  rw [flatMap_toWindow]
  exact (splitBlocks_notes_permutation beat notes).map NoteSpan.id

/-- 输入 ID 无重时，输出窗口列表中的 ID 仍无重，即每音符恰落入一个窗口。 -/
theorem split_noteIds_nodup (beat : Nat) (notes : List NoteSpan)
    (hids : (notes.map NoteSpan.id).Nodup) :
    ((split beat notes).flatMap Window.noteIds).Nodup :=
  (split_noteIds_permutation beat notes).nodup_iff.mpr hids

-- ============================================================
-- 2. 空拍归属不交叉，三拍阈值与死区几何
-- ============================================================

/-- 列表中每一对相邻窗口均不交叉，允许半开区间端点贴接。 -/
def AdjacentDisjoint : List ContentBlock → Prop
  | [] | [_] => True
  | left :: right :: rest =>
      left.endTick ≤ right.startTick ∧ AdjacentDisjoint (right :: rest)

private theorem ownPair_disjoint (threshold beat : Nat) (left right : ContentBlock) :
    (ownPair threshold beat left right).1.endTick ≤
      (ownPair threshold beat left right).2.startTick := by
  unfold ownPair
  split <;> split <;> dsimp
  all_goals omega

private theorem ownPair_left_start (threshold beat : Nat) (left right : ContentBlock) :
    (ownPair threshold beat left right).1.startTick = left.startTick := by
  unfold ownPair
  split <;> split <;> rfl

private theorem ownPair_right_end (threshold beat : Nat) (left right : ContentBlock) :
    (ownPair threshold beat left right).2.endTick = right.endTick := by
  unfold ownPair
  split <;> split <;> rfl

private theorem ownershipLoop_disjoint (threshold beat : Nat) (left : ContentBlock) :
    ∀ rest : List ContentBlock, AdjacentDisjoint (ownershipLoop threshold beat left rest) := by
  intro rest
  induction rest generalizing left with
  | nil => exact True.intro
  | cons right rest ih =>
      cases rest with
      | nil =>
          simp only [ownershipLoop, AdjacentDisjoint]
          exact ⟨ownPair_disjoint threshold beat left right, True.intro⟩
      | cons next rest =>
          simp only [ownershipLoop, AdjacentDisjoint]
          constructor
          · simpa only [ownPair_left_start] using ownPair_disjoint threshold beat left right
          · exact ih (ownPair threshold beat left right).2

/-- 空拍归属后的任意相邻内部块均不交叉，中点分支也保持该性质。 -/
theorem applyCutOwnership_disjoint (threshold beat : Nat) (blocks : List ContentBlock) :
    AdjacentDisjoint (applyCutOwnership threshold beat blocks) := by
  cases blocks with
  | nil => exact True.intro
  | cons first rest => exact ownershipLoop_disjoint threshold beat first rest

/-- 最终窗口的相邻区间不交叉。 -/
theorem splitBlocksSorted_disjoint (beat : Nat) (notes : List NoteSpan) :
    AdjacentDisjoint (splitBlocksSorted beat notes) :=
  applyCutOwnership_disjoint (3 * beat) beat (mergeSpans (3 * beat) notes)

/-- 达到切分阈值的块精确执行前 1 后 2 拍归属，且正常输入不会触发中点校正。 -/
theorem ownPair_cut_geometry (beat : Nat) (left right : ContentBlock)
    (hbeat : 0 < beat) (hcut : 3 * beat ≤ right.startTick - left.endTick) :
    (ownPair (3 * beat) beat left right).1.endTick = left.endTick + beat ∧
      (ownPair (3 * beat) beat left right).2.startTick = right.startTick - 2 * beat ∧
      left.endTick + beat ≤ right.startTick - 2 * beat := by
  have hnoCross : ¬ left.endTick + beat > right.startTick - 2 * beat := by
    omega
  simp [ownPair, hcut, hnoCross]
  omega

/-- 恰好三拍时两窗贴接；更长空隙的剩余部分是严格死区。 -/
theorem ownPair_dead_zone (beat : Nat) (left right : ContentBlock)
    (hbeat : 0 < beat) (hgap : 3 * beat < right.startTick - left.endTick) :
    (ownPair (3 * beat) beat left right).1.endTick <
      (ownPair (3 * beat) beat left right).2.startTick ∧
    (ownPair (3 * beat) beat left right).2.startTick -
        (ownPair (3 * beat) beat left right).1.endTick =
      right.startTick - left.endTick - 3 * beat := by
  have hcut : 3 * beat ≤ right.startTick - left.endTick := Nat.le_of_lt hgap
  rcases ownPair_cut_geometry beat left right hbeat hcut with ⟨hend, hstart, _⟩
  rw [hend, hstart]
  omega

-- ============================================================
-- 3. 内容编辑与固定切分下的局部性
-- ============================================================

/-- 歌词、音高、pin 等内容编辑只要不改变 ID/tick 投影，分窗逐位不变。 -/
theorem splitBy_content_edit_invariant {Content : Type}
    (toSpanOld toSpanNew : Content → NoteSpan) (beat : Nat) (contents : List Content)
    (hspans : ∀ content ∈ contents, toSpanOld content = toSpanNew content) :
    splitBy toSpanOld beat contents = splitBy toSpanNew beat contents := by
  have hmap : contents.map toSpanOld = contents.map toSpanNew := List.map_congr_left hspans
  unfold splitBy
  rw [hmap]

private theorem sorted_tail (note : NoteSpan) (rest : List NoteSpan)
    (hsorted : SortedNonOverlapping (note :: rest)) : SortedNonOverlapping rest := by
  constructor
  · intro item hitem
    exact hsorted.1 item (List.mem_cons_of_mem note hitem)
  · exact (List.pairwise_cons.mp hsorted.2).2

private theorem sorted_drop_left (left : List NoteSpan) (leftLast rightFirst : NoteSpan)
    (rightRest : List NoteSpan) :
    SortedNonOverlapping (left ++ leftLast :: rightFirst :: rightRest) →
      SortedNonOverlapping (rightFirst :: rightRest) := by
  induction left with
  | nil => intro hsorted; exact sorted_tail leftLast (rightFirst :: rightRest) hsorted
  | cons first left ih =>
      intro hsorted
      exact ih (sorted_tail first (left ++ leftLast :: rightFirst :: rightRest) hsorted)

private theorem sorted_head_valid (note : NoteSpan) (rest : List NoteSpan)
    (hsorted : SortedNonOverlapping (note :: rest)) : NoteSpan.Valid note :=
  hsorted.1 note (by simp)

private theorem sorted_head_end_le (note right : NoteSpan) (rest : List NoteSpan)
    (hsorted : SortedNonOverlapping (note :: right :: rest)) : note.endTick ≤ right.startTick :=
  (List.pairwise_cons.mp hsorted.2).1 right (by simp)

private theorem mergeSpans_cons_ne_nil (threshold : Nat) (note : NoteSpan)
    (rest : List NoteSpan) : mergeSpans threshold (note :: rest) ≠ [] := by
  cases hrest : mergeSpans threshold rest with
  | nil => simp [mergeSpans, hrest]
  | cons next blocks =>
      simp only [mergeSpans, hrest]
      split <;> simp

private theorem mergeSpans_cons_head_start (threshold : Nat) (note : NoteSpan)
    (rest : List NoteSpan) (hsorted : SortedNonOverlapping (note :: rest)) :
    ∀ next blocks, mergeSpans threshold (note :: rest) = next :: blocks →
      next.startTick = note.startTick := by
  induction rest generalizing note with
  | nil =>
      intro next blocks hmerge
      simp only [mergeSpans, List.cons.injEq] at hmerge
      rcases hmerge with ⟨hnext, _⟩
      subst next
      rfl
  | cons right rest ih =>
      intro next blocks hmerge
      have htail := sorted_tail note (right :: rest) hsorted
      cases hrest : mergeSpans threshold (right :: rest) with
      | nil => exact absurd hrest (mergeSpans_cons_ne_nil threshold right rest)
      | cons nextTail blocksTail =>
          have hnext : nextTail.startTick = right.startTick :=
            ih right htail nextTail blocksTail hrest
          have hvalid := sorted_head_valid note (right :: rest) hsorted
          have habut := sorted_head_end_le note right rest hsorted
          have hle : note.startTick ≤ right.startTick := by
            unfold NoteSpan.Valid at hvalid
            omega
          rw [mergeSpans, hrest] at hmerge
          by_cases hgap : nextTail.startTick - note.endTick < threshold
          · simp only [hgap, ↓reduceIte, List.cons.injEq] at hmerge
            rcases hmerge with ⟨hhead, _⟩
            subst next
            simp [prependToBlock, hnext, Nat.min_eq_left hle]
          · simp only [hgap, ↓reduceIte, List.cons.injEq] at hmerge
            rcases hmerge with ⟨hhead, _⟩
            subst next
            rfl

/-- merge 在一个人为保留的大空隙处可分解，后续内容不会反向影响前面的块。 -/
theorem mergeSpans_append_of_cut (threshold : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hright : SortedNonOverlapping (rightFirst :: rightRest))
    (hcut : threshold ≤ rightFirst.startTick - leftLast.endTick) :
    mergeSpans threshold (left ++ leftLast :: rightFirst :: rightRest) =
      mergeSpans threshold (left ++ [leftLast]) ++
        mergeSpans threshold (rightFirst :: rightRest) := by
  induction left with
  | nil =>
      cases hrightBlocks : mergeSpans threshold (rightFirst :: rightRest) with
      | nil =>
          exact absurd hrightBlocks (mergeSpans_cons_ne_nil threshold rightFirst rightRest)
      | cons next blocks =>
          have hnext := mergeSpans_cons_head_start threshold rightFirst rightRest hright
            next blocks hrightBlocks
          have hcut' : threshold ≤ next.startTick - leftLast.endTick := by
            rw [hnext]
            exact hcut
          simp only [List.nil_append]
          rw [mergeSpans, hrightBlocks]
          simp [mergeSpans, hcut', blockOf]
  | cons first left ih =>
      cases hleftBlocks : mergeSpans threshold (left ++ [leftLast]) with
      | nil =>
          have hnotes := mergeSpans_flat_notes threshold (left ++ [leftLast])
          rw [hleftBlocks] at hnotes
          simp at hnotes
      | cons block blocks =>
          cases hrightBlocks : mergeSpans threshold (rightFirst :: rightRest) with
          | nil =>
              exact absurd hrightBlocks (mergeSpans_cons_ne_nil threshold rightFirst rightRest)
          | cons next rightBlocks =>
              have hnext := mergeSpans_cons_head_start threshold rightFirst rightRest hright
                next rightBlocks hrightBlocks
              have hcut' : threshold ≤ next.startTick - leftLast.endTick := by
                rw [hnext]
                exact hcut
              cases blocks with
              | nil =>
                  by_cases hgap : block.startTick - first.endTick < threshold
                  · simp only [List.cons_append]
                    rw [mergeSpans, ih, hleftBlocks, hrightBlocks]
                    simp [mergeSpans, hleftBlocks, hgap]
                  · simp only [List.cons_append]
                    rw [mergeSpans, ih, hleftBlocks, hrightBlocks]
                    simp [mergeSpans, hleftBlocks, hgap]
              | cons blockNext blockRest =>
                  by_cases hgap : block.startTick - first.endTick < threshold
                  · simp only [List.cons_append]
                    rw [mergeSpans, ih, hleftBlocks, hrightBlocks]
                    simp [mergeSpans, hleftBlocks, hgap]
                  · simp only [List.cons_append]
                    rw [mergeSpans, ih, hleftBlocks, hrightBlocks]
                    simp [mergeSpans, hleftBlocks, hgap]

-- ============================================================
-- 4. 窗口包络：归属只扩展有效区间，不裁掉音符
-- ============================================================

/-- 一个块完整包络指定音符的半开区间。 -/
def Covers (block : ContentBlock) (note : NoteSpan) : Prop :=
  block.startTick ≤ note.startTick ∧ note.endTick ≤ block.endTick

/-- 输出块相对源块只向外扩展，原音符列表不变由另外的守恒律给出。 -/
def Expands (output source : ContentBlock) : Prop :=
  output.startTick ≤ source.startTick ∧ source.endTick ≤ output.endTick

private theorem mergeSpans_covers (threshold : Nat) :
    ∀ (notes : List NoteSpan) (block : ContentBlock),
      block ∈ mergeSpans threshold notes →
        ∀ note ∈ block.notes, Covers block note := by
  intro notes
  induction notes with
  | nil => intro block hblock; cases hblock
  | cons current rest ih =>
      intro block hblock
      cases hrest : mergeSpans threshold rest with
      | nil =>
          simp [mergeSpans, hrest, blockOf] at hblock
          subst block
          intro note hnote
          simp at hnote
          subst note
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons next blocks =>
          have hnextmem : next ∈ mergeSpans threshold rest := by
            rw [hrest]
            simp
          by_cases hgap : next.startTick - current.endTick < threshold
          · rw [mergeSpans, hrest] at hblock
            simp only [hgap, ↓reduceIte, List.mem_cons] at hblock
            rcases hblock with rfl | hblock
            · intro note hnote
              change note ∈ current :: next.notes at hnote
              simp only [List.mem_cons] at hnote
              rcases hnote with rfl | hnote
              · exact ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩
              · have hc := ih next hnextmem note hnote
                exact ⟨Nat.le_trans (Nat.min_le_right _ _) hc.1,
                  Nat.le_trans hc.2 (Nat.le_max_right _ _)⟩
            · exact ih block (by rw [hrest]; exact List.mem_cons_of_mem next hblock)
          · rw [mergeSpans, hrest] at hblock
            simp only [hgap, ↓reduceIte, List.mem_cons] at hblock
            rcases hblock with rfl | hblock
            · intro note hnote
              simp [blockOf] at hnote
              subst note
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            · exact ih block (by rw [hrest]; simpa only [List.mem_cons] using hblock)

private theorem mergeSpans_cons_head_mem (threshold : Nat) (note : NoteSpan)
    (rest : List NoteSpan) : ∀ next blocks,
      mergeSpans threshold (note :: rest) = next :: blocks → note ∈ next.notes := by
  induction rest generalizing note with
  | nil =>
      intro next blocks hmerge
      simp only [mergeSpans, List.cons.injEq] at hmerge
      rcases hmerge with ⟨hhead, _⟩
      subst next
      simp [blockOf]
  | cons right rest ih =>
      intro next blocks hmerge
      cases hrest : mergeSpans threshold (right :: rest) with
      | nil => exact absurd hrest (mergeSpans_cons_ne_nil threshold right rest)
      | cons nextTail blocksTail =>
          rw [mergeSpans, hrest] at hmerge
          by_cases hgap : nextTail.startTick - note.endTick < threshold
          · simp only [hgap, ↓reduceIte, List.cons.injEq] at hmerge
            rcases hmerge with ⟨hhead, _⟩
            subst next
            simp [prependToBlock]
          · simp only [hgap, ↓reduceIte, List.cons.injEq] at hmerge
            rcases hmerge with ⟨hhead, _⟩
            subst next
            simp [blockOf]

private theorem mergeSpans_disjoint (threshold : Nat) :
    ∀ notes : List NoteSpan, SortedNonOverlapping notes →
      AdjacentDisjoint (mergeSpans threshold notes) := by
  intro notes
  induction notes with
  | nil => intro _; exact True.intro
  | cons current rest ih =>
      intro hsorted
      have htail := sorted_tail current rest hsorted
      have hdisjoint := ih htail
      cases hrest : mergeSpans threshold rest with
      | nil =>
          simp [mergeSpans, hrest, AdjacentDisjoint]
      | cons next blocks =>
          cases rest with
          | nil => simp [mergeSpans] at hrest
          | cons right rightRest =>
              have hnextStart := mergeSpans_cons_head_start threshold right rightRest htail
                next blocks hrest
              have hrightMem := mergeSpans_cons_head_mem threshold right rightRest next blocks hrest
              have hrightCover := mergeSpans_covers threshold (right :: rightRest) next
                (by rw [hrest]; simp) right hrightMem
              have hvalidRight := sorted_head_valid right rightRest htail
              have habut := sorted_head_end_le current right rightRest hsorted
              have hcurrentEnd : current.endTick ≤ next.endTick := by
                unfold NoteSpan.Valid at hvalidRight
                unfold Covers at hrightCover
                omega
              cases blocks with
              | nil =>
                  rw [mergeSpans, hrest]
                  by_cases hgap : next.startTick - current.endTick < threshold
                  · simp [hgap, AdjacentDisjoint]
                  · simp only [hgap, ↓reduceIte, AdjacentDisjoint]
                    exact ⟨by
                      change current.endTick ≤ next.startTick
                      rw [hnextStart]
                      exact habut, True.intro⟩
              | cons blockNext blockRest =>
                  rw [hrest] at hdisjoint
                  have htailPair : next.endTick ≤ blockNext.startTick := hdisjoint.1
                  rw [mergeSpans, hrest]
                  by_cases hgap : next.startTick - current.endTick < threshold
                  · simp only [hgap, ↓reduceIte, AdjacentDisjoint]
                    constructor
                    · simp only [prependToBlock]
                      have hmax : max current.endTick next.endTick = next.endTick :=
                        Nat.max_eq_right hcurrentEnd
                      rw [hmax]
                      exact htailPair
                    · exact hdisjoint.2
                  · simp only [hgap, ↓reduceIte, AdjacentDisjoint]
                    constructor
                    · change current.endTick ≤ next.startTick
                      rw [hnextStart]
                      exact habut
                    · exact hdisjoint

private theorem ownPair_left_expands (threshold beat : Nat) (left right : ContentBlock)
    (hsep : left.endTick ≤ right.startTick) :
    Expands (ownPair threshold beat left right).1 left := by
  unfold ownPair
  split <;> split <;> dsimp
  all_goals unfold Expands
  all_goals constructor
  all_goals try dsimp
  all_goals omega

private theorem ownPair_right_expands (threshold beat : Nat) (left right : ContentBlock)
    (hsep : left.endTick ≤ right.startTick) :
    Expands (ownPair threshold beat left right).2 right := by
  unfold ownPair
  split <;> split <;> dsimp
  all_goals unfold Expands
  all_goals constructor
  all_goals try dsimp
  all_goals omega

private theorem ownershipLoop_expands (threshold beat : Nat) (left : ContentBlock) :
    ∀ rest : List ContentBlock, AdjacentDisjoint (left :: rest) →
      ∀ output ∈ ownershipLoop threshold beat left rest,
        ∃ source ∈ left :: rest, output.notes = source.notes ∧ Expands output source := by
  intro rest
  induction rest generalizing left with
  | nil =>
      intro _ output houtput
      simp [ownershipLoop] at houtput
      subst output
      exact ⟨left, by simp, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons right rest ih =>
      intro hsep output houtput
      have htail : AdjacentDisjoint ((ownPair threshold beat left right).2 :: rest) := by
        cases rest with
        | nil => exact True.intro
        | cons next rest =>
            exact ⟨by simpa only [ownPair_right_end] using hsep.2.1, hsep.2.2⟩
      rw [ownershipLoop] at houtput
      simp only [List.mem_cons] at houtput
      rcases houtput with rfl | houtput
      · exact ⟨left, by simp, ownPair_left_notes threshold beat left right,
          ownPair_left_expands threshold beat left right hsep.1⟩
      · have hrec := ih (ownPair threshold beat left right).2 htail output houtput
        rcases hrec with ⟨source, hsource, hnotes, hexpands⟩
        simp only [List.mem_cons] at hsource
        rcases hsource with rfl | hsource
        · refine ⟨right, by simp, hnotes.trans (ownPair_right_notes threshold beat left right), ?_⟩
          have hrightExpands := ownPair_right_expands threshold beat left right hsep.1
          unfold Expands at hexpands hrightExpands ⊢
          omega
        · exact ⟨source, by simp [hsource], hnotes, hexpands⟩

/-- 最终每个内部块都完整包络自己拥有的全部原音符。 -/
theorem splitBlocksSorted_covers (beat : Nat) (notes : List NoteSpan)
    (hsorted : SortedNonOverlapping notes) :
    ∀ block ∈ splitBlocksSorted beat notes, ∀ note ∈ block.notes, Covers block note := by
  intro block hblock note hnote
  unfold splitBlocksSorted at hblock
  have hmergeSep := mergeSpans_disjoint (3 * beat) notes hsorted
  cases hblocks : mergeSpans (3 * beat) notes with
  | nil =>
      rw [hblocks] at hblock
      simp [applyCutOwnership] at hblock
  | cons first rest =>
      rw [hblocks] at hblock hmergeSep
      have hsource := ownershipLoop_expands (3 * beat) beat first rest hmergeSep block hblock
      rcases hsource with ⟨source, hsourceMem, hnotes, hexpands⟩
      have hc := mergeSpans_covers (3 * beat) notes source (by rw [hblocks]; exact hsourceMem)
        note (by rw [← hnotes]; exact hnote)
      unfold Expands at hexpands
      unfold Covers at hc ⊢
      omega

-- ============================================================
-- 5. 固定切分的前缀/后缀局部性
-- ============================================================

/-- 相邻块之间保留至少 `threshold` 的原始空隙。 -/
def AdjacentCut (threshold : Nat) : List ContentBlock → Prop
  | [] | [_] => True
  | left :: right :: rest =>
      left.endTick + threshold ≤ right.startTick ∧ AdjacentCut threshold (right :: rest)

private theorem mergeSpans_cutSeparated (threshold : Nat) :
    ∀ notes : List NoteSpan, SortedNonOverlapping notes →
      AdjacentCut threshold (mergeSpans threshold notes) := by
  intro notes
  induction notes with
  | nil => intro _; exact True.intro
  | cons current rest ih =>
      intro hsorted
      have htail := sorted_tail current rest hsorted
      have hcuts := ih htail
      cases hrest : mergeSpans threshold rest with
      | nil => simp [mergeSpans, hrest, AdjacentCut]
      | cons next blocks =>
          cases rest with
          | nil => simp [mergeSpans] at hrest
          | cons right rightRest =>
              have hnextStart := mergeSpans_cons_head_start threshold right rightRest htail
                next blocks hrest
              have hrightMem := mergeSpans_cons_head_mem threshold right rightRest next blocks hrest
              have hrightCover := mergeSpans_covers threshold (right :: rightRest) next
                (by rw [hrest]; simp) right hrightMem
              have hvalidRight := sorted_head_valid right rightRest htail
              have habut := sorted_head_end_le current right rightRest hsorted
              have hcurrentEnd : current.endTick ≤ next.endTick := by
                unfold NoteSpan.Valid at hvalidRight
                unfold Covers at hrightCover
                omega
              cases blocks with
              | nil =>
                  rw [mergeSpans, hrest]
                  by_cases hgap : next.startTick - current.endTick < threshold
                  · simp [hgap, AdjacentCut]
                  · simp only [hgap, ↓reduceIte, AdjacentCut]
                    exact ⟨by
                      change current.endTick + threshold ≤ next.startTick
                      rw [hnextStart]
                      omega, True.intro⟩
              | cons blockNext blockRest =>
                  rw [hrest] at hcuts
                  have htailCut : next.endTick + threshold ≤ blockNext.startTick := hcuts.1
                  rw [mergeSpans, hrest]
                  by_cases hgap : next.startTick - current.endTick < threshold
                  · simp only [hgap, ↓reduceIte, AdjacentCut]
                    constructor
                    · simp only [prependToBlock]
                      rw [Nat.max_eq_right hcurrentEnd]
                      exact htailCut
                    · exact hcuts.2
                  · simp only [hgap, ↓reduceIte, AdjacentCut]
                    constructor
                    · change current.endTick + threshold ≤ next.startTick
                      rw [hnextStart]
                      omega
                    · exact hcuts

/-- 切分后缀无论如何变化，直到紧邻右块之前的全部已归属前缀逐位不变。 -/
theorem ownershipLoop_prefix_local (threshold beat : Nat) (left : ContentBlock)
    (before : List ContentBlock) (right : ContentBlock) (suffix : List ContentBlock) :
    (ownershipLoop threshold beat left (before ++ right :: suffix)).take (before.length + 1) =
      (ownershipLoop threshold beat left (before ++ [right])).take (before.length + 1) := by
  induction before generalizing left with
  | nil => rfl
  | cons first rest ih =>
      simp only [List.cons_append, ownershipLoop, List.length_cons, List.take_succ_cons]
      rw [ih]

private theorem ownPair_right_of_cut (beat : Nat) (left right : ContentBlock)
    (hbeat : 0 < beat) (hcut : left.endTick + 3 * beat ≤ right.startTick) :
    (ownPair (3 * beat) beat left right).2 =
      { right with startTick := right.startTick - 2 * beat } := by
  have hcut' : 3 * beat ≤ right.startTick - left.endTick := by omega
  have hnoCross : ¬ left.endTick + beat > right.startTick - 2 * beat := by omega
  simp [ownPair, hcut', hnoCross]

private theorem adjacentCut_ownPair_right (threshold beat : Nat) (left right : ContentBlock)
    (rest : List ContentBlock) (hcuts : AdjacentCut threshold (left :: right :: rest)) :
    AdjacentCut threshold ((ownPair threshold beat left right).2 :: rest) := by
  cases rest with
  | nil => exact True.intro
  | cons next rest =>
      exact ⟨by simpa only [ownPair_right_end] using hcuts.2.1, hcuts.2.2⟩

/-- 在保持三拍切分的前提下，右块及其后缀不依赖左前缀的内容。 -/
theorem ownershipLoop_suffix_local (beat : Nat) (hbeat : 0 < beat) (left : ContentBlock)
    (before : List ContentBlock) (right : ContentBlock) (suffix : List ContentBlock)
    (hcuts : AdjacentCut (3 * beat) (left :: before ++ right :: suffix)) :
    (ownershipLoop (3 * beat) beat left (before ++ right :: suffix)).drop (before.length + 1) =
      ownershipLoop (3 * beat) beat { right with startTick := right.startTick - 2 * beat } suffix := by
  induction before generalizing left with
  | nil =>
      have hrightEq := ownPair_right_of_cut beat left right hbeat hcuts.1
      simp [ownershipLoop, hrightEq]
  | cons first rest ih =>
      have htail := adjacentCut_ownPair_right (3 * beat) beat left first
        (rest ++ right :: suffix) hcuts
      simp only [List.cons_append, ownershipLoop, List.length_cons, List.drop_succ_cons]
      exact ih (ownPair (3 * beat) beat left first).2 htail

/-- 良构音符归并出的块恰好在大空隙处切开，满足后缀局部性的全部前提。 -/
theorem mergeSpans_three_beat_cuts (beat : Nat) (notes : List NoteSpan)
    (hsorted : SortedNonOverlapping notes) : AdjacentCut (3 * beat) (mergeSpans (3 * beat) notes) :=
  mergeSpans_cutSeparated (3 * beat) notes hsorted

-- ============================================================
-- 6. 相邻音符的阈值刻画
-- ============================================================

private theorem mergeSpans_note_mem_input (threshold : Nat) (notes : List NoteSpan)
    (block : ContentBlock) (hblock : block ∈ mergeSpans threshold notes)
    (note : NoteSpan) (hnote : note ∈ block.notes) : note ∈ notes := by
  have hmem : note ∈ (mergeSpans threshold notes).flatMap ContentBlock.notes :=
    List.mem_flatMap.mpr ⟨block, hblock, hnote⟩
  rwa [mergeSpans_flat_notes] at hmem

private theorem mergeSpans_adjacent_same_block (threshold : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hsorted : SortedNonOverlapping (left ++ leftLast :: rightFirst :: rightRest))
    (hgap : rightFirst.startTick - leftLast.endTick < threshold) :
    ∃ block ∈ mergeSpans threshold (left ++ leftLast :: rightFirst :: rightRest),
      leftLast ∈ block.notes ∧ rightFirst ∈ block.notes := by
  induction left with
  | nil =>
      have hright := sorted_tail leftLast (rightFirst :: rightRest) hsorted
      cases hrest : mergeSpans threshold (rightFirst :: rightRest) with
      | nil => exact absurd hrest (mergeSpans_cons_ne_nil threshold rightFirst rightRest)
      | cons next blocks =>
          have hnext := mergeSpans_cons_head_start threshold rightFirst rightRest hright
            next blocks hrest
          have hgap' : next.startTick - leftLast.endTick < threshold := by
            rw [hnext]
            exact hgap
          have hrightMem := mergeSpans_cons_head_mem threshold rightFirst rightRest next blocks hrest
          refine ⟨prependToBlock leftLast next, ?_, by simp [prependToBlock], ?_⟩
          · simp only [List.nil_append]
            rw [mergeSpans, hrest]
            simp [hgap']
          · simp [prependToBlock, hrightMem]
  | cons first left ih =>
      have htail := sorted_tail first (left ++ leftLast :: rightFirst :: rightRest) hsorted
      have hrec := ih htail
      cases hmerge : mergeSpans threshold (left ++ leftLast :: rightFirst :: rightRest) with
      | nil =>
          have hnotes := mergeSpans_flat_notes threshold (left ++ leftLast :: rightFirst :: rightRest)
          rw [hmerge] at hnotes
          simp at hnotes
      | cons next blocks =>
          rw [hmerge] at hrec
          rcases hrec with ⟨target, htarget, hleftMem, hrightMem⟩
          simp only [List.mem_cons] at htarget
          by_cases hfirst : next.startTick - first.endTick < threshold
          · rcases htarget with htargetEq | htarget
            · subst target
              refine ⟨prependToBlock first next, ?_, by simp [prependToBlock, hleftMem],
                by simp [prependToBlock, hrightMem]⟩
              simp only [List.cons_append]
              rw [mergeSpans, hmerge]
              simp [hfirst]
            · refine ⟨target, ?_, hleftMem, hrightMem⟩
              simp only [List.cons_append]
              rw [mergeSpans, hmerge]
              simp [hfirst, htarget]
          · rcases htarget with htargetEq | htarget
            · subst target
              refine ⟨next, ?_, hleftMem, hrightMem⟩
              simp only [List.cons_append]
              rw [mergeSpans, hmerge]
              simp [hfirst]
            · refine ⟨target, ?_, hleftMem, hrightMem⟩
              simp only [List.cons_append]
              rw [mergeSpans, hmerge]
              simp [hfirst, htarget]

private theorem mergeSpans_adjacent_cut_blocks (threshold : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hright : SortedNonOverlapping (rightFirst :: rightRest))
    (hids : ((left ++ leftLast :: rightFirst :: rightRest).map NoteSpan.id).Nodup)
    (hcut : threshold ≤ rightFirst.startTick - leftLast.endTick) :
    ¬∃ block ∈ mergeSpans threshold (left ++ leftLast :: rightFirst :: rightRest),
      leftLast ∈ block.notes ∧ rightFirst ∈ block.notes := by
  intro hsame
  rcases hsame with ⟨block, hblock, hleftMem, hrightMem⟩
  have hdecomp := mergeSpans_append_of_cut threshold left leftLast rightFirst rightRest hright hcut
  rw [hdecomp] at hblock
  have hids' : ((left.map NoteSpan.id) ++
      (leftLast :: rightFirst :: rightRest).map NoteSpan.id).Nodup := by
    simpa only [List.map_append] using hids
  have hparts := List.nodup_append.mp hids'
  have htailNodup := hparts.2.1
  have hne : leftLast.id ≠ rightFirst.id := by
    have hnot := (List.nodup_cons.mp htailNodup).1
    intro heq
    apply hnot
    simp [heq]
  rcases List.mem_append.mp hblock with hleftBlock | hrightBlock
  · have hmem := mergeSpans_note_mem_input threshold (left ++ [leftLast]) block hleftBlock
      rightFirst hrightMem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hbefore | heq
    · have hidLeft : rightFirst.id ∈ left.map NoteSpan.id :=
        List.mem_map.mpr ⟨rightFirst, hbefore, rfl⟩
      have hidTail : rightFirst.id ∈ (leftLast :: rightFirst :: rightRest).map NoteSpan.id := by
        simp
      exact hparts.2.2 rightFirst.id hidLeft rightFirst.id hidTail rfl
    · exact hne (congrArg NoteSpan.id heq).symm
  · have hmem := mergeSpans_note_mem_input threshold (rightFirst :: rightRest) block hrightBlock
      leftLast hleftMem
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hafter
    · exact hne (congrArg NoteSpan.id heq)
    · have hnot := (List.nodup_cons.mp htailNodup).1
      apply hnot
      exact List.mem_cons_of_mem rightFirst.id
        (List.mem_map.mpr ⟨leftLast, hafter, rfl⟩)

private theorem ownershipLoop_map_notes (threshold beat : Nat) (left : ContentBlock) :
    ∀ rest : List ContentBlock,
      (ownershipLoop threshold beat left rest).map ContentBlock.notes =
        (left :: rest).map ContentBlock.notes := by
  intro rest
  induction rest generalizing left with
  | nil => rfl
  | cons right rest ih =>
      simp only [ownershipLoop, List.map_cons, ownPair_left_notes]
      rw [ih]
      simp only [List.map_cons, ownPair_right_notes]

private theorem splitBlocksSorted_map_notes (beat : Nat) (notes : List NoteSpan) :
    (splitBlocksSorted beat notes).map ContentBlock.notes =
      (mergeSpans (3 * beat) notes).map ContentBlock.notes := by
  unfold splitBlocksSorted
  cases mergeSpans (3 * beat) notes with
  | nil => rfl
  | cons first rest => exact ownershipLoop_map_notes (3 * beat) beat first rest

/-- 小空隙的相邻音符在最终分窗后仍属于同一内部块。 -/
theorem splitBlocksSorted_gap_lt_same_block (beat : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hsorted : SortedNonOverlapping (left ++ leftLast :: rightFirst :: rightRest))
    (hgap : rightFirst.startTick - leftLast.endTick < 3 * beat) :
    ∃ block ∈ splitBlocksSorted beat (left ++ leftLast :: rightFirst :: rightRest),
      leftLast ∈ block.notes ∧ rightFirst ∈ block.notes := by
  rcases mergeSpans_adjacent_same_block (3 * beat) left leftLast rightFirst rightRest hsorted hgap with
    ⟨source, hsource, hleftMem, hrightMem⟩
  have hmapped : source.notes ∈
      (splitBlocksSorted beat (left ++ leftLast :: rightFirst :: rightRest)).map ContentBlock.notes := by
    rw [splitBlocksSorted_map_notes]
    exact List.mem_map.mpr ⟨source, hsource, rfl⟩
  rcases List.mem_map.mp hmapped with ⟨block, hblock, hnotes⟩
  exact ⟨block, hblock, by rw [hnotes]; exact hleftMem, by rw [hnotes]; exact hrightMem⟩

/-- 达到阈值的相邻音符在最终分窗后不可能落在同一内部块。 -/
theorem splitBlocksSorted_gap_cut_blocks (beat : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hsorted : SortedNonOverlapping (left ++ leftLast :: rightFirst :: rightRest))
    (hids : ((left ++ leftLast :: rightFirst :: rightRest).map NoteSpan.id).Nodup)
    (hcut : 3 * beat ≤ rightFirst.startTick - leftLast.endTick) :
    ¬∃ block ∈ splitBlocksSorted beat (left ++ leftLast :: rightFirst :: rightRest),
      leftLast ∈ block.notes ∧ rightFirst ∈ block.notes := by
  intro hsame
  rcases hsame with ⟨block, hblock, hleftMem, hrightMem⟩
  have hright := sorted_drop_left left leftLast rightFirst rightRest hsorted
  have hnoSame := mergeSpans_adjacent_cut_blocks (3 * beat) left leftLast rightFirst rightRest
    hright hids hcut
  apply hnoSame
  have hmapped : block.notes ∈
      (mergeSpans (3 * beat) (left ++ leftLast :: rightFirst :: rightRest)).map ContentBlock.notes := by
    rw [← splitBlocksSorted_map_notes]
    exact List.mem_map.mpr ⟨block, hblock, rfl⟩
  rcases List.mem_map.mp hmapped with ⟨source, hsource, hnotes⟩
  exact ⟨source, hsource, by rw [hnotes]; exact hleftMem, by rw [hnotes]; exact hrightMem⟩

-- ============================================================
-- 7. 只含 ID 的最终窗口投影
-- ============================================================

private theorem note_mem_of_block (beat : Nat) (notes : List NoteSpan)
    (block : ContentBlock) (hblock : block ∈ splitBlocksSorted beat notes)
    (note : NoteSpan) (hnote : note ∈ block.notes) : note ∈ notes := by
  have hmem : note ∈ (splitBlocksSorted beat notes).flatMap ContentBlock.notes :=
    List.mem_flatMap.mpr ⟨block, hblock, hnote⟩
  rwa [splitBlocksSorted_flat_notes] at hmem

private theorem note_eq_of_id_eq (notes : List NoteSpan)
    (hids : (notes.map NoteSpan.id).Nodup) :
    ∀ left ∈ notes, ∀ right ∈ notes, left.id = right.id → left = right := by
  induction notes with
  | nil => intro left hleft; cases hleft
  | cons first rest ih =>
      have hnot := (List.nodup_cons.mp hids).1
      have htail := (List.nodup_cons.mp hids).2
      intro left hleft right hright hid
      simp only [List.mem_cons] at hleft hright
      rcases hleft with rfl | hleft <;> rcases hright with rfl | hright
      · rfl
      · exfalso
        apply hnot
        exact List.mem_map.mpr ⟨right, hright, hid.symm⟩
      · exfalso
        apply hnot
        exact List.mem_map.mpr ⟨left, hleft, hid⟩
      · exact ih htail left hleft right hright hid

/-- 最终 ID 窗口完整包络其每个原音符。 -/
theorem splitSorted_window_covers_notes (beat : Nat) (notes : List NoteSpan)
    (hsorted : SortedNonOverlapping notes) (hids : (notes.map NoteSpan.id).Nodup) :
    ∀ window ∈ splitSorted beat notes, ∀ note ∈ notes, note.id ∈ window.noteIds →
      window.startTick ≤ note.startTick ∧ note.endTick ≤ window.endTick := by
  intro window hwindow note hnote hid
  unfold splitSorted at hwindow
  rcases List.mem_map.mp hwindow with ⟨block, hblock, hwindowEq⟩
  subst window
  have hmapped : note.id ∈ block.notes.map NoteSpan.id := hid
  rcases List.mem_map.mp hmapped with ⟨owned, howned, hidEq⟩
  have hownedNotes := note_mem_of_block beat notes block hblock owned howned
  have heq := note_eq_of_id_eq notes hids owned hownedNotes note hnote hidEq
  subst owned
  exact splitBlocksSorted_covers beat notes hsorted block hblock note howned

/-- 小空隙相邻音符在最终 ID 窗口中仍同窗。 -/
theorem splitSorted_gap_lt_same_window (beat : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hsorted : SortedNonOverlapping (left ++ leftLast :: rightFirst :: rightRest))
    (hgap : rightFirst.startTick - leftLast.endTick < 3 * beat) :
    ∃ window ∈ splitSorted beat (left ++ leftLast :: rightFirst :: rightRest),
      leftLast.id ∈ window.noteIds ∧ rightFirst.id ∈ window.noteIds := by
  rcases splitBlocksSorted_gap_lt_same_block beat left leftLast rightFirst rightRest hsorted hgap with
    ⟨block, hblock, hleftMem, hrightMem⟩
  refine ⟨toWindow block, ?_, List.mem_map.mpr ⟨leftLast, hleftMem, rfl⟩,
    List.mem_map.mpr ⟨rightFirst, hrightMem, rfl⟩⟩
  exact List.mem_map.mpr ⟨block, hblock, rfl⟩

/-- 达到阈值的相邻音符在最终 ID 窗口中必分窗。 -/
theorem splitSorted_gap_cut_windows (beat : Nat) (left : List NoteSpan)
    (leftLast rightFirst : NoteSpan) (rightRest : List NoteSpan)
    (hsorted : SortedNonOverlapping (left ++ leftLast :: rightFirst :: rightRest))
    (hids : ((left ++ leftLast :: rightFirst :: rightRest).map NoteSpan.id).Nodup)
    (hcut : 3 * beat ≤ rightFirst.startTick - leftLast.endTick) :
    ¬∃ window ∈ splitSorted beat (left ++ leftLast :: rightFirst :: rightRest),
      leftLast.id ∈ window.noteIds ∧ rightFirst.id ∈ window.noteIds := by
  intro hsame
  rcases hsame with ⟨window, hwindow, hleftId, hrightId⟩
  unfold splitSorted at hwindow
  rcases List.mem_map.mp hwindow with ⟨block, hblock, hwindowEq⟩
  subst window
  rcases List.mem_map.mp hleftId with ⟨leftOwned, hleftOwned, hleftEq⟩
  rcases List.mem_map.mp hrightId with ⟨rightOwned, hrightOwned, hrightEq⟩
  have hleftNotes := note_mem_of_block beat _ block hblock leftOwned hleftOwned
  have hrightNotes := note_mem_of_block beat _ block hblock rightOwned hrightOwned
  have hleftLastMem : leftLast ∈ left ++ leftLast :: rightFirst :: rightRest := by simp
  have hrightFirstMem : rightFirst ∈ left ++ leftLast :: rightFirst :: rightRest := by simp
  have hleft := note_eq_of_id_eq _ hids leftOwned hleftNotes leftLast hleftLastMem hleftEq
  have hright := note_eq_of_id_eq _ hids rightOwned hrightNotes rightFirst hrightFirstMem hrightEq
  subst leftOwned
  subst rightOwned
  exact splitBlocksSorted_gap_cut_blocks beat left leftLast rightFirst rightRest hsorted hids hcut
    ⟨block, hblock, hleftOwned, hrightOwned⟩

-- ============================================================
-- 8. Pure-FP 重放与缓存等价
-- ============================================================

open Replay

/-- Pure-FP 抽象的重放律：完整输入和显式噪声相同，结果逐项相同。 -/
theorem pureFP_replay {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (key : RenderKey Inputs Noise) :
    render key = render key := by
  rfl

/-- 缓存未命中时，缓存路径定义上就是新鲜渲染。 -/
theorem cachedRender_miss {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (cache : Cache Inputs Noise Artifact)
    (key : RenderKey Inputs Noise) (hmiss : cache key = none) :
    cachedRender render cache key = render key := by
  simp [cachedRender, hmiss]

/-- 健全缓存的任何命中都与同 key 新鲜渲染等价。 -/
theorem cachedRender_hit_of_sound {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (cache : Cache Inputs Noise Artifact)
    (key : RenderKey Inputs Noise) (artifact : Artifact)
    (hsound : CacheSound render cache) (hhit : cache key = some artifact) :
    cachedRender render cache key = render key := by
  simp [cachedRender, hhit]
  exact (hsound key artifact hhit).symm

/-- 不论逐窗命中与否，健全缓存的批量结果与全部新鲜渲染逐项相同。 -/
theorem cachedRenderAll_eq_fresh {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (cache : Cache Inputs Noise Artifact)
    (keys : List (RenderKey Inputs Noise)) (hsound : CacheSound render cache) :
    cachedRenderAll render cache keys = keys.map render := by
  unfold cachedRenderAll
  apply List.map_congr_left
  intro key hkey
  cases hcache : cache key with
  | none => exact cachedRender_miss render cache key hcache
  | some artifact => exact cachedRender_hit_of_sound render cache key artifact hsound hcache

/-- 未受影响窗口若保持完整 key（含显式噪声），其重放制品严格不变。 -/
theorem replay_unaffected_window {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (keyOld keyNew : RenderKey Inputs Noise)
    (hkey : keyOld = keyNew) : render keyOld = render keyNew := by
  rw [hkey]

end NeumeCore
