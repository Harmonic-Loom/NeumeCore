import NeumeCore.SVS.Gestures
import NeumeCore.SVS.PinLifecycleLaws

/-!
# NeumeCore.GesturesLaws

手势降级联动定理（Batch 4）：
1. `SplitNote`：右子自动补 `melismaFlag = true` 并接续 `Syllable` 组（衔接 `deriveGroups_split_note_merges`）、界内 `scorePitchV2` 存活、`phonemeCorrespondenceV1` 组扩展触发 `:baseChanged`；
2. `MergeNotes`：`into` 保留自身内容原样、被吸收音符 pin 重定签且全部显式入 `movedPins`（墓地不增）、重定签后 `scoreRegionV1` 触发 `:baseChanged`、同槽含 `modelOutputV1` 时触发 `Lower.ambiguousOutputPins`；
3. `DragNoteAcrossTracks`：清除 `melismaFlag`、保留内容字段、源轨 pin 严格守恒地全部死进墓地且目标轨零迁移；
4. `History` 原子性：全部手势满足 `ReplayConsistent`，单边提交且一步 `undo` 精确还原。
-/

set_option autoImplicit false

namespace NeumeCore.Gestures

open NeumeCore
open NeumeCore.PinLifecycle

-- ============================================================
-- 1. SplitNote 与 Melisma / D4 联动
-- ============================================================

theorem splitNotesList_produces_abutting_melisma_pair
    (note : PinNote) (newId : ElemId) (atTick : Nat)
    (hlt1 : note.startTick < atTick) (hlt2 : atTick < note.endTick) :
    splitNotesList note.id newId atTick [note] =
      .ok
        [{ note with endTick := atTick },
         { note with id := newId, startTick := atTick, melismaFlag := true }] := by
  simp [splitNotesList, hlt1, hlt2]

theorem splitNote_right_child_joins_group
    (note : PinNote) (newId : ElemId) (atTick : Nat) :
    let left : PinNote := { note with endTick := atTick }
    let right : PinNote := { note with id := newId, startTick := atTick, melismaFlag := true }
    deriveGroups [toSyllableItem left, toSyllableItem right] =
      [{ id := note.id, headId := note.id, memberIndex := 0, isContinuation := false },
       { id := newId, headId := note.id, memberIndex := 1, isContinuation := true }] := by
  intro left right
  simp [deriveGroups, Syllable.deriveGroupsFrom, Syllable.nextMembership,
    Syllable.continues, Syllable.headMembership, Syllable.previousOf, toSyllableItem, left, right]

theorem splitNote_scorePitchV2_in_bounds_survives {Ph : Type}
    (digest : PinBase → String) (trackId : TrackId) (note : PinNote)
    (newId : ElemId) (atTick : Nat) (np : NotePhonemes Ph)
    (patch : TrackPatch) (values : List (Int × Coord))
    (_hlt1 : note.startTick < atTick) (_hlt2 : atTick < note.endTick)
    (_hne : note.id ≠ newId)
    (hpin : patch.noteId = note.id)
    (hch : patch.channel = .pitch)
    (hsem : patch.semanticsImplemented = true)
    (hpay : patch.payload = .scorePitchV2 values)
    (hdig : patch.baseDigest = digest (.scoreRegionV1 (deriveScoreRegionV1 trackId note)))
    (hoff : ∀ offset ∈ values.map Prod.fst,
      0 ≤ offset ∧ offset < (atTick : Int) - (note.startTick : Int)) :
    let left : PinNote := { note with endTick := atTick }
    let right : PinNote := { note with id := newId, startTick := atTick, melismaFlag := true }
    let notesAfter := [left, right]
    expressible notesAfter np patch.noteId patch.payload = .ok () ∧
    adjudicateOne digest trackId notesAfter none none patch = none := by
  intro left right notesAfter
  have hfind : findNote notesAfter patch.noteId = some left := by
    simp [notesAfter, findNote, hpin, left]
  have hexp : expressible notesAfter np patch.noteId patch.payload = .ok () := by
    rw [hpay, expressible_scorePitchV2_iff]
    exact ⟨left, hfind, hoff⟩
  have hdesc : describePayload patch.channel patch.payload = .ok (describe .scorePitchV2) := by
    simp [hch, hpay, describePayload]
  have hbase :
      deriveBase trackId notesAfter none none patch.noteId (describe .scorePitchV2) =
        .ok (.scoreRegionV1 (deriveScoreRegionV1 trackId left)) := by
    simp [deriveBase, describe, hfind]
  have hsr : deriveScoreRegionV1 trackId left = deriveScoreRegionV1 trackId note := by
    simp [deriveScoreRegionV1, left]
  have hadj : adjudicateOne digest trackId notesAfter none none patch = none := by
    unfold adjudicateOne
    rw [hpay]
    simp [PinPayload.isModelOutput, hsem, hch, describePayload, deriveBase, describe,
      hfind, deriveScoreRegionV1, hdig, left]
  exact ⟨hexp, hadj⟩

theorem splitNote_correspondence_triggers_conflict
    (digest : PinBase → String) (trackId : TrackId) (note : PinNote)
    (newId : ElemId) (atTick : Nat) (phDigest : String) (patch : TrackPatch)
    (hne : note.id ≠ newId)
    (hle : pinNoteLe { note with endTick := atTick }
      { note with id := newId, startTick := atTick, melismaFlag := true } = true)
    (hpin : patch.noteId = note.id)
    (hch : patch.channel = .duration)
    (hsem : patch.semanticsImplemented = true)
    (hpay : patch.payload.schema = .phonemeDurationV2)
    (hdig : patch.baseDigest =
      digest (.phonemeCorrespondenceV1
        (derivePhonemeCorrespondenceV1 trackId note
          ⟨note.id, note.id, 0, false⟩ [note] (some phDigest))))
    (hinj : ∀ b1 b2 : PhonemeCorrespondenceV1,
      b1.members.length ≠ b2.members.length →
      digest (.phonemeCorrespondenceV1 b1) ≠ digest (.phonemeCorrespondenceV1 b2)) :
    let left : PinNote := { note with endTick := atTick }
    let right : PinNote := { note with id := newId, startTick := atTick, melismaFlag := true }
    let notesAfter := [left, right]
    ∃ issue, adjudicateOne digest trackId notesAfter none (some phDigest) patch = some issue ∧
      issue.reason = .baseChanged := by
  intro left right notesAfter
  have hdesc : describePayload patch.channel patch.payload = .ok (describe .phonemeDurationV2) := by
    cases hp : patch.payload <;> simp [hp, PinPayload.schema] at hpay
    simp [hch, describePayload]
  have hnotOut : patch.payload.isModelOutput = false := by
    cases hp : patch.payload <;> simp [hp, PinPayload.schema] at hpay
    rfl
  have hsort : sortPinNotes notesAfter = [left, right] := by
    change insertPinNote left (insertPinNote right []) = [left, right]
    simp only [insertPinNote]
    have hle' : pinNoteLe left right = true := hle
    simp [hle']
  have hmem : membershipsOf notesAfter =
      [{ id := note.id, headId := note.id, memberIndex := 0, isContinuation := false },
       { id := newId, headId := note.id, memberIndex := 1, isContinuation := true }] := by
    simp [membershipsOf, hsort, deriveGroups, Syllable.deriveGroupsFrom, Syllable.nextMembership,
      Syllable.continues, Syllable.headMembership, Syllable.previousOf, toSyllableItem, left, right]
  have hfindL : findNote notesAfter note.id = some left := by
    simp [notesAfter, findNote, left]
  have hfindR : findNote notesAfter newId = some right := by
    simp [notesAfter, findNote, right, left, beq_false_of_ne hne]
  have hfindM : findMembership (membershipsOf notesAfter) note.id =
      some ⟨note.id, note.id, 0, false⟩ := by
    simp [hmem, findMembership]
  have hmems : membersOfUnit note.id (membershipsOf notesAfter) =
      [{ id := note.id, headId := note.id, memberIndex := 0, isContinuation := false },
       { id := newId, headId := note.id, memberIndex := 1, isContinuation := true }] := by
    simp [hmem, membersOfUnit, sortByMember, insertByMember]
  have hbase :
      deriveBase trackId notesAfter none (some phDigest) patch.noteId (describe .phonemeDurationV2) =
        .ok (.phonemeCorrespondenceV1
          (derivePhonemeCorrespondenceV1 trackId left
            ⟨note.id, note.id, 0, false⟩ [left, right] (some phDigest))) := by
    simp [deriveBase, describe, ensurePhonologyDigest, hpin, hfindL, hfindM, hmems, hfindR]
  have hdiffLen :
      (derivePhonemeCorrespondenceV1 trackId left ⟨note.id, note.id, 0, false⟩ [left, right] (some phDigest)).members.length ≠
      (derivePhonemeCorrespondenceV1 trackId note ⟨note.id, note.id, 0, false⟩ [note] (some phDigest)).members.length := by
    simp [derivePhonemeCorrespondenceV1]
  have hneq : digest (.phonemeCorrespondenceV1
        (derivePhonemeCorrespondenceV1 trackId left ⟨note.id, note.id, 0, false⟩ [left, right] (some phDigest))) ≠
      patch.baseDigest := by
    rw [hdig]
    exact hinj _ _ hdiffLen
  have hbeq :
      (digest (.phonemeCorrespondenceV1
        (derivePhonemeCorrespondenceV1 trackId left ⟨note.id, note.id, 0, false⟩ [left, right] (some phDigest))) ==
        patch.baseDigest) = false := beq_false_of_ne hneq
  let issue : CheckIssue :=
    { stage := .probe
      trackId := trackId
      patchId := some patch.id
      noteId := some patch.noteId
      channel := some patch.channel
      reason := .baseChanged }
  refine ⟨issue, ?_, rfl⟩
  simp [adjudicateOne, hnotOut, hsem, hdesc, hbase, hbeq, issue]

-- ============================================================
-- 2. MergeNotes：内容原样、pin 重定签、冲突与输出冲突联动
-- ============================================================

theorem mergeNotes_into_preserves_content
    (intoNote : PinNote) (absorbed : List ElemId) (mergedStart mergedEnd : Nat)
    (notes : List PinNote) (hmem : intoNote ∈ notes)
    (hnotin : intoNote.id ∉ absorbed) :
    { intoNote with startTick := mergedStart, endTick := mergedEnd } ∈
      mergeNotesList intoNote.id absorbed mergedStart mergedEnd notes := by
  induction notes with
  | nil => cases hmem
  | cons n rest ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · simp [mergeNotesList]
      · by_cases heq : n.id = intoNote.id
        · have : n.id == intoNote.id := decide_eq_true heq
          simp only [mergeNotesList, this, ↓reduceIte, List.mem_cons]
          by_cases habs : n.id ∈ absorbed
          · exact False.elim (hnotin (heq ▸ habs))
          · exact Or.inr (ih hrest)
        · have hb : (n.id == intoNote.id) = false := beq_false_of_ne heq
          simp only [mergeNotesList, hb]
          by_cases habs : n.id ∈ absorbed
          · simp [habs, ih hrest]
          · simp [habs, ih hrest]

theorem relocatePatches_preserves_length (into : ElemId) (absorbed : List ElemId)
    (patches : List TrackPatch) :
    (relocatePatches into absorbed patches).1.length = patches.length := by
  induction patches with
  | nil => rfl
  | cons p rest ih =>
      simp only [relocatePatches]
      cases h : (relocatePatch into absorbed p).2 <;> simp [ih]

theorem relocatePatches_moves_and_reports (into : ElemId) (absorbed : List ElemId)
    (patches : List TrackPatch) (p : TrackPatch) (hp : p ∈ patches)
    (habs : p.noteId ∈ absorbed) (hne : p.noteId ≠ into) :
    { p with noteId := into } ∈ (relocatePatches into absorbed patches).1 ∧
    ({ patchId := p.id, channel := p.channel, fromNoteId := p.noteId, noteId := into } : MovedPin) ∈
      (relocatePatches into absorbed patches).2 := by
  induction patches with
  | nil => cases hp
  | cons q rest ih =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · simp [relocatePatches, relocatePatch, habs, hne]
      · rcases ih hrest with ⟨hp1, hp2⟩
        simp only [relocatePatches]
        cases hm : (relocatePatch into absorbed q).2 with
        | none =>
            exact ⟨List.mem_cons_of_mem _ hp1, hp2⟩
        | some m =>
            exact ⟨List.mem_cons_of_mem _ hp1, List.mem_cons_of_mem _ hp2⟩

theorem mergeNotes_relocates_absorbed_pins_and_reports
    (track nextTrack : ScoreTrack) (into : ElemId) (absorbed : List ElemId)
    (report : MergeReport)
    (hmerge : mergeNotesOnTrack track (into :: absorbed) = .ok (nextTrack, report)) :
    nextTrack.deadPatches = track.deadPatches ∧
    nextTrack.patches.length = track.patches.length ∧
    ∀ p ∈ track.patches, p.noteId ∈ absorbed → p.noteId ≠ into →
      { p with noteId := into } ∈ nextTrack.patches ∧
      ({ patchId := p.id, channel := p.channel, fromNoteId := p.noteId, noteId := into } : MovedPin) ∈
        report.movedPins := by
  unfold mergeNotesOnTrack at hmerge
  dsimp only at hmerge
  cases hmiss : List.find? (fun id => (findNote track.notes id).isNone) (into :: absorbed) with
  | some m => rw [hmiss] at hmerge; cases hmerge
  | none =>
      rw [hmiss] at hmerge
      dsimp only at hmerge
      by_cases hadj : hasAdjacentSlice (into :: absorbed) track.notes
      · simp only [hadj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
          Prod.mk.injEq] at hmerge
        rcases hmerge with ⟨rfl, rfl⟩
        refine ⟨rfl, relocatePatches_preserves_length into absorbed track.patches, ?_⟩
        intro p hp habs hne
        exact relocatePatches_moves_and_reports into absorbed track.patches p hp habs hne
      · simp [hadj] at hmerge

theorem mergeNotes_relocated_scoreRegion_triggers_conflict
    (digest : PinBase → String) (trackId : TrackId) (notesAfter : List PinNote)
    (intoNote : PinNote) (fromId : ElemId) (patch : TrackPatch)
    (hfound : findNote notesAfter intoNote.id = some intoNote)
    (hne : fromId ≠ intoNote.id)
    (hreloc : patch.noteId = intoNote.id)
    (hch : patch.channel = .pitch)
    (hsem : patch.semanticsImplemented = true)
    (hpay : patch.payload.schema = .scorePitchV2 ∨ patch.payload.schema = .pitchCurveV2)
    (hdig : patch.baseDigest = digest (.scoreRegionV1 { trackId := trackId, noteId := fromId, coordinates := noteTickCoordinates }))
    (hinj : ∀ s1 s2 : ScoreRegionV1, s1.noteId ≠ s2.noteId →
      digest (.scoreRegionV1 s1) ≠ digest (.scoreRegionV1 s2)) :
    ∃ issue, adjudicateOne digest trackId notesAfter none none patch = some issue ∧
      issue.reason = .baseChanged := by
  have hnotOut : patch.payload.isModelOutput = false := by
    rcases hpay with hp | hp <;> cases hpl : patch.payload <;> simp [hpl, PinPayload.schema] at hp <;> rfl
  have hdesc : ∃ desc, describePayload patch.channel patch.payload = .ok desc ∧ desc.baseSchema = .scoreRegionV1 := by
    rcases hpay with hp | hp <;> cases hpl : patch.payload <;> simp [hpl, PinPayload.schema] at hp
    · exact ⟨describe .scorePitchV2, by simp [hch, describePayload], rfl⟩
    · exact ⟨describe .pitchCurveV2, by simp [hch, describePayload], rfl⟩
  rcases hdesc with ⟨desc, hdescOk, hbaseSchema⟩
  have hbase :
      deriveBase trackId notesAfter none none patch.noteId desc =
        .ok (.scoreRegionV1 (deriveScoreRegionV1 trackId intoNote)) := by
    simp [deriveBase, hbaseSchema, hreloc, hfound]
  have hneq :
      digest (.scoreRegionV1 (deriveScoreRegionV1 trackId intoNote)) ≠ patch.baseDigest := by
    rw [hdig]
    exact hinj _ _ (by simp [deriveScoreRegionV1, Ne.symm hne])
  have hbeq :
      (digest (.scoreRegionV1 (deriveScoreRegionV1 trackId intoNote)) == patch.baseDigest) = false :=
    beq_false_of_ne hneq
  let issue : CheckIssue :=
    { stage := .probe
      trackId := trackId
      patchId := some patch.id
      noteId := some patch.noteId
      channel := some patch.channel
      reason := .baseChanged }
  refine ⟨issue, ?_, rfl⟩
  simp [adjudicateOne, hnotOut, hsem, hdescOk, hbase, hbeq, issue]

theorem mergeNotes_relocated_output_collision_triggers_ambiguous
    (notes : List PinNote) (p1 p2 : TrackPatch) (l1 l2 : LoweredPayload)
    (into : ElemId) (absorbed : List ElemId)
    (hch : p1.channel = p2.channel)
    (hp1 : p1.noteId = into) (hp2 : p2.noteId ∈ absorbed)
    (_hp1Out : p1.payload.isModelOutput = true ∨ p2.payload.isModelOutput = true)
    (r1 r2 : ResolvedPin)
    (hr1 : r1 = { patchId := p1.id, channel := p1.channel, noteId := (relocatePatch into absorbed p1).1.noteId,
                  descriptor := describe p1.payload.schema, baseDigest := p1.baseDigest, payload := p1.payload })
    (hr2 : r2 = { patchId := p2.id, channel := p2.channel, noteId := (relocatePatch into absorbed p2).1.noteId,
                  descriptor := describe p2.payload.schema, baseDigest := p2.baseDigest, payload := p2.payload })
    (hl1 : lowerOne notes (membershipsOf notes) r1 = .ok l1)
    (hl2 : lowerOne notes (membershipsOf notes) r2 = .ok l2)
    (hlOut : l1.isModelOutput = true ∨ l2.isModelOutput = true) :
    lower [r1, r2] notes = .error (.ambiguousOutputPins p2.channel into) := by
  have hn1 : (relocatePatch into absorbed p1).1.noteId = into := by
    simp [relocatePatch, hp1]
  have hn2 : (relocatePatch into absorbed p2).1.noteId = into := by
    by_cases hsame : p2.noteId = into
    · simp [relocatePatch, hsame]
    · simp [relocatePatch, hp2, hsame]
  have hsameNote : r1.noteId = r2.noteId := by
    rw [hr1, hr2, hn1, hn2]
  have hr2Note : r2.noteId = into := by rw [hr2, hn2]
  have hrch : r1.channel = r2.channel := by rw [hr1, hr2]; exact hch
  have hr2ch : r2.channel = p2.channel := by rw [hr2]
  rw [← hr2ch, ← hr2Note]
  exact lower_rejects_ambiguous_output_pins notes r1 r2 l1 l2 hrch hsameNote hl1 hl2 hlOut

-- ============================================================
-- 3. DragNoteAcrossTracks：清 melisma、源 pin 进墓地且零迁移
-- ============================================================

theorem dragAcross_rejects_same_track (tracks : MultiTrackState) (trackId : TrackId)
    (noteId newId : ElemId) (s e : Nat) :
    dragNoteAcrossTracks tracks trackId noteId trackId newId s e = .error (.sameTrack trackId) := by
  simp [dragNoteAcrossTracks]

private theorem mem_insertSortedNote_self (note : PinNote) (notes : List PinNote) :
    note ∈ insertSortedNote note notes := by
  induction notes with
  | nil => simp [insertSortedNote]
  | cons cur rest ih =>
      simp only [insertSortedNote]
      by_cases h : pinNoteLe note cur
      · simp [h]
      · simp [h, ih]

theorem dragAcross_clears_melisma_and_kills_source_pins
    (tracks nextTracks : MultiTrackState) (fromTrackId toTrackId : TrackId)
    (noteId newId : ElemId) (s e : Nat)
    (fromTrack toTrack : ScoreTrack) (srcNote : PinNote)
    (hdiff : fromTrackId ≠ toTrackId)
    (hspan : s < e)
    (hfrom : findTrack tracks fromTrackId = some fromTrack)
    (hto : findTrack tracks toTrackId = some toTrack)
    (hsrc : findNote fromTrack.notes noteId = some srcNote)
    (hunused : newId ∉ toTrack.usedIds)
    (hnoOverlap : toTrack.notes.any (fun n => spansOverlap n.startTick n.endTick s e) = false)
    (hok : dragNoteAcrossTracks tracks fromTrackId noteId toTrackId newId s e = .ok nextTracks) :
    ∃ nextFrom nextTo,
      nextTracks = putTrack (putTrack tracks nextFrom) nextTo ∧
      nextFrom.patches.length + nextFrom.deadPatches.length =
        fromTrack.patches.length + fromTrack.deadPatches.length ∧
      (∀ p ∈ fromTrack.patches, p.noteId = noteId →
        (p, DeadReason.discarded "deleted") ∈ nextFrom.deadPatches) ∧
      nextTo.patches = toTrack.patches ∧
      ({ id := newId
         startTick := s
         endTick := e
         pitch := srcNote.pitch
         lyric := srcNote.lyric
         explicitPhonemes := srcNote.explicitPhonemes
         melismaFlag := false } : PinNote) ∈ nextTo.notes := by
  have hneq : (fromTrackId == toTrackId) = false := beq_false_of_ne hdiff
  unfold dragNoteAcrossTracks at hok
  simp only [hneq, Bool.false_eq_true, ↓reduceIte, hspan, hfrom, hto, hsrc,
    hunused, hnoOverlap] at hok
  cases hok
  refine ⟨_, _, rfl, ?_, ?_, rfl, mem_insertSortedNote_self _ _⟩
  · have hlenPart :
        (fromTrack.patches.filter (fun p => p.noteId != noteId)).length +
          (fromTrack.patches.filter (fun p => p.noteId == noteId)).length =
        fromTrack.patches.length := by
      induction fromTrack.patches with
      | nil => simp
      | cons p rest ih =>
          by_cases h : p.noteId = noteId
          · have h1 : (p.noteId != noteId) = false := by simp [h]
            have h2 : (p.noteId == noteId) = true := by simp [h]
            simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            omega
          · have h1 : (p.noteId != noteId) = true := by simp [h]
            have h2 : (p.noteId == noteId) = false := beq_false_of_ne h
            simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true,
              List.length_cons]
            omega
    simp only [List.length_append, List.length_map]
    omega
  · intro p hp hpid
    simp only [List.mem_append, List.mem_map, List.mem_filter]
    right
    exact ⟨p, ⟨hp, decide_eq_true hpid⟩, rfl⟩

-- ============================================================
-- 4. History 单边提交与一步 undo 还原
-- ============================================================

theorem applyGesture_replayConsistent : History.ReplayConsistent applyGesture := by
  intro s cmd newWs resolved hex
  have hex0 := hex
  cases cmd with
  | splitNote trackId noteId newId atTick =>
      unfold applyGesture at hex
      cases hft : findTrack s trackId with
      | none => simp [hft] at hex
      | some trk =>
          simp only [hft] at hex
          cases hsp : splitNoteOnTrack trk noteId newId atTick with
          | error e => simp [hsp] at hex
          | ok nextTrk =>
              simp only [hsp, Except.ok.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl⟩
              exact ⟨_, hex0⟩
  | mergeNotes trackId noteIds =>
      unfold applyGesture at hex
      cases hft : findTrack s trackId with
      | none => simp [hft] at hex
      | some trk =>
          simp only [hft] at hex
          cases hmg : mergeNotesOnTrack trk noteIds with
          | error e => simp [hmg] at hex
          | ok res =>
              simp only [hmg, Except.ok.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl⟩
              exact ⟨_, hex0⟩
  | dragAcross fromTrackId noteId toTrackId newId spanStart spanEnd =>
      unfold applyGesture at hex
      cases hdr : dragNoteAcrossTracks s fromTrackId noteId toTrackId newId spanStart spanEnd with
      | error e => simp [hdr] at hex
      | ok nextS =>
          simp only [hdr, Except.ok.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl⟩
          exact ⟨_, hex0⟩

theorem runGesture_single_edge_and_undo_restores
    {sem : Nat → MultiTrackState} {h h' : GestureHistory}
    (hv : History.Valid applyGesture sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (cmd : GestureCmd) (pin : Option NodeId)
    (hrun : runGesture h cmd pin = .ok h') :
    h'.seq = h.seq + 1 ∧
    h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo applyGesture h' = .ok hPrev ∧ hPrev.present = h.present := by
  unfold runGesture at hrun
  rcases History.run_valid applyGesture_replayConsistent hv hrun with
    ⟨sem', hv', hcur', hseq', hsem_eq, _⟩
  have hroot_le : h'.rootSeq ≤ h.seq := by
    unfold History.run at hrun
    simp only [bind, Except.bind] at hrun
    cases hpin : History.checkPin h pin with
    | error e => rw [hpin] at hrun; cases hrun
    | ok _ =>
        rw [hpin] at hrun
        cases hex : applyGesture h.present cmd with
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
              have hgt_win : h.maxEdges < h.seq + 1 - h.rootSeq := Nat.lt_of_not_le hwin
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

end NeumeCore.Gestures
