import NeumeCore.SVS.Gestures

/-!
# NeumeCore.GesturesLaws

手势降级联动定理（Batch 4，统一 `SvsWorkspace` 版）：
1. `SplitNote`：右子自动补 `melismaFlag = true` 并接续 `Syllable` 组（衔接 `deriveGroups_split_note_merges`）、界内 `scorePitchV2` 存活、`phonemeCorrespondenceV1` 组扩展触发 `:baseChanged`；
2. `MergeNotes`：`into` 保留自身内容原样、原生 `Transport.remapRefs` 将被吸收音符 pin 重定向到 `into`
   且 `planMerge` 显式报告全部 `movedPins`、重定签后 `scoreRegionV1` 触发 `:baseChanged`、同槽含 `modelOutputV1` 时触发 `Lower.ambiguousOutputPins`；
3. `DragNoteAcrossTracks`：清除 `melismaFlag`、原生 `Transport` 将引用已删音符的源 pin 判死进墓地且目标轨零迁移；
4. `History` 原子性：复用 `Command.executeReplay` 与 `svsHistoryRun_single_edge`，单边提交且一步 `undo` 精确还原。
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
    (patch : SvsPatch) (values : List (Int × Coord))
    (extras : SvsExtras := {})
    (_hlt1 : note.startTick < atTick) (_hlt2 : atTick < note.endTick)
    (_hne : note.id ≠ newId)
    (hpin : patch.noteId = note.id)
    (hch : patch.pinChannel? = some .pitch)
    (hsem : patch.semanticsImplemented extras = true)
    (hpay : patch.payload = .scorePitchV2 values)
    (hdig : patch.baseDigest = digest (.scoreRegionV1 (deriveScoreRegionV1 trackId note)))
    (hoff : ∀ offset ∈ values.map Prod.fst,
      0 ≤ offset ∧ offset < (atTick : Int) - (note.startTick : Int)) :
    let left : PinNote := { note with endTick := atTick }
    let right : PinNote := { note with id := newId, startTick := atTick, melismaFlag := true }
    let notesAfter := [left, right]
    expressible notesAfter np patch.noteId patch.payload = .ok () ∧
    adjudicateOne digest trackId notesAfter none none patch extras = none := by
  intro left right notesAfter
  have hfind : findNote notesAfter patch.noteId = some left := by
    simp [notesAfter, findNote, hpin, left]
  have hexp : expressible notesAfter np patch.noteId patch.payload = .ok () := by
    rw [hpay, expressible_scorePitchV2_iff]
    exact ⟨left, hfind, hoff⟩
  have hadj : adjudicateOne digest trackId notesAfter none none patch extras = none := by
    unfold adjudicateOne
    rw [hpay]
    simp [PinPayload.isModelOutput, hsem, hch, describePayload, deriveBase, describe,
      hfind, deriveScoreRegionV1, hdig, left]
  exact ⟨hexp, hadj⟩

theorem splitNote_correspondence_triggers_conflict
    (digest : PinBase → String) (trackId : TrackId) (note : PinNote)
    (newId : ElemId) (atTick : Nat) (phDigest : String) (patch : SvsPatch)
    (extras : SvsExtras := {})
    (hne : note.id ≠ newId)
    (hle : pinNoteLe { note with endTick := atTick }
      { note with id := newId, startTick := atTick, melismaFlag := true } = true)
    (hpin : patch.noteId = note.id)
    (hch : patch.pinChannel? = some .duration)
    (hsem : patch.semanticsImplemented extras = true)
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
    ∃ issue, adjudicateOne digest trackId notesAfter none (some phDigest) patch extras = some issue ∧
      issue.reason = .baseChanged := by
  intro left right notesAfter
  have hchEq : patch.pinChannel = .duration := by simp [EditPatch.pinChannel, hch]
  have hdesc : describePayload .duration patch.payload = .ok (describe .phonemeDurationV2) := by
    cases hp : patch.payload <;> simp [hp, PinPayload.schema] at hpay
    simp [describePayload]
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
      patchId := some patch.pid
      noteId := some patch.noteId
      channel := some .duration
      reason := .baseChanged }
  refine ⟨issue, ?_, rfl⟩
  simp [adjudicateOne, hnotOut, hsem, hch, hdesc, hbase, hbeq, issue]

-- ============================================================
-- 2. MergeNotes：内容原样、原生 transport 重定签并报告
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

/-- 单引用 ordinal 锚在仅含 `.merge` 的日志步上被原生 transport 重定向到 `into`。 -/
theorem transportOrdinal_merge_redirects (into absorbedId : ElemId) (mergeIds absorbedTail : List ElemId)
    (space : Space ElemId) (hspace : space.ids = into :: absorbedTail)
    (hmem : absorbedId ∈ into :: mergeIds) (atVer : Version)
    (hlog : Space.logFrom space atVer = .ok [(space.version, [.merge (into :: mergeIds) into])]) :
    Transport.transportOrdinalCore (ProviderError := WarpProviderError)
      { refs := [absorbedId], atVersion := atVer } space =
      .ok (.ok { refs := [into], atVersion := space.version }) := by
  unfold Transport.transportOrdinalCore
  rw [hlog]
  have hmap : Transport.remapAll (ProviderError := WarpProviderError) [absorbedId]
      [.merge (into :: mergeIds) into] = .ok (.ok [into]) := by
    simp [Transport.remapAll, Transport.remapRefs, Transport.mergeRefs, hmem]
  simp [hmap, Transport.finishOrdinal, Transport.firstMissing, hspace]

theorem relocatePatches_preserves_length (into : ElemId) (absorbed : List ElemId)
    (patches : List SvsPatch) :
    (relocatePatches into absorbed patches).1.length = patches.length := by
  induction patches with
  | nil => rfl
  | cons p rest ih =>
      simp only [relocatePatches]
      cases h : (relocatePatch into absorbed p).2 <;> simp [ih]

theorem relocatePatches_moves_and_reports (into : ElemId) (absorbed : List ElemId)
    (patches : List SvsPatch) (p : SvsPatch) (hp : p ∈ patches)
    (habs : p.noteId ∈ absorbed) (hne : p.noteId ≠ into) :
    p.retargetNote into ∈ (relocatePatches into absorbed patches).1 ∧
    ({ patchId := p.pid, channel := p.pinChannel, fromNoteId := p.noteId, noteId := into } : MovedPin) ∈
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

theorem planMerge_relocates_absorbed_pins_and_reports
    (ws : SvsWorkspace) (track : SvsTrack) (trackId : TrackId) (into : ElemId)
    (absorbed : List ElemId) (report : MergeReport) (cmd : SvsCommand)
    (hft : Workspace.fetchTrack ws trackId = .ok track)
    (hmerge : planMerge ws trackId (into :: absorbed) = .ok (cmd, .merge report)) :
    report.movedPins =
      track.patches.filterMap (fun p =>
        if p.noteId ∈ absorbed && p.noteId ≠ into then
          some { patchId := p.pid, channel := p.pinChannel, fromNoteId := p.noteId, noteId := into }
        else none) ∧
    (∀ p ∈ track.patches, p.noteId ∈ absorbed → p.noteId ≠ into →
      ({ patchId := p.pid, channel := p.pinChannel, fromNoteId := p.noteId, noteId := into } : MovedPin) ∈
        report.movedPins) := by
  unfold planMerge fetchSvsTrack at hmerge
  simp only [hft, bind, Except.bind] at hmerge
  split at hmerge <;> try cases hmerge
  split at hmerge <;> try cases hmerge
  split at hmerge <;> try cases hmerge
  refine ⟨?_, fun p hp habs hne => ?_⟩
  · rfl
  · simp only [List.mem_filterMap]
    exact ⟨p, hp, by simp [habs, hne]⟩

theorem mergeNotes_relocated_scoreRegion_triggers_conflict
    (digest : PinBase → String) (trackId : TrackId) (notesAfter : List PinNote)
    (intoNote : PinNote) (fromId : ElemId) (patch : SvsPatch)
    (extras : SvsExtras := {})
    (hfound : findNote notesAfter intoNote.id = some intoNote)
    (hne : fromId ≠ intoNote.id)
    (hreloc : patch.noteId = intoNote.id)
    (hch : patch.pinChannel? = some .pitch)
    (hsem : patch.semanticsImplemented extras = true)
    (hpay : patch.payload.schema = .scorePitchV2 ∨ patch.payload.schema = .pitchCurveV2)
    (hdig : patch.baseDigest = digest (.scoreRegionV1 { trackId := trackId, noteId := fromId, coordinates := noteTickCoordinates }))
    (hinj : ∀ s1 s2 : ScoreRegionV1, s1.noteId ≠ s2.noteId →
      digest (.scoreRegionV1 s1) ≠ digest (.scoreRegionV1 s2)) :
    ∃ issue, adjudicateOne digest trackId notesAfter none none patch extras = some issue ∧
      issue.reason = .baseChanged := by
  have hnotOut : patch.payload.isModelOutput = false := by
    rcases hpay with hp | hp <;> cases hpl : patch.payload <;> simp [hpl, PinPayload.schema] at hp <;> rfl
  have hdesc : ∃ desc, describePayload .pitch patch.payload = .ok desc ∧ desc.baseSchema = .scoreRegionV1 := by
    rcases hpay with hp | hp <;> cases hpl : patch.payload <;> simp [hpl, PinPayload.schema] at hp
    · exact ⟨describe .scorePitchV2, by simp [describePayload], rfl⟩
    · exact ⟨describe .pitchCurveV2, by simp [describePayload], rfl⟩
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
      patchId := some patch.pid
      noteId := some patch.noteId
      channel := some .pitch
      reason := .baseChanged }
  refine ⟨issue, ?_, rfl⟩
  simp [adjudicateOne, hnotOut, hsem, hch, hdescOk, hbase, hbeq, issue]

theorem mergeNotes_relocated_output_collision_triggers_ambiguous
    (notes : List PinNote) (p1 p2 : SvsPatch) (l1 l2 : LoweredPayload)
    (into : ElemId) (absorbed : List ElemId)
    (hch : p1.pinChannel = p2.pinChannel)
    (hp1 : p1.noteId = into) (hp2 : p2.noteId ∈ absorbed) (hnote2 : p2.noteId ≠ "")
    (_hp1Out : p1.payload.isModelOutput = true ∨ p2.payload.isModelOutput = true)
    (r1 r2 : ResolvedPin)
    (hr1 : r1 = { patchId := p1.pid, channel := p1.pinChannel, noteId := (relocatePatch into absorbed p1).1.noteId,
                  descriptor := describe p1.payload.schema, baseDigest := p1.baseDigest, payload := p1.payload })
    (hr2 : r2 = { patchId := p2.pid, channel := p2.pinChannel, noteId := (relocatePatch into absorbed p2).1.noteId,
                  descriptor := describe p2.payload.schema, baseDigest := p2.baseDigest, payload := p2.payload })
    (hl1 : lowerOne notes (membershipsOf notes) r1 = .ok l1)
    (hl2 : lowerOne notes (membershipsOf notes) r2 = .ok l2)
    (hlOut : l1.isModelOutput = true ∨ l2.isModelOutput = true) :
    lower [r1, r2] notes = .error (.ambiguousOutputPins p2.pinChannel into) := by
  have hn1 : (relocatePatch into absorbed p1).1.noteId = into := by
    simp [relocatePatch, hp1]
  have hn2 : (relocatePatch into absorbed p2).1.noteId = into := by
    by_cases hsame : p2.noteId = into
    · simp [relocatePatch, hsame]
    · simp only [relocatePatch, hp2, hsame, ne_eq, not_false_eq_true]
      exact EditPatch.retargetNote_noteId into p2 hnote2
  have hsameNote : r1.noteId = r2.noteId := by
    rw [hr1, hr2, hn1, hn2]
  have hr2Note : r2.noteId = into := by rw [hr2, hn2]
  have hrch : r1.channel = r2.channel := by rw [hr1, hr2]; exact hch
  have hr2ch : r2.channel = p2.pinChannel := by rw [hr2]
  rw [← hr2ch, ← hr2Note]
  exact lower_rejects_ambiguous_output_pins notes r1 r2 l1 l2 hrch hsameNote hl1 hl2 hlOut

-- ============================================================
-- 3. DragNoteAcrossTracks：清 melisma、源 pin 判死且零迁移
-- ============================================================

theorem dragAcross_rejects_same_track (ws : SvsWorkspace) (trackId : TrackId)
    (noteId newId : ElemId) (s e : Nat) :
    planDrag ws trackId noteId trackId newId s e = .error (.sameTrack trackId) := by
  simp [planDrag]

/-- 原生 `Transport.remapRefs` 遇到 `.delete` 时，引用该 ID 的锚返回 `.undefined (.deleted id)`。 -/
theorem transport_remapRefs_delete_kills (noteId : ElemId) (refs : List ElemId)
    (hmem : noteId ∈ refs) :
    Transport.remapRefs (ProviderError := WarpProviderError) refs (.delete noteId) =
      .ok (.undefined (.deleted noteId)) := by
  simp [Transport.remapRefs, hmem]

private theorem mem_insertSortedNote_self (note : PinNote) (notes : List PinNote) :
    note ∈ insertSortedNote note notes := by
  induction notes with
  | nil => simp [insertSortedNote]
  | cons cur rest ih =>
      simp only [insertSortedNote]
      by_cases h : pinNoteLe note cur
      · simp [h]
      · simp [h, ih]

/-- 跨轨拖动生成的目标音符副本清除 `melismaFlag` 且保留内容字段。 -/
theorem planDrag_copied_note_clears_melisma
    (ws : SvsWorkspace) (fromTrack toTrack : SvsTrack) (fromTrackId toTrackId : TrackId)
    (noteId newId : ElemId) (s e : Nat) (srcNote : PinNote) (cmd : SvsCommand)
    (_hdiff : fromTrackId ≠ toTrackId) (_hspan : s < e)
    (hfrom : Workspace.fetchTrack ws fromTrackId = .ok fromTrack)
    (hto : Workspace.fetchTrack ws toTrackId = .ok toTrack)
    (hsrc : findNote fromTrack.notes noteId = some srcNote)
    (hplan : planDrag ws fromTrackId noteId toTrackId newId s e = .ok (cmd, .drag)) :
    ∃ copied : PinNote,
      copied =
        { id := newId, startTick := s, endTick := e, pitch := srcNote.pitch,
          lyric := srcNote.lyric, explicitPhonemes := srcNote.explicitPhonemes, melismaFlag := false } ∧
      copied ∈ insertSortedNote copied toTrack.notes ∧
      cmd = .batch
        [(fromTrackId, [.delete noteId],
          { elements := [(noteId, .delete)], spanSnapshot := [(noteId, .delete)] }),
         (toTrackId, [.insert newId (insertionAfter copied toTrack)],
          { elements := [(newId, .upsert (.content copied))],
            spanSnapshot := [(newId, .upsert ((s : Coord), (e : Coord)))] })]
        "DragNoteAcrossTracks" := by
  unfold planDrag fetchSvsTrack at hplan
  simp only [hfrom, hto, bind, Except.bind] at hplan
  split at hplan <;> try cases hplan
  split at hplan <;> try cases hplan
  split at hplan
  · next src hfind =>
      have hEq : src = srcNote := by simpa [hsrc] using hfind.symm
      subst hEq
      split at hplan <;> try cases hplan
      split at hplan <;> try cases hplan
      exact ⟨_, rfl, mem_insertSortedNote_self _ _, rfl⟩
  · cases hplan

-- ============================================================
-- 4. History 单边提交与一步 undo 还原（复用统一契约）
-- ============================================================

theorem runGesture_single_edge_and_undo_restores
    {sem : Nat → SvsWorkspace} {h h' : SvsHistory}
    (hv : History.Valid (Command.executeReplay defaultPatchIdMinter) sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (g : Gesture) (pin : Option NodeId)
    (hrun : runGesture h g pin = .ok h') :
    h'.seq = h.seq + 1 ∧
    h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo (Command.executeReplay defaultPatchIdMinter) h' = .ok hPrev ∧
      hPrev.present = h.present := by
  unfold runGesture at hrun
  cases hp : planGesture h.present g with
  | error e => simp only [hp, Except.mapError, bind, Except.bind] at hrun; cases hrun
  | ok cmdRep =>
      simp only [hp, Except.mapError, bind, Except.bind] at hrun
      cases hrun' : History.run (Command.executeReplay defaultPatchIdMinter) h cmdRep.1 pin (some g.label) with
      | error e => rw [hrun'] at hrun; cases hrun
      | ok nextH =>
          rw [hrun'] at hrun
          cases hrun
          exact svsHistoryRun_single_edge hv hmax htip _ pin (some g.label) hrun'

end NeumeCore.Gestures
