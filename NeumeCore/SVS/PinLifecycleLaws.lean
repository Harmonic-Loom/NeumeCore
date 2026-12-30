import NeumeCore.SVS.PinLifecycle
import NeumeCore.SVS.PinLaws
import NeumeCore.Generic.HistoryLaws
import NeumeCore.Generic.CheckPipelineLaws
import NeumeCore.Generic.RepatchLaws

/-!
# NeumeCore.PinLifecycleLaws

D4 Pin 生命周期编排的机器验证定理（对应 `NeumeCore.PinLifecycle`）：
1. `describePayload` 通道隔离与自描述一致性；
2. `ensurePhonologyDigest` 声库缺失门禁、`deriveBase` 拒绝 `modelOutputV1`、`mountBase` schema 校验；
3. `expressible` 界内充要条件、`pitchCurveV2` 忽略 handle、`phonemeDurationV2` ref 与界内检查；
4. `expressibleOrRedirect` 优先保留已可表达负载、仅对 `phonemeDurationV2` 机械重定、复核失败保留原错；
5. `Lower.lower` 不裁剪越界 offset、保留 Bezier handle、拒绝 `segmentRefMismatch`、非输出 later-write-wins、输出 pin 冲突必拒；
6. `adjudicate` 跳过 `modelOutputV1` 与三阶段 `checkedProbe`（静态短路、lowering 失败仍聚合身份冲突、全空方可通过）；
7. `planRepatch` / `runRepatch` / `replacePin` 与 `History` 集成（全降级零历史边、非空单边且一步 undo 精确还原、陈旧 pin 拒绝、输出隔离）。
-/

set_option autoImplicit false

namespace NeumeCore.PinLifecycle

open NeumeCore

private theorem resolve_default_pitch :
    Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels PinChannel.pitch =
      .ok Instances.PitchCurve.pitchSpec := rfl

private theorem resolve_default_pitchOffset :
    Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels PinChannel.pitchOffset =
      .ok Instances.PitchCurve.pitchOffsetSpec := rfl

private theorem resolve_default_duration :
    Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels PinChannel.duration =
      .ok Instances.DurationCurve.durationSpec := rfl

private theorem findForPayload_scorePitchV2 (values : List (Int × Pitch)) :
    Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels
      (.scorePitchV2 values) = .ok Instances.PitchCurve.pitchSpec := rfl

private theorem findForPayload_pitchOffsetV2 (values : List (Int × Coord)) :
    Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels
      (.pitchOffsetV2 values) = .ok Instances.PitchCurve.pitchOffsetSpec := rfl

private theorem findForPayload_pitchCurveV2 (points : List CurvePointV2) :
    Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels
      (.pitchCurveV2 points) = .ok Instances.PitchCurve.pitchSpec := rfl

private theorem findForPayload_phonemeDurationV2 (values : List SegmentDuration) :
    Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels
      (.phonemeDurationV2 values) = .ok Instances.DurationCurve.durationSpec := rfl

private theorem resolve_default_ok {ch : String} {s : SvsCurveSpec}
    (h : Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels ch = .ok s) :
    (ch = PinChannel.pitch ∧ s = Instances.PitchCurve.pitchSpec) ∨
    (ch = PinChannel.pitchOffset ∧ s = Instances.PitchCurve.pitchOffsetSpec) ∨
    (ch = PinChannel.duration ∧ s = Instances.DurationCurve.durationSpec) := by
  by_cases h1 : ch = PinChannel.pitch
  · subst h1
    rw [resolve_default_pitch] at h
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : ch = PinChannel.pitchOffset
    · subst h2
      rw [resolve_default_pitchOffset] at h
      cases h
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases h3 : ch = PinChannel.duration
      · subst h3
        rw [resolve_default_duration] at h
        cases h
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have hf : defaultCurveChannels.filter (fun sp => sp.id == ch) = [] := by
          simp [defaultCurveChannels, Instances.PitchCurve.pitchSpec,
            Instances.PitchCurve.pitchOffsetSpec, Instances.DurationCurve.durationSpec,
            Instances.PitchCurve.pitchChannel, Instances.PitchCurve.pitchOffsetChannel,
            Instances.DurationCurve.durationChannel, PinChannel.pitch, PinChannel.pitchOffset,
            PinChannel.duration, beq_iff_eq]
          exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3⟩
        unfold Generic.CurveChannel.resolve at h
        rw [hf] at h
        cases h

private theorem describe_builtin_eq (desc : Descriptor)
    (h : desc = scorePitchDescriptor ∨ desc = pitchOffsetDescriptor ∨
      desc = phonemeDurationDescriptor ∨ desc = pitchCurveDescriptor ∨
      desc = modelOutputDescriptor) :
    describe desc.payloadSchema = some desc := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

-- ============================================================
-- 1. Channel/Payload 分派隔离
-- ============================================================

theorem describePayload_matches_describe (ch : PinChannel) (payload : PinPayload)
    (desc : Descriptor) (h : describePayload ch payload = .ok desc) :
    describe payload.schema = some desc := by
  unfold describePayload Generic.CurveChannel.describePayload at h
  cases hres : Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels ch with
  | error e => simp [hres, Except.bind] at h
  | ok s =>
      simp only [hres, Except.bind] at h
      rcases resolve_default_ok hres with ⟨hch, hs⟩ | ⟨hch, hs⟩ | ⟨hch, hs⟩ <;> subst hs
      · cases payload with
        | scorePitchV2 v =>
            have hd : scorePitchDescriptor = desc := by
              simpa [Instances.PitchCurve.pitchSpec] using h
            subst hd
            exact describe_builtin_eq _ (Or.inl rfl)
        | pitchOffsetV2 v =>
            simp [Instances.PitchCurve.pitchSpec] at h
        | pitchCurveV2 points =>
            have hd : pitchCurveDescriptor = desc := by
              simpa [Instances.PitchCurve.pitchSpec] using h
            subst hd
            exact describe_builtin_eq _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | phonemeDurationV2 values =>
            simp [Instances.PitchCurve.pitchSpec] at h
        | modelOutputV1 outCh outPayload feature =>
            by_cases hout : outCh = "pitch"
            · subst hout
              cases outPayload <;> cases feature <;>
                simp [Instances.PitchCurve.pitchSpec] at h ⊢
              all_goals rw [← h]; exact describe_builtin_eq modelOutputDescriptor (by decide)
            · simp [Instances.PitchCurve.pitchSpec, hout] at h
      · cases payload with
        | pitchOffsetV2 v =>
            have hd : pitchOffsetDescriptor = desc := by
              simpa [Instances.PitchCurve.pitchOffsetSpec] using h
            subst hd
            exact describe_builtin_eq _ (Or.inr (Or.inl rfl))
        | _ => simp [Instances.PitchCurve.pitchOffsetSpec] at h
      · cases payload with
        | phonemeDurationV2 values =>
            have hd : phonemeDurationDescriptor = desc := by
              simpa [Instances.DurationCurve.durationSpec] using h
            subst hd
            exact describe_builtin_eq _ (Or.inr (Or.inr (Or.inl rfl)))
        | modelOutputV1 outCh outPayload feature =>
            by_cases hout : outCh = "duration"
            · subst hout
              cases outPayload <;> cases feature <;>
                simp [Instances.DurationCurve.durationSpec] at h ⊢
              all_goals rw [← h]; exact describe_builtin_eq modelOutputDescriptor (by decide)
            · simp [Instances.DurationCurve.durationSpec, hout] at h
        | _ => simp [Instances.DurationCurve.durationSpec] at h

theorem describePayload_pitch_rejects_duration (payload : PinPayload)
    (hdur : payload.schema = .phonemeDurationV2) :
    ∃ err, describePayload .pitch payload = .error err := by
  cases payload <;>
    first | exact ⟨_, rfl⟩ | (simp only [PinPayload.schema] at hdur; exact absurd hdur (by decide))

theorem describePayload_duration_rejects_pitch (payload : PinPayload)
    (hpitch :
      payload.schema = .scorePitchV2 ∨ payload.schema = .pitchCurveV2) :
    ∃ err, describePayload .duration payload = .error err := by
  cases payload <;>
    first | exact ⟨_, rfl⟩ | (simp only [PinPayload.schema] at hpitch; exact absurd hpitch (by decide))

theorem describePayload_rejects_cross_channel_modelOutput
    (outPayload : Output.OutputPayload) :
    describePayload .pitch (.modelOutputV1 .duration outPayload) =
      .error (.channelPayloadMismatch .pitch .modelOutputV1) ∧
    describePayload .duration (.modelOutputV1 .pitch outPayload) =
      .error (.channelPayloadMismatch .duration .modelOutputV1) := by
  constructor <;> rfl

-- ============================================================
-- 2. Phonology Digest 门禁、Base 推导与 Mount 校验
-- ============================================================

theorem correspondence_requires_phonologyDigest_when_voicebank_present
    (trackId : TrackId) (notes : List PinNote) (vb : String) (noteId : ElemId)
    (desc : Descriptor) (hco : desc.baseSchema = .phonemeCorrespondenceV1) :
    deriveBase trackId notes (some vb) none noteId desc =
      .error (.missingPhonologyDigest trackId) := by
  simp [deriveBase, deriveBaseWith, defaultBaseProviders, lookupAssoc, hco,
    ensurePhonologyDigest, BaseSchema.scoreRegionV1, BaseSchema.phonemeCorrespondenceV1]

theorem score_base_ignores_missing_phonologyDigest
    (trackId : TrackId) (notes : List PinNote) (vb : String) (noteId : ElemId)
    (note : PinNote) (hfound : findNote notes noteId = some note)
    (desc : Descriptor) (hscore : desc.baseSchema = .scoreRegionV1) :
    deriveBase trackId notes (some vb) none noteId desc =
      .ok (.scoreRegionV1 (deriveScoreRegionV1 trackId note)) := by
  simp [deriveBase, deriveBaseWith, defaultBaseProviders, lookupAssoc, hscore, hfound,
    BaseSchema.scoreRegionV1, BaseSchema.phonemeCorrespondenceV1]

theorem deriveBase_rejects_modelOutput
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String) (noteId : ElemId) :
    deriveBase trackId notes vb ph noteId modelOutputDescriptor =
      .error .outputExtractionRequired := by
  simp [deriveBase, deriveBaseWith, defaultBaseProviders, lookupAssoc,
    modelOutputDescriptor, BaseSchema.scoreRegionV1, BaseSchema.phonemeCorrespondenceV1,
    BaseSchema.modelOutputBaseV1]

theorem mountBase_rejects_schema_mismatch
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String) (noteId : ElemId)
    (desc : Descriptor) (base : PinBase) (hne : base.schema ≠ desc.baseSchema) :
    mountBase trackId notes vb ph noteId desc (some base) =
      .error (.pinBaseSchemaMismatch desc.baseSchema base.schema) := by
  have hbeq : (base.schema == desc.baseSchema) = false := beq_false_of_ne hne
  simp [mountBase, hbeq]

-- ============================================================
-- 3. 可表达性（`expressible`）
-- ============================================================

private theorem checkPitchOffsets_ok_iff (noteId : ElemId) (span : Int) (offsets : List Int) :
    checkPitchOffsets noteId span offsets = .ok () ↔
      ∀ offset ∈ offsets, 0 ≤ offset ∧ offset < span := by
  induction offsets with
  | nil => simp [checkPitchOffsets]
  | cons o rest ih =>
      simp only [checkPitchOffsets, List.mem_cons]
      by_cases h : 0 ≤ o ∧ o < span
      · simp [h, ih]
      · simp [h]

private theorem expressible_eq_find_bind {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload) :
    expressible notes np noteId payload =
      (Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels payload).bind
        (fun sp => sp.expressible
          { notes := notes, phonemeLength := fun id => Option.map List.length (np id) }
          noteId payload) := rfl

theorem expressible_scorePitchV2_iff {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (values : List (Int × Pitch)) :
    expressible notes np noteId (.scorePitchV2 values) = .ok () ↔
      ∃ note, findNote notes noteId = some note ∧
        ∀ offset ∈ values.map Prod.fst,
          0 ≤ offset ∧ offset < (note.endTick : Int) - (note.startTick : Int) := by
  rw [expressible_eq_find_bind, findForPayload_scorePitchV2]
  simp only [Except.bind]
  change (match findNote notes noteId with
    | none => Except.error (LifecycleError.unknownNote noteId)
    | some note => checkPitchOffsets noteId ((note.endTick : Int) - (note.startTick : Int))
        (values.map Prod.fst)) = .ok () ↔ _
  cases hfind : findNote notes noteId with
  | none => simp
  | some note =>
      simp only [checkPitchOffsets_ok_iff]
      constructor
      · intro h
        exact ⟨note, rfl, h⟩
      · rintro ⟨n, hn, h⟩
        cases hn
        exact h

theorem expressible_pitchCurveV2_ignores_handles {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (points : List CurvePointV2)
    (leftFn rightFn : CurvePointV2 → Option (Int × Coord)) :
    expressible notes np noteId
        (.pitchCurveV2 (points.map fun pt =>
          { pt with handleLeft := leftFn pt, handleRight := rightFn pt })) =
      expressible notes np noteId (.pitchCurveV2 points) := by
  rw [expressible_eq_find_bind, expressible_eq_find_bind,
    findForPayload_pitchCurveV2, findForPayload_pitchCurveV2]
  simp only [Except.bind]
  change (match findNote notes noteId with
    | none => Except.error (LifecycleError.unknownNote noteId)
    | some note => checkPitchOffsets noteId ((note.endTick : Int) - (note.startTick : Int))
        ((points.map fun pt =>
          { pt with handleLeft := leftFn pt, handleRight := rightFn pt }).map CurvePointV2.offsetTick)) =
    (match findNote notes noteId with
     | none => Except.error (LifecycleError.unknownNote noteId)
     | some note => checkPitchOffsets noteId ((note.endTick : Int) - (note.startTick : Int))
         (points.map CurvePointV2.offsetTick))
  cases findNote notes noteId with
  | none => rfl
  | some note =>
      dsimp only
      have hmap :
          (points.map fun pt =>
            { pt with handleLeft := leftFn pt, handleRight := rightFn pt }).map
            CurvePointV2.offsetTick =
          points.map CurvePointV2.offsetTick := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]

private theorem checkDurationV2Values_ok_implies {Ph : Type} (noteId : ElemId)
    (membership : Membership) (seq : List Ph) (values : List SegmentDuration)
    (hok : checkDurationV2Values noteId membership seq values = .ok ()) :
    ∀ v ∈ values,
      0 < v.durationTick ∧
      v.segment.unit = membership.headId ∧
      v.segment.member = membership.memberIndex ∧
      v.segment.index < seq.length := by
  induction values with
  | nil => intro v hv; cases hv
  | cons v rest ih =>
      simp only [checkDurationV2Values, checkDurationV2Length] at hok
      by_cases hdur : v.durationTick ≤ 0
      · simp [hdur] at hok
      · by_cases href : v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex
        · simp [hdur, href] at hok
        · by_cases hidx : v.segment.index < seq.length
          · simp only [hdur, ↓reduceIte, href, hidx] at hok
            intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hrest
            · have hunit : w.segment.unit = membership.headId := by
                by_cases hu : w.segment.unit = membership.headId
                · exact hu
                · exact False.elim (href (Or.inl hu))
              have hmemIdx : w.segment.member = membership.memberIndex := by
                by_cases hm : w.segment.member = membership.memberIndex
                · exact hm
                · exact False.elim (href (Or.inr hm))
              exact ⟨by omega, hunit, hmemIdx, hidx⟩
            · exact ih hok w hrest
          · simp [hdur, href, hidx] at hok

theorem expressible_durationV2_checks_unit_member_and_bounds {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId)
    (values : List SegmentDuration)
    (hok : expressible notes np noteId (.phonemeDurationV2 values) = .ok ()) :
    ∃ membership seq,
      findMembership (membershipsOf notes) noteId = some membership ∧
      np noteId = some seq ∧
      ∀ v ∈ values,
        0 < v.durationTick ∧
        v.segment.unit = membership.headId ∧
        v.segment.member = membership.memberIndex ∧
        v.segment.index < seq.length := by
  rw [expressible_eq_find_bind, findForPayload_phonemeDurationV2] at hok
  simp only [Except.bind] at hok
  change (match findMembership (membershipsOf notes) noteId with
    | none => Except.error (LifecycleError.unknownNote noteId)
    | some membership =>
        match Option.map List.length (np noteId) with
        | none => Except.error (LifecycleError.unknownNote noteId)
        | some seqLen => checkDurationV2Length noteId membership seqLen values) = .ok () at hok
  cases hmem : findMembership (membershipsOf notes) noteId with
  | none => rw [hmem] at hok; cases hok
  | some membership =>
      cases hnp : np noteId with
      | none => rw [hmem, hnp] at hok; cases hok
      | some seq =>
          rw [hmem, hnp] at hok
          exact ⟨membership, seq, rfl, rfl,
            checkDurationV2Values_ok_implies noteId membership seq values hok⟩

theorem expressible_durationV2_rejects_mismatch {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId)
    (membership : Membership) (seq : List Ph) (v : SegmentDuration)
    (hmem : findMembership (membershipsOf notes) noteId = some membership)
    (hnp : np noteId = some seq)
    (hdur : 0 < v.durationTick)
    (hmis : v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex) :
    expressible notes np noteId (.phonemeDurationV2 [v]) =
      .error (.segmentRefMismatch noteId v.segment) := by
  have hle : ¬ (v.durationTick ≤ 0) := by omega
  rw [expressible_eq_find_bind, findForPayload_phonemeDurationV2]
  simp only [Except.bind]
  simp [Instances.DurationCurve.durationSpec, hmem, hnp, hle, hmis, checkDurationV2Length]

-- ============================================================
-- 4. 重定向（`expressibleOrRedirect`）
-- ============================================================

private theorem expressibleOfFind_eq {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload) (sp : SvsCurveSpec)
    (hfind : Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels payload =
      .ok sp) :
    expressible notes np noteId payload =
      sp.expressible { notes := notes, phonemeLength := fun id => Option.map List.length (np id) }
        noteId payload := by
  rw [expressible_eq_find_bind, hfind]
  rfl

private theorem eor_eq_check_of_redirect_none {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload) (sp : SvsCurveSpec)
    (hfind : Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels payload =
      .ok sp)
    (hred : ∀ ctx, sp.redirect ctx noteId payload = none) :
    expressibleOrRedirect notes np noteId payload =
      Generic.PinBinding.checkOrRedirect (expressible notes np noteId)
        (redirectPayload notes noteId) payload := by
  have hexp := expressibleOfFind_eq notes np noteId payload sp hfind
  have hredp : redirectPayload notes noteId payload = none := by
    simp [redirectPayload, hfind, hred]
  conv =>
    lhs
    simp only [expressibleOrRedirect, Generic.CurveChannel.expressibleOrRedirect, hfind, Except.bind]
  conv =>
    rhs
    simp only [Generic.PinBinding.checkOrRedirect]
    rw [hexp, hredp]
  simp only [hred]
  cases hexp_e : sp.expressible
      { notes := notes, phonemeLength := fun id => Option.map List.length (np id) } noteId payload <;>
    rfl

private theorem expressibleOrRedirect_eq_checkOrRedirect {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload) :
    expressibleOrRedirect notes np noteId payload =
      Generic.PinBinding.checkOrRedirect (expressible notes np noteId)
        (redirectPayload notes noteId) payload := by
  cases payload with
  | scorePitchV2 v =>
      exact eor_eq_check_of_redirect_none notes np noteId _ _
        (findForPayload_scorePitchV2 v) (fun _ => rfl)
  | pitchOffsetV2 v =>
      exact eor_eq_check_of_redirect_none notes np noteId _ _
        (findForPayload_pitchOffsetV2 v) (fun _ => rfl)
  | pitchCurveV2 points =>
      exact eor_eq_check_of_redirect_none notes np noteId _ _
        (findForPayload_pitchCurveV2 points) (fun _ => rfl)
  | modelOutputV1 outCh outPayload feature =>
      by_cases hc1 : outCh = "pitch"
      · subst hc1
        exact eor_eq_check_of_redirect_none notes np noteId _ _ rfl (fun _ => rfl)
      · by_cases hc2 : outCh = "duration"
        · subst hc2
          exact eor_eq_check_of_redirect_none notes np noteId _ _ rfl (fun _ => rfl)
        · have hf : Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels
              (.modelOutputV1 outCh outPayload feature) = .error .unsupportedPayload := by
            simp [Generic.CurveChannel.findForPayload, defaultCurveChannels, curveRegistryError,
              Instances.PitchCurve.pitchSpec, Instances.PitchCurve.pitchOffsetSpec,
              Instances.DurationCurve.durationSpec, Instances.PitchCurve.pitchChannel,
              Instances.PitchCurve.pitchOffsetChannel, Instances.DurationCurve.durationChannel,
              PinChannel.pitch, PinChannel.pitchOffset, PinChannel.duration,
              Output.OutputChannel.pitch, Output.OutputChannel.duration, beq_iff_eq,
              hc1, hc2]
          simp [expressibleOrRedirect, Generic.CurveChannel.expressibleOrRedirect,
            Generic.PinBinding.checkOrRedirect, expressible_eq_find_bind, redirectPayload,
            hf, Except.bind]
  | phonemeDurationV2 values =>
      have hfind := findForPayload_phonemeDurationV2 values
      have hexp := expressibleOfFind_eq notes np noteId (.phonemeDurationV2 values) _ hfind
      have hredp : redirectPayload notes noteId (.phonemeDurationV2 values) =
          Instances.DurationCurve.durationSpec.redirect
            { notes := notes, phonemeLength := fun id => Option.map List.length (np id) }
            noteId (.phonemeDurationV2 values) := by
        simp [redirectPayload, hfind, Instances.DurationCurve.durationSpec]
      conv =>
        lhs
        simp only [expressibleOrRedirect, Generic.CurveChannel.expressibleOrRedirect, hfind,
          Except.bind]
      conv =>
        rhs
        simp only [Generic.PinBinding.checkOrRedirect]
        rw [hexp, hredp]
      have hexp_any : ∀ vs, expressible notes np noteId (.phonemeDurationV2 vs) =
          Instances.DurationCurve.durationSpec.expressible
            { notes := notes, phonemeLength := fun id => Option.map List.length (np id) }
            noteId (.phonemeDurationV2 vs) :=
        fun vs => expressibleOfFind_eq notes np noteId _ _ (findForPayload_phonemeDurationV2 vs)
      have hReq : Instances.DurationCurve.durationSpec.redirect
          { notes := notes, phonemeLength := fun id => Option.map List.length (np id) }
          noteId (.phonemeDurationV2 values) =
          (match findMembership (membershipsOf notes) noteId with
           | none => none
           | some m =>
               if values.all (fun v => decide (0 < v.durationTick)) then
                 some (.phonemeDurationV2
                   (values.map fun v => { v with segment := segmentOf m v.segment.index }))
               else none) := rfl
      rw [hReq]
      cases hmem : findMembership (membershipsOf notes) noteId with
      | none => rfl
      | some m =>
          by_cases hall : (values.all fun v => decide (0 < v.durationTick)) = true
          · simp only [hall, ↓reduceIte, hexp_any]
            rfl
          · simp [hall]
            rfl

theorem expressibleOrRedirect_preserves_expressible {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload)
    (hok : expressible notes np noteId payload = .ok ()) :
    expressibleOrRedirect notes np noteId payload = .ok (payload, false) := by
  rw [expressibleOrRedirect_eq_checkOrRedirect]
  simp [Generic.PinBinding.checkOrRedirect, hok]

theorem expressibleOrRedirect_non_durationV2_never_redirects {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload)
    (hnot : ∀ vals, payload ≠ .phonemeDurationV2 vals)
    (eff : PinPayload) (redirected : Bool)
    (hok : expressibleOrRedirect notes np noteId payload = .ok (eff, redirected)) :
    eff = payload ∧ redirected = false := by
  rw [expressibleOrRedirect_eq_checkOrRedirect] at hok
  simp only [Generic.PinBinding.checkOrRedirect] at hok
  cases hexp : expressible notes np noteId payload with
  | ok _ =>
      rw [hexp] at hok
      cases hok
      exact ⟨rfl, rfl⟩
  | error reason =>
      rw [hexp] at hok
      have hred : redirectPayload notes noteId payload = none := by
        cases payload with
        | phonemeDurationV2 vals => exact absurd rfl (hnot vals)
        | scorePitchV2 v =>
            simp [redirectPayload, findForPayload_scorePitchV2]
            rfl
        | pitchOffsetV2 v =>
            simp [redirectPayload, findForPayload_pitchOffsetV2]
            rfl
        | pitchCurveV2 points =>
            simp [redirectPayload, findForPayload_pitchCurveV2]
            rfl
        | modelOutputV1 outCh outPayload feature =>
            by_cases hc1 : outCh = "pitch"
            · subst hc1
              simp [redirectPayload]
              rfl
            · by_cases hc2 : outCh = "duration"
              · subst hc2
                simp [redirectPayload]
                rfl
              · have hf : Generic.CurveChannel.findForPayload curveRegistryError defaultCurveChannels
                    (.modelOutputV1 outCh outPayload feature) = .error .unsupportedPayload := by
                  simp [Generic.CurveChannel.findForPayload, defaultCurveChannels, curveRegistryError,
                    Instances.PitchCurve.pitchSpec, Instances.PitchCurve.pitchOffsetSpec,
                    Instances.DurationCurve.durationSpec, Instances.PitchCurve.pitchChannel,
                    Instances.PitchCurve.pitchOffsetChannel, Instances.DurationCurve.durationChannel,
                    PinChannel.pitch, PinChannel.pitchOffset, PinChannel.duration,
                    Output.OutputChannel.pitch, Output.OutputChannel.duration, beq_iff_eq,
                    hc1, hc2]
                simp [redirectPayload, hf]
      rw [hred] at hok
      cases hok

theorem expressibleOrRedirect_preserves_original_error_when_recheck_fails {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload)
    (reason reason2 : LifecycleError)
    (hfail : expressible notes np noteId payload = .error reason)
    (hrecheck : ∀ rewritten, redirectPayload notes noteId payload = some rewritten →
      expressible notes np noteId rewritten = .error reason2) :
    expressibleOrRedirect notes np noteId payload = .error reason := by
  rw [expressibleOrRedirect_eq_checkOrRedirect]
  simp only [Generic.PinBinding.checkOrRedirect]
  rw [hfail]
  cases hred : redirectPayload notes noteId payload with
  | none => rfl
  | some rewritten =>
      dsimp only
      rw [hrecheck rewritten hred]

private theorem checkDurationV2Values_of_forall {Ph : Type} (noteId : ElemId)
    (membership : Membership) (seq : List Ph) (values : List SegmentDuration)
    (hall : ∀ v ∈ values,
      0 < v.durationTick ∧
      v.segment.unit = membership.headId ∧
      v.segment.member = membership.memberIndex ∧
      v.segment.index < seq.length) :
    checkDurationV2Values noteId membership seq values = .ok () := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
      have hv := hall v List.mem_cons_self
      have hdur : ¬ (v.durationTick ≤ 0) := by omega
      have href : ¬ (v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex) := by
        intro h
        rcases h with h1 | h2
        · exact h1 hv.2.1
        · exact h2 hv.2.2.1
      have hidx : v.segment.index < seq.length := hv.2.2.2
      simp only [checkDurationV2Values, checkDurationV2Length, hdur, ↓reduceIte, href, hidx]
      exact ih (fun w hw => hall w (List.mem_cons_of_mem _ hw))

theorem expressibleOrRedirect_durationV2_redirects_drifted_unit {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId)
    (membership : Membership) (seq : List Ph) (values : List SegmentDuration)
    (errReason : LifecycleError)
    (hmem : findMembership (membershipsOf notes) noteId = some membership)
    (hnp : np noteId = some seq)
    (hdrift : expressible notes np noteId (.phonemeDurationV2 values) = .error errReason)
    (hvalid : ∀ v ∈ values, 0 < v.durationTick ∧ v.segment.index < seq.length) :
    expressibleOrRedirect notes np noteId (.phonemeDurationV2 values) =
      .ok (.phonemeDurationV2
        (values.map fun v => { v with segment := segmentOf membership v.segment.index }), true) := by
  have hred :
      redirectPayload notes noteId (.phonemeDurationV2 values) =
        some (.phonemeDurationV2
          (values.map fun v => { v with segment := segmentOf membership v.segment.index })) := by
    simp [redirectPayload, findForPayload_phonemeDurationV2,
      Instances.DurationCurve.durationSpec, hmem]
    exact fun x hx => (hvalid x hx).1
  have hrecheck :
      expressible notes np noteId
          (.phonemeDurationV2
            (values.map fun v => { v with segment := segmentOf membership v.segment.index })) =
        .ok () := by
    rw [expressible_eq_find_bind, findForPayload_phonemeDurationV2]
    simp only [Except.bind]
    simp only [Instances.DurationCurve.durationSpec]
    simp only [hmem, hnp]
    apply checkDurationV2Values_of_forall
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩
    have hv' := hvalid v hv
    exact ⟨hv'.1, rfl, rfl, hv'.2⟩
  rw [expressibleOrRedirect_eq_checkOrRedirect]
  simp [Generic.PinBinding.checkOrRedirect, hdrift, hred, hrecheck]

-- ============================================================
-- 5. Lowering
-- ============================================================

private theorem putChannelPin_eq_of_spec (acc : LoweredPins) (ch : String) (noteId : ElemId)
    (value : LoweredPayload) (sp : SvsCurveSpec)
    (hres : Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels ch = .ok sp)
    (hmerge : sp.mergeBucket = putCurveBucket ch) :
    putChannelPin acc ch noteId value =
      (match putCurveBucket ch (Generic.CurveChannel.lookupBucket acc.buckets ch) noteId value with
       | .ok updated => .ok { buckets := LoweredPins.sortBuckets (Generic.CurveChannel.assocPut acc.buckets ch updated) }
       | .error e => .error e) := by
  simp only [putChannelPin, Generic.CurveChannel.putChannelPin, hres, Except.bind, hmerge]
  cases putCurveBucket ch (Generic.CurveChannel.lookupBucket acc.buckets ch) noteId value <;> rfl

theorem lowerOne_scorePitchV2_preserves_length_no_clamping
    (notes : List PinNote) (memberships : List Membership)
    (patchId baseDigest : String) (noteId : ElemId) (note : PinNote)
    (values : List (Int × Pitch))
    (hfound : findNote notes noteId = some note) :
    lowerOne notes memberships
        { patchId := patchId
          channel := .pitch
          noteId := noteId
          descriptor := scorePitchDescriptor
          baseDigest := baseDigest
          payload := .scorePitchV2 values } =
      .ok (.pitchPoints (lowerPitchV2 note.startTick values)) := by
  simp [lowerOne, PinPayload.schema, scorePitchDescriptor, resolve_default_pitch,
    Instances.PitchCurve.pitchSpec, Instances.PitchCurve.pitchChannel, hfound]

theorem lowerOne_pitchCurveV2_shifts_offsets_keeps_handles
    (notes : List PinNote) (memberships : List Membership)
    (patchId baseDigest : String) (noteId : ElemId) (note : PinNote)
    (points : List CurvePointV2)
    (hfound : findNote notes noteId = some note) :
    lowerOne notes memberships
        { patchId := patchId
          channel := .pitch
          noteId := noteId
          descriptor := pitchCurveDescriptor
          baseDigest := baseDigest
          payload := .pitchCurveV2 points } =
      .ok (.pitchCurve (points.map fun pt =>
        { tick := (note.startTick : Int) + pt.offsetTick
          value := pt.value
          handleLeft := pt.handleLeft
          handleRight := pt.handleRight })) := by
  simp [lowerOne, PinPayload.schema, pitchCurveDescriptor, resolve_default_pitch,
    Instances.PitchCurve.pitchSpec, Instances.PitchCurve.pitchChannel, hfound]

theorem lowerOne_durationV2_rejects_segment_mismatch
    (notes : List PinNote) (_memberships : List Membership)
    (patchId baseDigest : String) (noteId : ElemId) (membership : Membership)
    (v : SegmentDuration)
    (hmem : findMembership (membershipsOf notes) noteId = some membership)
    (hdur : 0 < v.durationTick)
    (hmis : v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex) :
    lowerOne notes _memberships
        { patchId := patchId
          channel := .duration
          noteId := noteId
          descriptor := phonemeDurationDescriptor
          baseDigest := baseDigest
          payload := .phonemeDurationV2 [v] } =
      .error (.segmentRefMismatch noteId v.segment) := by
  have hle : ¬ (v.durationTick ≤ 0) := by omega
  have hmatch : (v.segment.unit == membership.headId && v.segment.member == membership.memberIndex) = false := by
    rcases hmis with h1 | h2
    · simp [beq_false_of_ne h1]
    · simp [beq_false_of_ne h2]
  simp [lowerOne, PinPayload.schema, phonemeDurationDescriptor, resolve_default_duration,
    Instances.DurationCurve.durationSpec, Instances.DurationCurve.durationChannel, hmem,
    lowerDurationV2Values, hle, hmatch]

theorem lower_later_write_wins_non_output
    (notes : List PinNote) (pin1 pin2 : ResolvedPin) (l1 l2 : LoweredPayload)
    (hch : pin1.channel = .pitch) (hch2 : pin2.channel = .pitch)
    (hsame : pin1.noteId = pin2.noteId)
    (h1 : lowerOne notes (membershipsOf notes) pin1 = .ok l1)
    (h2 : lowerOne notes (membershipsOf notes) pin2 = .ok l2)
    (hno1 : l1.isModelOutput = false) (hno2 : l2.isModelOutput = false) :
    lower [pin1, pin2] notes =
      .ok { buckets := [(PinChannel.pitch, [(pin1.noteId, l2)])] } := by
  have hp1 : putChannelPin {} pin1.channel pin1.noteId l1 =
      .ok { buckets := [(PinChannel.pitch, [(pin1.noteId, l1)])] } := by
    rw [hch, putChannelPin_eq_of_spec _ _ _ _ Instances.PitchCurve.pitchSpec
      resolve_default_pitch rfl]
    simp [Generic.CurveChannel.lookupBucket, Generic.CurveChannel.assocLookup,
      Generic.CurveChannel.assocPut, putCurveBucket, PinChannel.pitch]
  have hp2 : putChannelPin
      { buckets := [(PinChannel.pitch, [(pin1.noteId, l1)])] } pin2.channel pin2.noteId l2 =
      .ok { buckets := [(PinChannel.pitch, [(pin1.noteId, l2)])] } := by
    rw [hch2, putChannelPin_eq_of_spec _ _ _ _ Instances.PitchCurve.pitchSpec
      resolve_default_pitch rfl]
    simp [Generic.CurveChannel.lookupBucket, Generic.CurveChannel.assocLookup,
      Generic.CurveChannel.assocPut, putCurveBucket, PinChannel.pitch, hsame, hno1, hno2]
  simp only [lower, lowerAux, h1, h2, hp1, hp2]

theorem lower_rejects_ambiguous_output_pins
    (notes : List PinNote) (pin1 pin2 : ResolvedPin) (l1 l2 : LoweredPayload)
    (hch : pin1.channel = pin2.channel) (hsame : pin1.noteId = pin2.noteId)
    (h1 : lowerOne notes (membershipsOf notes) pin1 = .ok l1)
    (h2 : lowerOne notes (membershipsOf notes) pin2 = .ok l2)
    (hout : l1.isModelOutput = true ∨ l2.isModelOutput = true) :
    lower [pin1, pin2] notes = .error (.ambiguousOutputPins pin2.channel pin2.noteId) := by
  have hor : (l1.isModelOutput || l2.isModelOutput) = true := by
    rcases hout with h1t | h2t
    · simp [h1t]
    · simp [h2t]
  have hknown : pin1.channel = PinChannel.pitch ∨ pin1.channel = PinChannel.pitchOffset ∨
      pin1.channel = PinChannel.duration := by
    unfold lowerOne at h1
    split at h1
    · contradiction
    · cases hres : Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels
          pin1.channel with
      | error e => simp [hres] at h1
      | ok sp =>
          rcases resolve_default_ok hres with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ <;> simp [hc]
  have hknown2 : pin2.channel = PinChannel.pitch ∨ pin2.channel = PinChannel.pitchOffset ∨
      pin2.channel = PinChannel.duration := by
    rw [← hch]
    exact hknown
  have run_case : ∀ (c : PinChannel) (sp : SvsCurveSpec),
      pin1.channel = c → pin2.channel = c →
      Generic.CurveChannel.resolve curveRegistryError defaultCurveChannels c = .ok sp →
      sp.mergeBucket = putCurveBucket c →
      lower [pin1, pin2] notes = .error (.ambiguousOutputPins pin2.channel pin2.noteId) := by
    intro c sp hc1 hc2 hres hmerge
    have hp1 : putChannelPin {} pin1.channel pin1.noteId l1 =
        .ok { buckets := [(c, [(pin1.noteId, l1)])] } := by
      rw [hc1, putChannelPin_eq_of_spec _ _ _ _ sp hres hmerge]
      simp [Generic.CurveChannel.lookupBucket, Generic.CurveChannel.assocLookup,
        Generic.CurveChannel.assocPut, putCurveBucket]
    have hp2 : putChannelPin
        { buckets := [(c, [(pin1.noteId, l1)])] } pin2.channel pin2.noteId l2 =
        .error (.ambiguousOutputPins c pin2.noteId) := by
      rw [hc2, putChannelPin_eq_of_spec _ _ _ _ sp hres hmerge]
      simp [Generic.CurveChannel.lookupBucket, Generic.CurveChannel.assocLookup,
        putCurveBucket, hsame, hor]
    rw [hc2]
    simp only [lower, lowerAux, h1, h2, hp1, hp2]
  rcases hknown with hc | hc | hc
  · exact run_case _ Instances.PitchCurve.pitchSpec hc (hch.symm.trans hc) resolve_default_pitch rfl
  · exact run_case _ Instances.PitchCurve.pitchOffsetSpec hc (hch.symm.trans hc)
      resolve_default_pitchOffset rfl
  · exact run_case _ Instances.DurationCurve.durationSpec hc (hch.symm.trans hc)
      resolve_default_duration rfl


-- ============================================================
-- 6. 身份裁决与三阶段 `checkedProbe`
-- ============================================================

private def emptySpace : Space ElemId :=
  { ids := [], seen := [], version := 0, baseVersion := 0, log := [] }

theorem adjudicate_skips_modelOutputV1
    (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (vb ph : Option String) (patches : List SvsPatch)
    (hall : ∀ p ∈ patches, p.payload.isModelOutput = true) :
    adjudicate digest trackId notes vb ph patches = [] := by
  unfold adjudicate
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  simp [adjudicateOne, hall p hp]

private def staticIssueOf (space : Space ElemId) (trackId : TrackId) (p : SvsPatch) : Option CheckIssue :=
  if p.alignedIn space then none
  else some
    { stage := .static
      trackId := trackId
      patchId := some p.pid
      noteId := some p.noteId
      channel := p.pinChannel?
      reason := .staticTransportFailed (.discarded "unaligned") }

/-- 现有入口直接复用公共成功契约，不重证一份独立的控制流性质。 -/
theorem checkedProbe_passed_iff_stages_clean (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote)
    (vb ph : Option String) (patches : List SvsPatch)
    (probe : ProbeInput) (pins : LoweredPins)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {}) :
    let stages := checkedProbeStages digest trackId notes vb ph patches probe space extras
    checkedProbe digest trackId notes vb ph patches probe space extras = .passed pins ↔
      stages.staticIssues () = [] ∧ ∃ resolved,
        stages.resolve () = .ok resolved ∧ stages.lower resolved = .ok pins ∧
        stages.modelIssues pins = [] ∧ stages.identityIssues () = [] := by
  dsimp only
  rw [← Generic.pipeline_passed_iff]
  unfold checkedProbe
  cases Generic.runCheckPipeline
    (checkedProbeStages digest trackId notes vb ph patches probe space extras) <;>
    simp [Generic.PipelineOutcome.fold]

theorem checkedProbe_static_vetoes_before_lowering
    (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (bad : SvsPatch) (hmem : bad ∈ patches)
    (space : Space ElemId := emptySpace) (extras : SvsExtras := {})
    (hunaligned : bad.alignedIn space = false) :
    ∃ issues, checkedProbe digest trackId notes vb ph patches probe space extras = .failed issues ∧
      ({ stage := .static
         trackId := trackId
         patchId := some bad.pid
         noteId := some bad.noteId
         channel := bad.pinChannel?
         reason := .staticTransportFailed (.discarded "unaligned") } : CheckIssue) ∈ issues := by
  let target : CheckIssue :=
    { stage := .static
      trackId := trackId
      patchId := some bad.pid
      noteId := some bad.noteId
      channel := bad.pinChannel?
      reason := .staticTransportFailed (.discarded "unaligned") }
  have hmemStatic : target ∈ patches.filterMap (staticIssueOf space trackId) := by
    rw [List.mem_filterMap]
    exact ⟨bad, hmem, by simp [staticIssueOf, target, hunaligned]⟩
  refine ⟨patches.filterMap (staticIssueOf space trackId), ?_, hmemStatic⟩
  unfold checkedProbe
  rw [Generic.pipeline_static_veto]
  · rfl
  · exact List.ne_nil_of_mem hmemStatic

theorem checkedProbe_lowering_failure_includes_identity_conflicts
    (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (resolved : List ResolvedPin) (pinErr : LifecycleError)
    (space : Space ElemId := emptySpace) (extras : SvsExtras := {})
    (hstatic : ∀ p ∈ patches, p.alignedIn space = true)
    (hres : resolvePins trackId patches extras = .ok resolved)
    (hlow : lower resolved notes = .error pinErr) :
    checkedProbe digest trackId notes vb ph patches probe space extras =
      .failed (({ stage := .pin, trackId := trackId, reason := pinErr } : CheckIssue) ::
        adjudicate digest trackId notes vb ph patches extras) := by
  have hempty : patches.filterMap (staticIssueOf space trackId) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    simp [staticIssueOf, hstatic p hp]
  unfold checkedProbe
  rw [Generic.pipeline_lower_failure_collects_identity _ resolved pinErr hempty hres hlow]
  rfl

theorem checkedProbe_passed_iff_clean
    (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (probe : ProbeInput)
    (pins : LoweredPins)
    (space : Space ElemId := emptySpace) (extras : SvsExtras := {}) :
    checkedProbe digest trackId notes vb ph patches probe space extras = .passed pins ↔
      (∀ p ∈ patches, p.alignedIn space = true) ∧
      ∃ resolved,
        resolvePins trackId patches extras = .ok resolved ∧
        lower resolved notes = .ok pins ∧
        probe.modelErrors = [] ∧
        adjudicate digest trackId notes vb ph patches extras = [] := by
  simpa [checkedProbeStages, List.filterMap_eq_nil_iff] using
    checkedProbe_passed_iff_stages_clean digest trackId notes vb ph patches probe pins space extras

-- ============================================================
-- 7. `planRepatch` / `runRepatch`、`replacePin` 与 History 纪律
-- ============================================================

theorem svsCommand_replayConsistent :
    History.ReplayConsistent (Command.executeReplay (V := PinNote) (Meta := Unit) (Extras := SvsExtras)
      (Payload := PinPayload) defaultPatchIdMinter) :=
  Command.executeReplay_replayConsistent defaultPatchIdMinter

theorem planRepatch_all_degraded_empty_batch {Ph : Type}
    (digest : PinBase → String) (trackId : TrackId) (notes : List PinNote)
    (vb ph : Option String) (np : NotePhonemes Ph) (targets : List (SvsPatch × String))
    (extras : SvsExtras := {})
    (hfail : ∀ target ∈ targets,
      ∃ reason, planRepatchOne digest trackId notes vb ph np target.1 target.2 extras = .error reason) :
    (planRepatch digest trackId notes vb ph np targets extras).discards = [] ∧
      (planRepatch digest trackId notes vb ph np targets extras).attaches = [] :=
  Generic.plan_all_degraded_empty (repatchPolicy digest trackId notes vb ph np extras) targets hfail

theorem runRepatch_no_edge_when_all_degraded {Ph : Type} (digest : PinBase → String)
    (h : SvsHistory) (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (targets : List (PatchId × PatchId)) (pin : NodeId) (plan : RepatchPlan)
    (prepared : prepareRepatch digest h trackId vb ph np targets pin = .ok plan)
    (hdisc : plan.discards = []) (hatt : plan.attaches = []) :
    runRepatch digest h trackId vb ph np targets pin = .ok (h, plan) := by
  simp [runRepatch, prepared, hdisc, hatt]

theorem runRepatch_nonempty_single_edge_and_undo_restores {Ph : Type}
    {sem : Nat → SvsWorkspace} {h h' : SvsHistory}
    (hv : History.Valid (Command.executeReplay defaultPatchIdMinter) sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (digest : PinBase → String) (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (targets : List (PatchId × PatchId)) (pin : NodeId) (plan : RepatchPlan)
    (hne : plan.discards ≠ [] ∨ plan.attaches ≠ [])
    (hrun : runRepatch digest h trackId vb ph np targets pin = .ok (h', plan)) :
    h'.seq = h.seq + 1 ∧ h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo (Command.executeReplay defaultPatchIdMinter) h' = .ok hPrev ∧
      hPrev.present = h.present := by
  unfold runRepatch at hrun
  split at hrun <;> try cases hrun
  split at hrun
  · cases hrun
    simp_all
  · split at hrun <;> try contradiction
    next nextHist committed =>
      cases hrun
      exact Generic.run_single_edge_and_undo_restores (Command.executeReplay defaultPatchIdMinter)
        svsCommand_replayConsistent hv hmax htip _ (some pin) (some "repatch") committed


theorem replacePin_rejects_modelOutput_target {Ph : Type}
    (digest : PinBase → String) (h : SvsHistory) (trackId : TrackId)
    (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (oldPatch : SvsPatch)
    (oldDesc newDesc : Descriptor) (newPayload : PinPayload) (pin : Option NodeId)
    (track : SvsTrack) (htrack : Workspace.fetchTrack h.present trackId = .ok track)
    (hfound : findAlivePatch track.patches patchId = some oldPatch)
    (hsem : oldPatch.semanticsImplemented track.extras = true)
    (hch : oldPatch.pinChannel? = some .pitch)
    (hdescOld : describePayload .pitch oldPatch.payload = .ok oldDesc)
    (hdescNew : describePayload .pitch newPayload = .ok newDesc)
    (htarget : newDesc.payloadSchema = .modelOutputV1) :
    replacePin digest h trackId vb ph np patchId newPatchId newPayload pin =
      .error .outputExtractionRequired := by
  have hcant : canReplace oldDesc.payloadSchema .modelOutputV1 = false :=
    NeumeCore.replacePin_rejects_modelOutput_target oldDesc.payloadSchema
  unfold replacePin
  simp only [htrack, hfound, hsem, hch, hdescOld, hdescNew, htarget, hcant,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]

theorem svsHistoryRun_single_edge {sem : Nat → SvsWorkspace} {h h' : SvsHistory}
    (hv : History.Valid (Command.executeReplay defaultPatchIdMinter) sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (cmd : SvsCommand) (pin : Option NodeId) (label : Option String)
    (hrun : History.run (Command.executeReplay defaultPatchIdMinter) h cmd pin label = .ok h') :
    h'.seq = h.seq + 1 ∧ h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo (Command.executeReplay defaultPatchIdMinter) h' = .ok hPrev ∧
      hPrev.present = h.present :=
  Generic.run_single_edge_and_undo_restores (Command.executeReplay defaultPatchIdMinter)
    svsCommand_replayConsistent hv hmax htip cmd pin label hrun

theorem replacePin_single_edge_and_undo_restores {Ph : Type}
    (digest : PinBase → String) {sem : Nat → SvsWorkspace}
    {h h' : SvsHistory} (hv : History.Valid (Command.executeReplay defaultPatchIdMinter) sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (trackId : TrackId) (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (newPayload : PinPayload) (pin : Option NodeId)
    (outSchema : PayloadSchema)
    (hrep : replacePin digest h trackId vb ph np patchId newPatchId newPayload pin =
      .ok (h', newPatchId, outSchema)) :
    h'.seq = h.seq + 1 ∧
    h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo (Command.executeReplay defaultPatchIdMinter) h' = .ok hPrev ∧
      hPrev.present = h.present := by
  unfold replacePin at hrep
  repeat first | contradiction | split at hrep
  dsimp only at hrep
  cases committed : History.run (Command.executeReplay defaultPatchIdMinter) h
      _ pin (some "replace_pin") with
  | error reason => rw [committed] at hrep; cases reason <;> simp at hrep
  | ok next =>
      rw [committed] at hrep
      cases hrep
      exact svsHistoryRun_single_edge hv hmax htip _ pin (some "replace_pin") committed

theorem replacePin_stalePin_rejected {Ph : Type}
    (digest : PinBase → String) (h : SvsHistory) (trackId : TrackId)
    (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (oldPatch : SvsPatch)
    (oldDesc newDesc : Descriptor) (newPayload : PinPayload)
    (freshBase : PinBase) (pin : NodeId)
    (track : SvsTrack) (htrack : Workspace.fetchTrack h.present trackId = .ok track)
    (hfound : findAlivePatch track.patches patchId = some oldPatch)
    (hsem : oldPatch.semanticsImplemented track.extras = true)
    (hch : oldPatch.pinChannel? = some .pitch)
    (hdescOld : describePayload .pitch oldPatch.payload = .ok oldDesc)
    (hdescNew : describePayload .pitch newPayload = .ok newDesc)
    (hcan : canReplace oldDesc.payloadSchema newDesc.payloadSchema = true)
    (hexp : expressible track.notes np oldPatch.noteId newPayload = .ok ())
    (hbase : deriveBase trackId track.notes vb ph oldPatch.noteId newDesc = .ok freshBase)
    (hne : pin ≠ h.cursor) :
    replacePin digest h trackId vb ph np patchId newPatchId newPayload (some pin) =
      .error (.stalePin pin h.cursor) := by
  unfold replacePin
  simp only [htrack, hfound, hsem, hch, hdescOld, hdescNew, hcan, hexp, hbase,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    History.run_stalePin (Command.executeReplay defaultPatchIdMinter) h _ _ hne]

theorem tempo_reprojects_tick {Ph : Type} (notes : List PinNote) (probe : NotePhonemes Ph)
    (startOf : SegmentRef → Option Coord) (note : PinNote) (offset : Int) (value : Pitch)
    (found : findNote notes note.id = some note)
    (valid : expressibleOrRedirect notes probe note.id (.scorePitchV2 [(offset, value)]) =
      .ok (.scorePitchV2 [(offset, value)], false))
    (warp : Warp) (frame : Coord)
    (mapped : Warp.evalAt warp ((note.startTick : Coord) + offset) = some frame) :
    projectIntent warp notes probe startOf note.id (.scorePitchV2 [(offset, value)]) =
      .ok [.point .pitch frame (.absolute value)] := by
  simp [projectIntent, valid, findForPayload_scorePitchV2, Instances.PitchCurve.pitchSpec,
    Instances.PitchCurve.pitchChannel, found, frameAtWarp, mapped, Except.mapError, bind, Except.bind,
    pure, Except.pure, List.mapM, List.mapM.loop]

end NeumeCore.PinLifecycle
