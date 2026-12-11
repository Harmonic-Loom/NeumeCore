import NeumeCore.SVS.PinLifecycle
import NeumeCore.SVS.PinLaws
import NeumeCore.Generic.HistoryLaws
import NeumeCore.Instances.PinLifecycleCompatibility

/-!
# NeumeCore.PinLifecycleLaws

D4 Pin 生命周期编排的机器验证定理（对应 `NeumeCore.PinLifecycle`）：
1. `describePayload` 通道隔离与自描述一致性；
2. `ensurePhonologyDigest` 声库缺失门禁、`deriveBase` 拒绝 `modelOutputV1`、`mountBase` schema 校验；
3. `expressible` 界内充要条件、`pitchCurveV2` 忽略 handle、`phonemeDurationV2` ref 与界内检查；
4. `expressibleOrRedirect` 优先保留已可表达负载、仅对 `phonemeDurationV2` 机械重定、复核失败保留原错；
5. `Lower.lower` 不裁剪越界 offset、保留 Bezier handle、拒绝 `segmentRefMismatch`、非输出 later-write-wins、输出 pin 冲突必拒与 `loweredPins` 回退矩阵；
6. `adjudicate` 跳过 `modelOutputV1` 与三阶段 `checkedProbe`（静态短路、lowering 失败仍聚合身份冲突、全空方可通过）；
7. `planRepatch` / `runRepatch` / `replacePin` 与 `History` 集成（全降级零历史边、非空单边且一步 undo 精确还原、陈旧 pin 拒绝、世代降级与输出隔离）。
-/

set_option autoImplicit false

namespace NeumeCore.PinLifecycle

open NeumeCore

-- ============================================================
-- 1. Channel/Payload 分派隔离
-- ============================================================

theorem describePayload_matches_describe (ch : PinChannel) (payload : PinPayload)
    (desc : Descriptor) (h : describePayload ch payload = .ok desc) :
    desc = describe payload.schema := by
  cases ch <;> cases payload
  case pitch.modelOutputV1 outCh outPayload =>
    cases outCh <;> cases outPayload <;>
      (simp [describePayload, PinPayload.schema] at h; try (subst h; rfl))
  case duration.modelOutputV1 outCh outPayload =>
    cases outCh <;> cases outPayload <;>
      (simp [describePayload, PinPayload.schema] at h; try (subst h; rfl))
  all_goals
    simp [describePayload, PinPayload.schema] at h
    try (subst h; rfl)

theorem describePayload_pitch_rejects_duration (payload : PinPayload)
    (hdur : payload.schema = .phonemeDurationV1 ∨ payload.schema = .phonemeDurationV2) :
    ∃ err, describePayload .pitch payload = .error err := by
  cases payload <;> simp [PinPayload.schema] at hdur
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem describePayload_duration_rejects_pitch (payload : PinPayload)
    (hpitch : payload.schema = .pitchPointsV1 ∨ payload.schema = .pitchCurveV1 ∨
      payload.schema = .scorePitchV2 ∨ payload.schema = .pitchCurveV2) :
    ∃ err, describePayload .duration payload = .error err := by
  cases payload <;> simp [PinPayload.schema] at hpitch
  all_goals exact ⟨_, rfl⟩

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
  simp [deriveBase, hco, ensurePhonologyDigest]

theorem score_base_ignores_missing_phonologyDigest
    (trackId : TrackId) (notes : List PinNote) (vb : String) (noteId : ElemId)
    (note : PinNote) (hfound : findNote notes noteId = some note)
    (desc : Descriptor) (hscore : desc.baseSchema = .scoreRegionV1) :
    deriveBase trackId notes (some vb) none noteId desc =
      .ok (.scoreRegionV1 (deriveScoreRegionV1 trackId note)) := by
  simp [deriveBase, hscore, hfound]

theorem deriveBase_rejects_modelOutput
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String) (noteId : ElemId) :
    deriveBase trackId notes vb ph noteId (describe .modelOutputV1) =
      .error .outputExtractionRequired := by
  rfl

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

theorem expressible_scorePitchV2_iff {Ph : Type} (notes : List PinNote)
    (np : NotePhonemes Ph) (noteId : ElemId) (values : List (Int × Coord)) :
    expressible notes np noteId (.scorePitchV2 values) = .ok () ↔
      ∃ note, findNote notes noteId = some note ∧
        ∀ offset ∈ values.map Prod.fst,
          0 ≤ offset ∧ offset < (note.endTick : Int) - (note.startTick : Int) := by
  unfold expressible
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
  unfold expressible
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
      simp only [checkDurationV2Values] at hok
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
  unfold expressible at hok
  cases hmem : findMembership (membershipsOf notes) noteId with
  | none => simp [hmem] at hok
  | some membership =>
      rw [hmem] at hok
      cases hnp : np noteId with
      | none => simp [hnp] at hok
      | some seq =>
          rw [hnp] at hok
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
  simp [expressible, hmem, hnp, checkDurationV2Values, hle, hmis]

-- ============================================================
-- 4. 重定向（`expressibleOrRedirect`）
-- ============================================================

theorem expressibleOrRedirect_preserves_expressible {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload)
    (hok : expressible notes np noteId payload = .ok ()) :
    expressibleOrRedirect notes np noteId payload = .ok (payload, false) := by
  simp [expressibleOrRedirect, hok]

theorem expressibleOrRedirect_non_durationV2_never_redirects {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload)
    (hnot : ∀ vals, payload ≠ .phonemeDurationV2 vals)
    (eff : PinPayload) (redirected : Bool)
    (hok : expressibleOrRedirect notes np noteId payload = .ok (eff, redirected)) :
    eff = payload ∧ redirected = false := by
  unfold expressibleOrRedirect at hok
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
        | _ => rfl
      rw [hred] at hok
      cases hok

theorem expressibleOrRedirect_preserves_original_error_when_recheck_fails {Ph : Type}
    (notes : List PinNote) (np : NotePhonemes Ph) (noteId : ElemId) (payload : PinPayload)
    (reason reason2 : LifecycleError)
    (hfail : expressible notes np noteId payload = .error reason)
    (hrecheck : ∀ rewritten, redirectPayload notes noteId payload = some rewritten →
      expressible notes np noteId rewritten = .error reason2) :
    expressibleOrRedirect notes np noteId payload = .error reason := by
  unfold expressibleOrRedirect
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
      simp only [checkDurationV2Values, hdur, ↓reduceIte, href, hidx]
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
  have hallPos : (values.all fun v => decide (0 < v.durationTick)) = true := by
    rw [List.all_eq_true]
    intro v hv
    exact decide_eq_true (hvalid v hv).1
  have hred :
      redirectPayload notes noteId (.phonemeDurationV2 values) =
        some (.phonemeDurationV2
          (values.map fun v => { v with segment := segmentOf membership v.segment.index })) := by
    simp [redirectPayload, hmem, hallPos]
  have hrecheck :
      expressible notes np noteId
          (.phonemeDurationV2
            (values.map fun v => { v with segment := segmentOf membership v.segment.index })) =
        .ok () := by
    simp only [expressible, hmem, hnp]
    apply checkDurationV2Values_of_forall
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩
    have hv' := hvalid v hv
    exact ⟨hv'.1, rfl, rfl, hv'.2⟩
  simp [expressibleOrRedirect, hdrift, hred, hrecheck]

-- ============================================================
-- 5. Lowering 与回退矩阵
-- ============================================================

theorem lowerOne_scorePitchV2_preserves_length_no_clamping
    (notes : List PinNote) (memberships : List Membership)
    (patchId baseDigest : String) (noteId : ElemId) (note : PinNote)
    (values : List (Int × Coord))
    (hfound : findNote notes noteId = some note) :
    lowerOne notes memberships
        { patchId := patchId
          channel := .pitch
          noteId := noteId
          descriptor := describe .scorePitchV2
          baseDigest := baseDigest
          payload := .scorePitchV2 values } =
      .ok (.pitchPoints (lowerPitchV2 note.startTick values)) := by
  simp [lowerOne, PinPayload.schema, describe, hfound]

theorem lowerOne_pitchCurveV2_shifts_offsets_keeps_handles
    (notes : List PinNote) (memberships : List Membership)
    (patchId baseDigest : String) (noteId : ElemId) (note : PinNote)
    (points : List CurvePointV2)
    (hfound : findNote notes noteId = some note) :
    lowerOne notes memberships
        { patchId := patchId
          channel := .pitch
          noteId := noteId
          descriptor := describe .pitchCurveV2
          baseDigest := baseDigest
          payload := .pitchCurveV2 points } =
      .ok (.pitchCurve (points.map fun pt =>
        { tick := (note.startTick : Int) + pt.offsetTick
          value := pt.value
          handleLeft := pt.handleLeft
          handleRight := pt.handleRight })) := by
  simp [lowerOne, PinPayload.schema, describe, hfound]

theorem lowerOne_durationV2_rejects_segment_mismatch
    (notes : List PinNote) (memberships : List Membership)
    (patchId baseDigest : String) (noteId : ElemId) (membership : Membership)
    (v : SegmentDuration)
    (hmem : findMembership memberships noteId = some membership)
    (hdur : 0 < v.durationTick)
    (hmis : v.segment.unit ≠ membership.headId ∨ v.segment.member ≠ membership.memberIndex) :
    lowerOne notes memberships
        { patchId := patchId
          channel := .duration
          noteId := noteId
          descriptor := describe .phonemeDurationV2
          baseDigest := baseDigest
          payload := .phonemeDurationV2 [v] } =
      .error (.segmentRefMismatch noteId v.segment) := by
  have hle : ¬ (v.durationTick ≤ 0) := by omega
  have hmatch : (v.segment.unit == membership.headId && v.segment.member == membership.memberIndex) = false := by
    rcases hmis with h1 | h2
    · simp [beq_false_of_ne h1]
    · simp [beq_false_of_ne h2]
  simp [lowerOne, PinPayload.schema, describe, hmem, lowerDurationV2Values, hle, hmatch]

theorem lower_later_write_wins_non_output
    (notes : List PinNote) (pin1 pin2 : ResolvedPin) (l1 l2 : LoweredPayload)
    (hch : pin1.channel = .pitch) (hch2 : pin2.channel = .pitch)
    (hsame : pin1.noteId = pin2.noteId)
    (h1 : lowerOne notes (membershipsOf notes) pin1 = .ok l1)
    (h2 : lowerOne notes (membershipsOf notes) pin2 = .ok l2)
    (hno1 : l1.isModelOutput = false) (hno2 : l2.isModelOutput = false) :
    lower [pin1, pin2] notes = .ok { pitch := [(pin1.noteId, l2)], duration := [] } := by
  simp [lower, lowerAux, h1, h2, hch, hch2, hsame, putChannelPin, lookupAssoc, putAssoc, hno1, hno2]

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
  cases hc : pin1.channel <;> rw [hc] at hch
  · simp [lower, lowerAux, h1, h2, hc, ← hch, hsame, putChannelPin, lookupAssoc, putAssoc, hor]
  · simp [lower, lowerAux, h1, h2, hc, ← hch, hsame, putChannelPin, lookupAssoc, putAssoc, hor]

theorem loweredPins_fallback_legacy_requires_checkedPins
    (caps : RuntimeCapabilities) (notes : List PinNote) (resolved : List ResolvedPin)
    (legacyChecked : LoweredPins)
    (hnolower : caps.hasLowerPins = false)
    (hlegacy : fallbackAllowed (resolved.map (fun r => r.descriptor.payloadSchema)) = true) :
    (caps.hasCheckedPins = true → loweredPins caps notes resolved legacyChecked = .ok legacyChecked) ∧
    (caps.hasCheckedPins = false → loweredPins caps notes resolved legacyChecked = .error .missingPinLowering) := by
  constructor <;> intro hchk <;> simp [loweredPins, hnolower, hlegacy, hchk]

theorem loweredPins_fallback_rejects_any_v2
    (caps : RuntimeCapabilities) (notes : List PinNote) (resolved : List ResolvedPin)
    (legacyChecked : LoweredPins) (bad : ResolvedPin)
    (hnolower : caps.hasLowerPins = false)
    (hmem : bad ∈ resolved)
    (hv2 : payloadGeneration bad.descriptor.payloadSchema ≠ 1) :
    ∃ badSchema,
      payloadGeneration badSchema ≠ 1 ∧
      loweredPins caps notes resolved legacyChecked = .error (.unsupportedPinSchema badSchema) := by
  have hfb : fallbackAllowed (resolved.map (fun r => r.descriptor.payloadSchema)) = false := by
    unfold fallbackAllowed
    rw [List.all_eq_false]
    exact ⟨bad.descriptor.payloadSchema, List.mem_map_of_mem hmem, by simp [hv2]⟩
  have hex : ∃ s ∈ resolved.map (fun r => r.descriptor.payloadSchema), decide (payloadGeneration s ≠ 1) = true :=
    ⟨bad.descriptor.payloadSchema, List.mem_map_of_mem hmem, decide_eq_true hv2⟩
  let pred : PayloadSchema → Bool := fun s => decide (payloadGeneration s ≠ 1)
  cases hfind : List.find? pred (resolved.map (fun r => r.descriptor.payloadSchema)) with
  | none =>
      rcases hex with ⟨s, hs, hpred⟩
      have hnone := List.find?_eq_none.mp hfind s hs
      exact absurd hpred (by simp [pred, hnone])
  | some s =>
      have hs : pred s = true := List.find?_some hfind
      refine ⟨s, of_decide_eq_true hs, ?_⟩
      unfold loweredPins
      dsimp only
      rw [hnolower, hfb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change
        (match List.find? pred (resolved.map (fun r => r.descriptor.payloadSchema)) with
          | some bad => Except.error (LifecycleError.unsupportedPinSchema bad)
          | none => .error LifecycleError.missingPinLowering) = _
      rw [hfind]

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

private theorem staticIssues_eq (space : Space ElemId) (trackId : TrackId) (patches : List SvsPatch) :
    patches.filterMap (fun p =>
      if p.alignedIn space then none
      else some
        ({ stage := .static
           trackId := trackId
           patchId := some p.pid
           noteId := some p.noteId
           channel := p.pinChannel?
           reason := .staticTransportFailed (.discarded "unaligned") } : CheckIssue)) =
      patches.filterMap (staticIssueOf space trackId) := by
  rfl

theorem checkedProbe_static_vetoes_before_lowering
    (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (legacyChecked : LoweredPins) (probe : ProbeInput)
    (bad : SvsPatch) (hmem : bad ∈ patches)
    (space : Space ElemId := emptySpace) (extras : SvsExtras := {})
    (hunaligned : bad.alignedIn space = false) :
    ∃ issues, checkedProbe digest caps trackId notes vb ph patches legacyChecked probe space extras = .failed issues ∧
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
  have hnonempty : !(patches.filterMap (staticIssueOf space trackId)).isEmpty = true := by
    cases hfm : patches.filterMap (staticIssueOf space trackId) with
    | nil => rw [hfm] at hmemStatic; cases hmemStatic
    | cons _ _ => rfl
  have hstatic_eq :
      patches.filterMap (fun p =>
        if p.alignedIn space then none
        else some
          ({ stage := .static
             trackId := trackId
             patchId := some p.pid
             noteId := some p.noteId
             channel := p.pinChannel?
             reason := .staticTransportFailed (.discarded "unaligned") } : CheckIssue)) =
        patches.filterMap (staticIssueOf space trackId) := rfl
  refine ⟨patches.filterMap (staticIssueOf space trackId), ?_, hmemStatic⟩
  rw [checkedProbe_eq_reference digest caps trackId notes vb ph patches legacyChecked probe space extras]
  unfold checkedProbeReference
  dsimp only
  rw [hstatic_eq]
  cases hfm : patches.filterMap (staticIssueOf space trackId) with
  | nil => rw [hfm] at hmemStatic; cases hmemStatic
  | cons hd tl => simp

theorem checkedProbe_lowering_failure_includes_identity_conflicts
    (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (legacyChecked : LoweredPins) (probe : ProbeInput)
    (resolved : List ResolvedPin) (pinErr : LifecycleError)
    (space : Space ElemId := emptySpace) (extras : SvsExtras := {})
    (hstatic : ∀ p ∈ patches, p.alignedIn space = true)
    (hres : resolvePins trackId patches extras = .ok resolved)
    (hlow : loweredPins caps notes resolved legacyChecked = .error pinErr) :
    checkedProbe digest caps trackId notes vb ph patches legacyChecked probe space extras =
      .failed (({ stage := .pin, trackId := trackId, reason := pinErr } : CheckIssue) ::
        adjudicate digest trackId notes vb ph patches extras) := by
  have hempty : patches.filterMap (staticIssueOf space trackId) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    simp [staticIssueOf, hstatic p hp]
  rw [checkedProbe_eq_reference digest caps trackId notes vb ph patches legacyChecked probe space extras]
  unfold checkedProbeReference
  change
    (if !(patches.filterMap (staticIssueOf space trackId)).isEmpty then
      CheckOutcome.failed (patches.filterMap (staticIssueOf space trackId))
    else
      match resolvePins trackId patches extras with
      | .error issue => .failed [issue]
      | .ok resolved =>
          match loweredPins caps notes resolved legacyChecked with
          | .error err =>
              let pinIssue : CheckIssue := { stage := .pin, trackId := trackId, reason := err }
              .failed (pinIssue :: adjudicate digest trackId notes vb ph patches extras)
          | .ok pins =>
              let modelIssues : List CheckIssue :=
                probe.modelErrors.map fun msg =>
                  { stage := .model, trackId := trackId, reason := .modelProbeFailed msg }
              let idIssues := adjudicate digest trackId notes vb ph patches extras
              let all := modelIssues ++ idIssues
              if all.isEmpty then .passed pins else .failed all) = _
  simp [hempty, hres, hlow]

theorem checkedProbe_passed_iff_clean
    (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (legacyChecked : LoweredPins) (probe : ProbeInput)
    (pins : LoweredPins)
    (space : Space ElemId := emptySpace) (extras : SvsExtras := {}) :
    checkedProbe digest caps trackId notes vb ph patches legacyChecked probe space extras = .passed pins ↔
      (∀ p ∈ patches, p.alignedIn space = true) ∧
      ∃ resolved,
        resolvePins trackId patches extras = .ok resolved ∧
        loweredPins caps notes resolved legacyChecked = .ok pins ∧
        probe.modelErrors = [] ∧
        adjudicate digest trackId notes vb ph patches extras = [] := by
  simpa [checkedProbeStages, List.filterMap_eq_nil_iff] using
    checkedProbe_passed_iff_stages_clean digest caps trackId notes vb ph patches legacyChecked probe pins space extras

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

theorem runRepatch_no_edge_when_all_degraded (h : SvsHistory) (trackId : TrackId) (plan : RepatchPlan)
    (pin : Option NodeId)
    (hdisc : plan.discards = []) (hatt : plan.attaches = []) :
    runRepatch h trackId plan pin = .ok h := by
  simp [runRepatch, hdisc, hatt]

theorem runRepatch_nonempty_single_edge_and_undo_restores
    {sem : Nat → SvsWorkspace} {h h' : SvsHistory}
    (hv : History.Valid (Command.executeReplay defaultPatchIdMinter) sem h)
    (hmax : 2 ≤ h.maxEdges) (htip : h.cursor = h.seq)
    (trackId : TrackId) (plan : RepatchPlan) (pin : Option NodeId)
    (hne : plan.discards ≠ [] ∨ plan.attaches ≠ [])
    (hrun : runRepatch h trackId plan pin = .ok h') :
    h'.seq = h.seq + 1 ∧
    h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo (Command.executeReplay defaultPatchIdMinter) h' = .ok hPrev ∧
      hPrev.present = h.present := by
  have hcond : (plan.discards.isEmpty && plan.attaches.isEmpty) = false := by
    rcases hne with hd | ha
    · cases hdl : plan.discards with
      | nil => exact absurd hdl hd
      | cons _ _ => simp
    · cases hal : plan.attaches with
      | nil => exact absurd hal ha
      | cons _ _ => simp
  unfold runRepatch at hrun
  rw [hcond] at hrun
  exact Generic.run_single_edge_and_undo_restores (Command.executeReplay defaultPatchIdMinter)
    svsCommand_replayConsistent hv hmax htip _ pin (some "repatch") hrun

theorem replacePin_rejects_downgrade {Ph : Type}
    (digest : PinBase → String) (h : SvsHistory) (trackId : TrackId)
    (notes : List PinNote) (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (oldPatch : SvsPatch)
    (oldDesc newDesc : Descriptor) (newPayload : PinPayload) (pin : Option NodeId)
    (extras : SvsExtras := {})
    (htrack : Workspace.fetchTrack h.present trackId = .ok (SvsTrack.ofPatches trackId [oldPatch]))
    (hfound : findAlivePatch [oldPatch] patchId = some oldPatch)
    (hsem : oldPatch.semanticsImplemented extras = true)
    (hch : oldPatch.pinChannel? = some .pitch)
    (hdescOld : describePayload .pitch oldPatch.payload = .ok oldDesc)
    (hdescNew : describePayload .pitch newPayload = .ok newDesc)
    (hnotOutput : newDesc.payloadSchema ≠ .modelOutputV1)
    (hdowngrade : payloadGeneration newDesc.payloadSchema < payloadGeneration oldDesc.payloadSchema) :
    replacePin digest h trackId notes vb ph np patchId newPatchId newPayload pin extras =
      .error (.pinSchemaDowngrade oldDesc.payloadSchema newDesc.payloadSchema) := by
  have hcant : canReplace oldDesc.payloadSchema newDesc.payloadSchema = false :=
    replacePin_no_downgrade oldDesc.payloadSchema newDesc.payloadSchema hdowngrade
  have hnotEq : (newDesc.payloadSchema == PayloadSchema.modelOutputV1) = false :=
    beq_false_of_ne hnotOutput
  unfold replacePin
  simp only [htrack, SvsTrack.ofPatches, hfound, hsem, hch, hdescOld, hdescNew, hcant, hnotEq,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem replacePin_rejects_modelOutput_target {Ph : Type}
    (digest : PinBase → String) (h : SvsHistory) (trackId : TrackId)
    (notes : List PinNote) (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (oldPatch : SvsPatch)
    (oldDesc newDesc : Descriptor) (newPayload : PinPayload) (pin : Option NodeId)
    (extras : SvsExtras := {})
    (htrack : Workspace.fetchTrack h.present trackId = .ok (SvsTrack.ofPatches trackId [oldPatch]))
    (hfound : findAlivePatch [oldPatch] patchId = some oldPatch)
    (hsem : oldPatch.semanticsImplemented extras = true)
    (hch : oldPatch.pinChannel? = some .pitch)
    (hdescOld : describePayload .pitch oldPatch.payload = .ok oldDesc)
    (hdescNew : describePayload .pitch newPayload = .ok newDesc)
    (htarget : newDesc.payloadSchema = .modelOutputV1) :
    replacePin digest h trackId notes vb ph np patchId newPatchId newPayload pin extras =
      .error .outputExtractionRequired := by
  have hcant : canReplace oldDesc.payloadSchema .modelOutputV1 = false :=
    NeumeCore.replacePin_rejects_modelOutput_target oldDesc.payloadSchema
  unfold replacePin
  simp only [htrack, SvsTrack.ofPatches, hfound, hsem, hch, hdescOld, hdescNew, htarget, hcant,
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
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (newPayload : PinPayload) (pin : Option NodeId)
    (outSchema : PayloadSchema) (extras : SvsExtras := {})
    (hrep : replacePin digest h trackId notes vb ph np patchId newPatchId newPayload pin extras =
      .ok (h', newPatchId, outSchema)) :
    h'.seq = h.seq + 1 ∧
    h'.cursor = h.seq + 1 ∧
    ∃ hPrev, History.undo (Command.executeReplay defaultPatchIdMinter) h' = .ok hPrev ∧
      hPrev.present = h.present := by
  unfold replacePin at hrep
  split at hrep <;> try cases hrep
  next track hft =>
    split at hrep <;> try cases hrep
    next oldPatch hfound =>
      by_cases hsem : oldPatch.semanticsImplemented extras = true
      · simp only [hsem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrep
        cases hch : oldPatch.pinChannel? with
        | none => simp [hch] at hrep
        | some ch =>
            rw [hch] at hrep
            cases hdo : describePayload ch oldPatch.payload with
            | error e => simp [hdo] at hrep
            | ok oldDesc =>
                cases hdn : describePayload ch newPayload with
                | error e => simp [hdo, hdn] at hrep
                | ok newDesc =>
                    simp only [hdo, hdn] at hrep
                    by_cases hcan : canReplace oldDesc.payloadSchema newDesc.payloadSchema = true
                    · simp only [hcan] at hrep
                      cases hexp : expressible notes np oldPatch.noteId newPayload with
                      | error e => simp [hexp] at hrep
                      | ok _ =>
                          cases hbase : deriveBase trackId notes vb ph oldPatch.noteId newDesc with
                          | error e => simp [hexp, hbase] at hrep
                          | ok freshBase =>
                              simp only [hexp, hbase] at hrep
                              cases hrun : History.run (Command.executeReplay defaultPatchIdMinter) h
                                  _ pin (some "replace_pin") with
                              | error he => rw [hrun] at hrep; cases he <;> simp at hrep
                              | ok nextH =>
                                  rw [hrun] at hrep
                                  cases hrep
                                  exact svsHistoryRun_single_edge hv hmax htip _ pin (some "replace_pin") hrun
                    · by_cases hout : newDesc.payloadSchema = .modelOutputV1
                      · simp only [hout] at hcan hrep
                        simp [hcan] at hrep
                      · simp [hcan, beq_false_of_ne hout] at hrep
      · simp [hsem] at hrep

theorem replacePin_stalePin_rejected {Ph : Type}
    (digest : PinBase → String) (h : SvsHistory) (trackId : TrackId)
    (notes : List PinNote) (vb ph : Option String) (np : NotePhonemes Ph)
    (patchId newPatchId : String) (oldPatch : SvsPatch)
    (oldDesc newDesc : Descriptor) (newPayload : PinPayload)
    (freshBase : PinBase) (pin : NodeId) (extras : SvsExtras := {})
    (htrack : Workspace.fetchTrack h.present trackId = .ok (SvsTrack.ofPatches trackId [oldPatch]))
    (hfound : findAlivePatch [oldPatch] patchId = some oldPatch)
    (hsem : oldPatch.semanticsImplemented extras = true)
    (hch : oldPatch.pinChannel? = some .pitch)
    (hdescOld : describePayload .pitch oldPatch.payload = .ok oldDesc)
    (hdescNew : describePayload .pitch newPayload = .ok newDesc)
    (hcan : canReplace oldDesc.payloadSchema newDesc.payloadSchema = true)
    (hexp : expressible notes np oldPatch.noteId newPayload = .ok ())
    (hbase : deriveBase trackId notes vb ph oldPatch.noteId newDesc = .ok freshBase)
    (hne : pin ≠ h.cursor) :
    replacePin digest h trackId notes vb ph np patchId newPatchId newPayload (some pin) extras =
      .error (.stalePin pin h.cursor) := by
  unfold replacePin
  simp only [htrack, SvsTrack.ofPatches, hfound, hsem, hch, hdescOld, hdescNew, hcan, hexp, hbase,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    History.run_stalePin (Command.executeReplay defaultPatchIdMinter) h _ _ hne]

end NeumeCore.PinLifecycle
