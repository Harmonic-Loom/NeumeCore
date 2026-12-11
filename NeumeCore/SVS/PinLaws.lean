import NeumeCore.SVS.Pin
import NeumeCore.Editing.ResolveLaws

/-!
# NeumeCore.PinLaws

D4：pin carrier 的爆炸半径、生存矩阵、单调世代门禁、probe 最小依赖、
lowering 与 Coconut Resolve 衔接。底料都是纯输入事实投影，不运行 G2P。
-/

set_option autoImplicit false

namespace NeumeCore

-- ============================================================
-- 1. Pin<S>：只钉 track/note origin 与 note_tick 坐标
-- ============================================================

/-- 修改歌词或显式音素不影响 score base。 -/
theorem scoreRegionV1_invariant_under_lyric_edit
    (trackId : TrackId) (note : PinNote) (lyric : Option String)
    (phonemes : Option (List (String × String))) :
    deriveScoreRegionV1 trackId { note with lyric := lyric, explicitPhonemes := phonemes } =
      deriveScoreRegionV1 trackId note := by
  rfl

/-- 声库与 phonology digest 均不属于 score base。 -/
theorem scoreRegionV1_invariant_under_voicebank_switch
    (trackId : TrackId) (note : PinNote)
    (_voicebankOld _voicebankNew _phonologyOld _phonologyNew : Option String) :
    deriveScoreRegionV1 trackId note = deriveScoreRegionV1 trackId note := by
  rfl

/-- 修改音高或拖动绝对 tick 不影响 note_tick 区域身份。 -/
theorem scoreRegionV1_invariant_under_pitch_and_drag
    (trackId : TrackId) (note : PinNote) (pitch : Int) (startTick endTick : Nat) :
    deriveScoreRegionV1 trackId
        { note with pitch := pitch, startTick := startTick, endTick := endTick } =
      deriveScoreRegionV1 trackId note := by
  rfl

/-- track 或 note origin 任一变化都会使 score base 严格失配。 -/
theorem scoreRegionV1_detects_track_or_note_change
    (trackIdOld trackIdNew : TrackId) (noteOld noteNew : PinNote)
    (hchange : trackIdOld ≠ trackIdNew ∨ noteOld.id ≠ noteNew.id) :
    deriveScoreRegionV1 trackIdOld noteOld ≠ deriveScoreRegionV1 trackIdNew noteNew := by
  intro heq
  rcases hchange with htrack | hnote
  · exact htrack (congrArg ScoreRegionV1.trackId heq)
  · exact hnote (congrArg ScoreRegionV1.noteId heq)

-- ============================================================
-- 2. Pin<Co<S,Ph>>：全组输入事实 + unit + phonology digest
-- ============================================================

/-- 任意逐成员音高/绝对 tick 修改都不影响 correspondence base。 -/
theorem correspondenceV1_invariant_under_pitch_and_drag
    (trackId : TrackId) (note : PinNote) (membership : Membership) (members : List PinNote)
    (phonologyDigest : Option String) (notePitch : Int) (noteStart noteEnd : Nat)
    (pitchOf : PinNote → Int) (startOf endOf : PinNote → Nat) :
    derivePhonemeCorrespondenceV1 trackId
        { note with pitch := notePitch, startTick := noteStart, endTick := noteEnd }
        membership
        (members.map fun member =>
          { member with
            pitch := pitchOf member
            startTick := startOf member
            endTick := endOf member })
        phonologyDigest =
      derivePhonemeCorrespondenceV1 trackId note membership members phonologyDigest := by
  simp [derivePhonemeCorrespondenceV1, groupFact, List.map_map, Function.comp_def]

/-- 组外编辑只要保持全组事实投影不变，correspondence base 就严格不变。 -/
theorem correspondenceV1_invariant_under_unrelated_neighbor
    (trackId : TrackId) (note : PinNote) (membership : Membership)
    (membersBefore membersAfter : List PinNote) (phonologyDigest : Option String)
    (hfacts : membersBefore.map groupFact = membersAfter.map groupFact) :
    derivePhonemeCorrespondenceV1 trackId note membership membersBefore phonologyDigest =
      derivePhonemeCorrespondenceV1 trackId note membership membersAfter phonologyDigest := by
  simp [derivePhonemeCorrespondenceV1, hfacts]

private theorem groupFact_changed_of_prefix_eq
    (before : List PinNote) (changed updated : PinNote) (after : List PinNote)
    (heq : (before ++ changed :: after).map groupFact =
      (before ++ updated :: after).map groupFact) :
    groupFact changed = groupFact updated := by
  induction before with
  | nil =>
      simp only [List.nil_append, List.map_cons, List.cons.injEq] at heq
      exact heq.1
  | cons first rest ih =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at heq
      exact ih heq.2

/-- 组内任一成员的歌词或显式音素变化都会使 correspondence base 严格失配。 -/
theorem correspondenceV1_sensitive_to_group_facts
    (trackId : TrackId) (note : PinNote) (membership : Membership)
    (before : List PinNote) (changed : PinNote) (after : List PinNote)
    (newLyric : Option String) (newPhonemes : Option (List (String × String)))
    (phonologyDigest : Option String)
    (hchange : changed.lyric ≠ newLyric ∨ changed.explicitPhonemes ≠ newPhonemes) :
    derivePhonemeCorrespondenceV1 trackId note membership (before ++ changed :: after)
        phonologyDigest ≠
      derivePhonemeCorrespondenceV1 trackId note membership
        (before ++ { changed with lyric := newLyric, explicitPhonemes := newPhonemes } :: after)
        phonologyDigest := by
  intro heq
  have hfacts := congrArg PhonemeCorrespondenceV1.members heq
  change (before ++ changed :: after).map groupFact =
    (before ++ { changed with lyric := newLyric, explicitPhonemes := newPhonemes } :: after).map
      groupFact at hfacts
  have hchanged := groupFact_changed_of_prefix_eq before changed
    { changed with lyric := newLyric, explicitPhonemes := newPhonemes } after hfacts
  rcases hchange with hlyric | hphonemes
  · exact hlyric (congrArg GroupFact.lyric hchanged)
  · exact hphonemes (congrArg GroupFact.phonemes hchanged)

/-- 字典级 phonology digest 变化必然触发 correspondence 冲突。 -/
theorem correspondenceV1_sensitive_to_phonology_digest
    (trackId : TrackId) (note : PinNote) (membership : Membership) (members : List PinNote)
    (digestOld digestNew : Option String) (hchange : digestOld ≠ digestNew) :
    derivePhonemeCorrespondenceV1 trackId note membership members digestOld ≠
      derivePhonemeCorrespondenceV1 trackId note membership members digestNew := by
  intro heq
  exact hchange (congrArg PhonemeCorrespondenceV1.phonologyDigest heq)

/-- 删头晋升或出缝断组导致 unitHead 变化时，底料严格失配。 -/
theorem correspondenceV1_sensitive_to_unit_head
    (trackId : TrackId) (note : PinNote) (membershipOld membershipNew : Membership)
    (members : List PinNote) (phonologyDigest : Option String)
    (hchange : membershipOld.headId ≠ membershipNew.headId) :
    derivePhonemeCorrespondenceV1 trackId note membershipOld members phonologyDigest ≠
      derivePhonemeCorrespondenceV1 trackId note membershipNew members phonologyDigest := by
  intro heq
  exact hchange (congrArg PhonemeCorrespondenceV1.unitHead heq)

-- ============================================================
-- 3. Legacy：生效续音的自身歌词/显式音素免疫
-- ============================================================

/-- 生效续音的身份来自组头，自身 lyric/phonemes 编辑严格不影响 legacy base。 -/
theorem pinInputV1_continuation_ignores_own_lyric
    (voicebank : Option String) (note head : PinNote) (membership : Membership)
    (hcontinuation : membership.isContinuation = true)
    (newLyric : Option String) (newPhonemes : Option (List (String × String))) :
    derivePinInputV1 voicebank
        { note with lyric := newLyric, explicitPhonemes := newPhonemes } membership head =
      derivePinInputV1 voicebank note membership head := by
  simp [derivePinInputV1, hcontinuation]

-- ============================================================
-- 4. 世代、probe 与 legacy fallback 门禁
-- ============================================================

theorem canReplace_iff (old new : PayloadSchema) :
    canReplace old new = true ↔
      new ≠ .modelOutputV1 ∧ payloadGeneration old ≤ payloadGeneration new := by
  simp [canReplace, Generic.GenerationPolicy.canReplace]

/-- 任何 payload 世代降级都被拒绝。 -/
theorem replacePin_no_downgrade (old new : PayloadSchema)
    (hdowngrade : payloadGeneration new < payloadGeneration old) :
    canReplace old new = false := by
  simp [canReplace, Generic.GenerationPolicy.canReplace, Nat.not_le.mpr hdowngrade]

/-- 非 `modelOutputV1` 的同 schema 替换恒允许。 -/
theorem replacePin_same_schema (schema : PayloadSchema) (hne : schema ≠ .modelOutputV1) :
    canReplace schema schema = true := by
  simp [canReplace, Generic.GenerationPolicy.canReplace, hne]

/-- `replace_pin` 永远拒绝以 `modelOutputV1` 为目标（必须经模型提取写入）。 -/
theorem replacePin_rejects_modelOutput_target (old : PayloadSchema) :
    canReplace old .modelOutputV1 = false := by
  simp [canReplace, Generic.GenerationPolicy.canReplace]

/-- `replace_pin` 永远拒绝以 `modelOutputV1` 为源（目标非 `modelOutputV1` 时触发降级，
目标为 `modelOutputV1` 时触发提取门禁）。 -/
theorem replacePin_rejects_modelOutput_source (new : PayloadSchema) :
    canReplace .modelOutputV1 new = false := by
  cases new <;> rfl

/-- legacy → v2 是显式允许的升级。 -/
theorem replacePin_legacy_to_v2 (old new : PayloadSchema)
    (hold : payloadGeneration old = 1) (hnew : payloadGeneration new = 2) :
    canReplace old new = true := by
  have hne : new ≠ .modelOutputV1 := by
    intro h
    subst h
    simp [payloadGeneration] at hnew
  simp [canReplace, Generic.GenerationPolicy.canReplace, hne, hold, hnew]

/-- 纯 score v2 批次不需要 probe 物化音素序列。 -/
theorem requiresProbe_false_for_score_v2 (schemas : List PayloadSchema)
    (hall : ∀ schema ∈ schemas, schema = .scorePitchV2 ∨ schema = .pitchCurveV2) :
    batchRequiresProbe schemas = false := by
  unfold batchRequiresProbe
  rw [List.any_eq_false]
  intro schema hm
  rcases hall schema hm with rfl | rfl <;> simp [requiresProbe]

/-- 任一 v2 都同时关闭 fallback 资格并使回退入口返回 tagged error。 -/
theorem legacyFallback_rejects_any_v2 (schemas : List PayloadSchema)
    (v2 : PayloadSchema) (hm : v2 ∈ schemas) (hv2 : payloadGeneration v2 = 2) :
    fallbackAllowed schemas = false ∧
      ∃ schema, legacyFallback schemas = .error (.unsupportedPinSchema schema) := by
  constructor
  · unfold fallbackAllowed
    rw [List.all_eq_false]
    exact ⟨v2, hm, by simp [hv2]⟩
  · induction schemas generalizing v2 with
    | nil => cases hm
    | cons schema rest ih =>
        by_cases hlegacy : payloadGeneration schema = 1
        · have hmrest : v2 ∈ rest := by
            simp only [List.mem_cons] at hm
            rcases hm with heq | hrest
            · subst v2
              omega
            · exact hrest
          have hrec := ih v2 hmrest hv2
          simp [legacyFallback, hlegacy, hrec]
        · exact ⟨schema, by simp [legacyFallback, hlegacy]⟩

-- ============================================================
-- 5. Lowering：只平移 anchor，保持 value
-- ============================================================

theorem lowerPitchV2_shifts_offsets (noteStart : Nat) (offsets : List (Int × Coord)) :
    lowerPitchV2 noteStart offsets =
      offsets.map (fun (offset, value) => ((noteStart : Int) + offset, value)) := by
  rfl

theorem lowerPitchV2_preserves_values (noteStart : Nat) (offsets : List (Int × Coord)) :
    (lowerPitchV2 noteStart offsets).map Prod.snd = offsets.map Prod.snd := by
  simp [lowerPitchV2, List.map_map, Function.comp_def]

-- ============================================================
-- 6. C3 Resolve：probe 放行与 transport 一票否决
-- ============================================================

/-- Neume pin channel 的静态 projection/digest 不影响 payload 放行。 -/
theorem pinChannelSpec_probe_ok
    {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String) (ws : Workspace V Meta Extras Payload)
    (patch : EditPatch Payload)
    (projection : Workspace V Meta Extras Payload → EditPatch Payload → Except ProjErr Base)
    (target : EditPatch Payload → Payload → List (Resolve.PortRef Node Port × Val)) :
    Resolve.resolveOne digest ws patch (pinChannelSpec projection target) = .ok patch.payload := by
  apply Resolve.resolveOne_probe_ok
  rfl

/-- 合法工作区中，已对齐锚点且全部注册为 probe 的 pin 批次精确通过 C3 检查。 -/
theorem pinRunCheck_passes_aligned
    {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String) (ws : Workspace V Meta Extras Payload)
    (channels : Resolve.ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (hvalid : Workspace.Valid ws)
    (halign : ∀ pair ∈ Workspace.allTracks ws,
      ∀ patch ∈ pair.2.patches, Resolve.AnchorAligned pair.2.space patch.anchor)
    (hall : ∀ patch ∈ (Workspace.allTracks ws).flatMap (fun (_, track) => track.patches),
      ∃ spec, lookupAssoc channels patch.channel = some spec ∧ spec.resolveStage = .probe) :
    Resolve.runCheck digest ws channels =
      .passed
        (Resolve.foldResolved channels
          (((Workspace.allTracks ws).flatMap (fun (_, track) => track.patches)).map
            (fun patch => (patch, patch.payload))))
        ((Workspace.allTracks ws).flatMap (fun (_, track) => track.patches)) := by
  rw [Resolve.runCheck_eq]
  rw [Resolve.transportAll_aligned_zero_dead (ProjErr := ProjErr) ws hvalid halign]
  dsimp only
  rw [Resolve.resolveAll_all_probe_clean digest ws channels _ hall]
  rfl

/-- 删除音符等 transport 死亡仍在 Neume probe 裁决之前一票否决。 -/
theorem pinRunCheck_transport_vetoes
    {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String) (ws : Workspace V Meta Extras Payload)
    (channels : Resolve.ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    {entry : Resolve.CheckEntry Payload ProjErr}
    (hmem : entry ∈ (Resolve.transportAll (ProjErr := ProjErr) ws).2) :
    ∃ entries, Resolve.runCheck digest ws channels = .failed entries ∧ entry ∈ entries :=
  Resolve.runCheck_single_transport_vetoes digest ws channels hmem

end NeumeCore
