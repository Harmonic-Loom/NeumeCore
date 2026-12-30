import NeumeCore.Instances.OutputCompatibility
import NeumeCore.SVS.PinLaws
import NeumeCore.Temporal.Theorems

/-!
# NeumeCore.OutputLaws

D5 定理集：覆盖 `Neume.Output`、`Neume.OutputPipeline` 与 `Neume.OutputEditor` 的核心不变量：
1. 局部底料投影的纯性、帧轴/输出值/音素形状敏感性，以及跨音符/跨乐句隔离；
2. duration 预算守恒与 pitch 点列合法性的充要条件；
3. 精确有理数线性插值端点命中、duration 重排段连续性与长度保持；
4. `merge` 的同阶段快照隔离、上游一票否决与 `available = false` 不伪造底料；
5. `OutputPipeline` 的 duration → pitch 顺序与下游 pitch 失败保留 duration 提取；
6. `OutputEditor` 的上游阻断、防陈旧摘要、降级保原件，以及与 `replace_pin` 的双向隔离墙。
-/

set_option autoImplicit false

namespace NeumeCore

namespace Output

-- ============================================================
-- 1. 关联表辅助引理
-- ============================================================

theorem lookupAssoc_putAssoc_self {κ α : Type} [DecidableEq κ]
    (assoc : List (κ × α)) (k : κ) (v : α) :
    lookupAssoc (putAssoc assoc k v) k = some v := by
  induction assoc with
  | nil =>
      simp [putAssoc, lookupAssoc]
  | cons head rest ih =>
      rcases head with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h
        simp [putAssoc, lookupAssoc]
      · simp [putAssoc, lookupAssoc, h, ih]

theorem lookupAssoc_putAssoc_ne {κ α : Type} [DecidableEq κ]
    (assoc : List (κ × α)) (k k2 : κ) (v : α) (hne : k ≠ k2) :
    lookupAssoc (putAssoc assoc k v) k2 = lookupAssoc assoc k2 := by
  induction assoc with
  | nil =>
      simp [putAssoc, lookupAssoc, hne]
  | cons head rest ih =>
      rcases head with ⟨k', v'⟩
      by_cases h1 : k' = k
      · subst h1
        simp [putAssoc, lookupAssoc, hne]
      · by_cases h2 : k' = k2
        · subst h2
          simp [putAssoc, lookupAssoc, h1]
        · simp [putAssoc, lookupAssoc, h1, h2, ih]

-- ============================================================
-- 2. 投影纯性、敏感性与隔离性
-- ============================================================

/-- packet 中找不到目标音符的任何段时，投影返回 `outputRegionUnavailable`。 -/
theorem project_empty_unavailable (packet : OutputPacket) (noteId : ElemId)
    (hempty : packet.segments.filter (fun seg => seg.noteId == some noteId) = []) :
    project packet noteId = .error (.outputRegionUnavailable noteId) := by
  simp [project, projectWith, hempty]

/-- 投影是纯函数：同一 packet 与 noteId 重复投影严格相等。 -/
theorem project_deterministic (packet : OutputPacket) (noteId : ElemId) :
    project packet noteId = project packet noteId := rfl

private theorem matchingIndicesAux_length (noteId : ElemId) (idx : Nat)
    (segs : List OutputSegment) :
    (matchingIndicesAux noteId idx segs).length =
      (segs.filter (fun seg => seg.noteId == some noteId)).length := by
  induction segs generalizing idx with
  | nil => rfl
  | cons seg rest ih =>
      by_cases h : seg.noteId = some noteId
      · simp [matchingIndicesAux, h, ih]
      · simp [matchingIndicesAux, h, ih]

/-- duration 投影的 `values` 长度等于该音符命中的音素段数量。 -/
theorem project_duration_values_length (packet : OutputPacket) (noteId : ElemId)
    (durs : List Nat) (proj : OutputProjection)
    (hch : packet.channel = .duration)
    (hvals : packet.values = .duration durs)
    (hproj : project packet noteId = .ok proj) :
    ∃ vals, proj.values = .duration vals ∧
      vals.length = (packet.segments.filter (fun seg => seg.noteId == some noteId)).length := by
  simp only [project, projectWith] at hproj
  cases hfilt : packet.segments.filter (fun seg => seg.noteId == some noteId) with
  | nil =>
      rw [hfilt] at hproj
      cases hproj
  | cons seg rest =>
      rw [hfilt] at hproj
      simp only [bind, Except.bind, pure, Except.pure] at hproj
      dsimp only [projectValuesWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
        projectDurationValues] at hproj
      rw [hch, hvals] at hproj
      simp only [List.find?, beq_self_eq_true] at hproj
      cases hproj
      refine ⟨durationValuesAt durs (matchingIndicesAux noteId 0 packet.segments), ?_, ?_⟩
      · rfl
      · simp [durationValuesAt, matchingIndicesAux_length, hfilt]

/-- 帧轴偏移（例如 `drag_note` 引起乐句平移）严格改变 `OutputBase.startFrame` 与 `endFrame`。 -/
theorem project_detects_frame_shift (packet : OutputPacket) (noteId : ElemId)
    (newOffset : Int) (projOld projNew : OutputProjection)
    (hshift : packet.frameOffset ≠ newOffset)
    (hold : project packet noteId = .ok projOld)
    (hnew : project { packet with frameOffset := newOffset } noteId = .ok projNew) :
    projOld.base ≠ projNew.base := by
  simp only [project, projectWith] at hold hnew
  cases hfilt : packet.segments.filter (fun seg => seg.noteId == some noteId) with
  | nil =>
      rw [hfilt] at hold
      cases hold
  | cons seg rest =>
      rw [hfilt] at hold
      simp only [hfilt] at hnew
      simp only [bind, Except.bind] at hold hnew
      split at hold
      · cases hold
      · split at hnew
        · cases hnew
        · cases hold
          cases hnew
          intro heq
          have hstart := congrArg OutputBase.startFrame heq
          dsimp only at hstart
          omega

private theorem project_base_fields {packet : OutputPacket} {noteId : ElemId}
    {proj : OutputProjection} (success : project packet noteId = .ok proj) :
    proj.values = proj.base.values ∧ proj.segments = proj.base.segments := by
  simp only [project, projectWith] at success
  split at success
  · contradiction
  · simp only [bind, Except.bind] at success
    split at success
    · cases success
    · cases success; exact ⟨rfl, rfl⟩

/-- 目标音符的局部输出值变化必然导致 `OutputBase` 严格失配（如改音高触发 pitch 输出冲突）。 -/
theorem project_detects_value_change (packet1 packet2 : OutputPacket) (noteId : ElemId)
    (proj1 proj2 : OutputProjection)
    (h1 : project packet1 noteId = .ok proj1)
    (h2 : project packet2 noteId = .ok proj2)
    (hval : proj1.values ≠ proj2.values) :
    proj1.base ≠ proj2.base := by
  intro equal
  apply hval
  rw [(project_base_fields h1).1, (project_base_fields h2).1, equal]

/-- 目标音符的音素段形状变化必然导致 `OutputBase` 严格失配。 -/
theorem project_detects_segment_shape_change (packet1 packet2 : OutputPacket) (noteId : ElemId)
    (proj1 proj2 : OutputProjection)
    (h1 : project packet1 noteId = .ok proj1)
    (h2 : project packet2 noteId = .ok proj2)
    (hshape : proj1.segments ≠ proj2.segments) :
    proj1.base ≠ proj2.base := by
  intro equal
  apply hshape
  rw [(project_base_fields h1).2, (project_base_fields h2).2, equal]

/-- 跨音符/跨乐句与同音改词隔离：只要目标音符命中的段、帧偏移、帧率、通道与局部切片值不变，
其余音符的段或帧变动严格不改变目标音符的 `OutputBase`。 -/
theorem project_base_invariant_when_region_unchanged
    (packet1 packet2 : OutputPacket) (noteId : ElemId)
    (proj1 proj2 : OutputProjection)
    (hch : packet1.channel = packet2.channel)
    (hrate : packet1.frameRate = packet2.frameRate)
    (hoff : packet1.frameOffset = packet2.frameOffset)
    (hsegs : packet1.segments.filter (fun seg => seg.noteId == some noteId) =
      packet2.segments.filter (fun seg => seg.noteId == some noteId))
    (hvals : proj1.values = proj2.values)
    (h1 : project packet1 noteId = .ok proj1)
    (h2 : project packet2 noteId = .ok proj2) :
    proj1.base = proj2.base := by
  simp only [project, projectWith] at h1 h2
  cases hf1 : packet1.segments.filter (fun seg => seg.noteId == some noteId) with
  | nil =>
      rw [hf1] at h1
      cases h1
  | cons s1 r1 =>
      rw [hf1] at h1
      have hf2 : packet2.segments.filter (fun seg => seg.noteId == some noteId) = s1 :: r1 := by
        rw [← hsegs, hf1]
      rw [hf2] at h2
      simp only [bind, Except.bind] at h1 h2
      split at h1
      · cases h1
      · split at h2
        · cases h2
        · cases h2
          cases h1
          dsimp only at hvals
          simp [hch, hoff, hrate, hvals]

-- ============================================================
-- 3. `validate`：预算守恒与点列合法性门禁
-- ============================================================

/-- duration 校验通过当且仅当：长度一致、全非负、总和 > 0 且保持原区域总帧预算。 -/
theorem validate_duration_ok_iff (vals : List Int) (baseVals : List Nat)
    (proj : OutputProjection) (hvals : proj.values = .duration baseVals) :
    validate .duration (.duration vals) proj = .ok () ↔
      vals.length = baseVals.length ∧
        allNonNeg vals = true ∧
        0 < sumInt vals ∧
        sumInt vals = (sumNat baseVals : Int) := by
  simp [validate, validateWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
    pitchStageSpec, validateDurationPayload, OutputChannel.duration, OutputChannel.pitch, hvals]

/-- duration 含任意负帧长时必被拒绝。 -/
theorem validate_duration_rejects_negative (vals : List Int) (baseVals : List Nat)
    (proj : OutputProjection) (hvals : proj.values = .duration baseVals)
    (v : Int) (hm : v ∈ vals) (hneg : v < 0) :
    validate .duration (.duration vals) proj = .error .invalidDurationBudget := by
  have hall : allNonNeg vals = false := by
    unfold allNonNeg
    rw [List.all_eq_false]
    exact ⟨v, hm, by simp [Int.not_le.mpr hneg]⟩
  simp [validate, validateWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
    pitchStageSpec, validateDurationPayload, OutputChannel.duration, OutputChannel.pitch, hvals, hall]

/-- duration 总帧预算不等于原区域预算时必被拒绝。 -/
theorem validate_duration_rejects_budget_mismatch (vals : List Int) (baseVals : List Nat)
    (proj : OutputProjection) (hvals : proj.values = .duration baseVals)
    (hne : sumInt vals ≠ (sumNat baseVals : Int)) :
    validate .duration (.duration vals) proj = .error .invalidDurationBudget := by
  simp [validate, validateWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
    pitchStageSpec, validateDurationPayload, OutputChannel.duration, OutputChannel.pitch, hvals, hne]

/-- 空 pitch 点列必返回 `invalidOutputValues`。 -/
theorem validate_pitch_empty_rejected (proj : OutputProjection) :
    validate .pitch (.pitch []) proj = .error .invalidOutputValues := by
  simp [validate, validateWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
    pitchStageSpec, validatePitchPayload, OutputChannel.duration, OutputChannel.pitch]

/-- 帧序非严格递增的 pitch 点列必返回 `invalidOutputPitchPoints`。 -/
theorem validate_pitch_rejects_non_increasing (pts : List (Int × Coord))
    (proj : OutputProjection)
    (hlen1 : 1 ≤ pts.length) (hlen2 : pts.length ≤ 256)
    (hord : strictlyIncreasingFrames pts = false) :
    validate .pitch (.pitch pts) proj = .error .invalidOutputPitchPoints := by
  simp [validate, validateWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
    pitchStageSpec, validatePitchPayload, OutputChannel.duration, OutputChannel.pitch,
    hlen1, hlen2, hord]

/-- 任一点帧越界或 MIDI 超出 `[0, 127]` 的 pitch 点列必返回 `invalidOutputPitchPoints`。 -/
theorem validate_pitch_rejects_out_of_bounds (pts : List (Int × Coord))
    (proj : OutputProjection)
    (hlen1 : 1 ≤ pts.length) (hlen2 : pts.length ≤ 256)
    (pt : Int × Coord) (hm : pt ∈ pts)
    (hbad : validPitchPoint (proj.endFrame - proj.startFrame) pt = false) :
    validate .pitch (.pitch pts) proj = .error .invalidOutputPitchPoints := by
  have hall : pts.all (validPitchPoint (proj.endFrame - proj.startFrame)) = false := by
    rw [List.all_eq_false]
    exact ⟨pt, hm, by simp [hbad]⟩
  simp [validate, validateWith, lookupStageSpec, defaultOutputStages, durationStageSpec,
    pitchStageSpec, validatePitchPayload, OutputChannel.duration, OutputChannel.pitch,
    hlen1, hlen2, hall]

/-- channel 与 payload 类型错配必返回 `invalidOutputValues`。 -/
theorem validate_channel_mismatch_rejected (proj : OutputProjection)
    (durs : List Int) (pts : List (Int × Coord)) :
    validate .duration (.pitch pts) proj = .error .invalidOutputValues ∧
      validate .pitch (.duration durs) proj = .error .invalidOutputValues := by
  exact ⟨rfl, rfl⟩

-- ============================================================
-- 4. 精确线性插值与 `applyValues` 保形不变量
-- ============================================================

/-- 单点插值恒等于该点 MIDI 值。 -/
theorem interpolate_singleton (a : Int) (midi : Coord) (frame : Int) :
    interpolate [(a, midi)] frame = midi := rfl

private theorem intCast_rat_sub_ne_zero {a b : Int} (hab : a < b) :
    (((b - a : Int) : Coord)) ≠ 0 := by
  intro h
  have hnum : (((b - a : Int) : Coord)).num = (0 : Coord).num := congrArg Rat.num h
  change b - a = 0 at hnum
  omega

/-- 两点段左端点精确命中 `x`（零浮点误差）。 -/
theorem interpolate_left_endpoint (a b : Int) (x y : Coord) (tail : List (Int × Coord))
    (hab : a < b) :
    interpolate ((a, x) :: (b, y) :: tail) a = x := by
  have hle : a ≤ b := Int.le_of_lt hab
  have hne : b ≠ a := by omega
  simp [interpolate, hle, hne, Rat.div_def, Rat.zero_mul, Rat.add_zero]

/-- 两点段右端点精确命中 `y`（零浮点误差）。 -/
theorem interpolate_right_endpoint (a b : Int) (x y : Coord) (tail : List (Int × Coord))
    (hab : a < b) :
    interpolate ((a, x) :: (b, y) :: tail) b = y := by
  have hne : b ≠ a := by omega
  have hd : (((b - a : Int) : Coord)) ≠ 0 := intCast_rat_sub_ne_zero hab
  simp only [interpolate, Int.le_refl, ↓reduceIte, hne, Rat.div_def]
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hd]
  grind

theorem replaceByIndex_length {α : Type} (repls : List (Nat × α)) (idx : Nat) (xs : List α) :
    (replaceByIndex repls idx xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons _ rest ih => simp [replaceByIndex, ih]

theorem rebuildSegments_length (cursor : Nat) (segs : List OutputSegment) (durs : List Nat) :
    (rebuildSegments cursor segs durs).length = min segs.length durs.length := by
  induction segs generalizing cursor durs with
  | nil =>
      cases durs <;> simp [rebuildSegments]
  | cons seg rest ih =>
      cases durs with
      | nil => simp [rebuildSegments]
      | cons d ds =>
          simp only [rebuildSegments, List.length_cons, ih]
          omega

/-- 音素段从 `cursor` 起严格连续：每段 `startFrame = cursor` 且后段紧接前段 `endFrame`。 -/
def SegmentsContiguous (cursor : Nat) : List OutputSegment → Prop
  | [] => True
  | seg :: rest =>
      seg.startFrame = cursor ∧
        seg.startFrame ≤ seg.endFrame ∧
        SegmentsContiguous seg.endFrame rest

/-- `rebuildSegments` 生成的音素段始终从 `cursor` 起严格连续无空隙无重叠。 -/
theorem rebuildSegments_contiguous (cursor : Nat) (segs : List OutputSegment) (durs : List Nat) :
    SegmentsContiguous cursor (rebuildSegments cursor segs durs) := by
  induction segs generalizing cursor durs with
  | nil =>
      cases durs <;> simp [rebuildSegments, SegmentsContiguous]
  | cons seg rest ih =>
      cases durs with
      | nil => simp [rebuildSegments, SegmentsContiguous]
      | cons d ds =>
          simp only [rebuildSegments, SegmentsContiguous]
          exact ⟨trivial, Nat.le_add_right cursor d, ih (cursor + d) ds⟩

/-- duration 的 `applyValues` 保持逐段帧长与段序列长度不变（当输入对齐时），且重排后的段严格连续。 -/
theorem applyValues_duration_preserves_shape (packet : OutputPacket) (proj : OutputProjection)
    (durs : List Nat) (vals : List Int)
    (hch : packet.channel = .duration)
    (hvals : packet.values = .duration durs)
    (hlen : packet.segments.length = durs.length) :
    let next := applyValues packet proj (.duration vals)
    (∃ nextDurs, next.values = .duration nextDurs ∧ nextDurs.length = durs.length) ∧
      next.segments.length = packet.segments.length ∧
      SegmentsContiguous 0 next.segments := by
  have hlook : lookupStageSpec defaultOutputStages packet.channel = some durationStageSpec := by
    simp [lookupStageSpec, defaultOutputStages, durationStageSpec, hch, OutputChannel.duration]
  dsimp only
  simp only [applyValues, applyValuesWith, hlook, durationStageSpec, applyDurationValues, hvals]
  refine ⟨⟨_, rfl, replaceByIndex_length _ 0 durs⟩, ?_, rebuildSegments_contiguous 0 _ _⟩
  rw [rebuildSegments_length, replaceByIndex_length, hlen, Nat.min_self]

/-- pitch 的 `applyValues` 保持逐帧值长度不变且严格不修改 `segments`。 -/
theorem applyValues_pitch_preserves_length_and_segments (packet : OutputPacket)
    (proj : OutputProjection) (frames : List Coord) (pts : List (Int × Coord))
    (hch : packet.channel = .pitch)
    (hvals : packet.values = .pitch frames) :
    let next := applyValues packet proj (.pitch pts)
    (∃ nextFrames, next.values = .pitch nextFrames ∧ nextFrames.length = frames.length) ∧
      next.segments = packet.segments := by
  have hlook : lookupStageSpec defaultOutputStages packet.channel = some pitchStageSpec := by
    simp [lookupStageSpec, defaultOutputStages, durationStageSpec, pitchStageSpec, hch,
      OutputChannel.pitch, OutputChannel.duration]
  dsimp only
  simp only [applyValues, applyValuesWith, hlook, pitchStageSpec, applyPitchValues, hvals]
  exact ⟨⟨_, rfl, replaceByIndex_length _ 0 frames⟩, trivial⟩

-- ============================================================
-- 5. `merge` 与 `OutputPipeline` 级联不变量
-- ============================================================

private theorem mergeLoop_dirty_preserves (digest : OutputBase → String)
    (projs : ProjectionTable) (acc : OutputPacket) (pins : List (ElemId × OutputPin)) :
    let res := mergeLoopWith defaultOutputStages {} digest false projs acc pins
    res.values = acc.values ∧
      res.segments = acc.segments ∧
      res.projections = acc.projections ∧
      res.entries =
        acc.entries ++
          pins.map (fun (noteId, pin) =>
            conflictEntry acc.channel pin.patchId noteId .upstreamOutputConflict) := by
  induction pins generalizing acc with
  | nil =>
      simp [mergeLoopWith]
  | cons head rest ih =>
      rcases head with ⟨noteId, pin⟩
      simp only [mergeLoopWith, Bool.not_false, ↓reduceIte]
      have hrec := ih
        { acc with
          entries :=
            acc.entries ++ [conflictEntry acc.channel pin.patchId noteId .upstreamOutputConflict] }
      rcases hrec with ⟨hv, hs, hp, he⟩
      refine ⟨hv, hs, hp, ?_⟩
      simpa [List.append_assoc] using he

/-- 上游已存在任何条目（`packet.entries ≠ []`）时，本阶段所有 pin 全部落 `.upstreamOutputConflict`
冲突，且 `packet.values` 与 `packet.segments` 一字不改。 -/
theorem merge_nonempty_upstream_all_conflict (digest : OutputBase → String)
    (packet : OutputPacket) (pins : List (ElemId × OutputPin))
    (hdirty : packet.entries ≠ []) :
    let res := merge digest packet pins
    res.values = packet.values ∧
      res.segments = packet.segments ∧
      res.entries =
        packet.entries ++
          pins.map (fun (noteId, pin) =>
            conflictEntry packet.channel pin.patchId noteId .upstreamOutputConflict) := by
  have hempty : packet.entries.isEmpty = false := by
    cases h : packet.entries with
    | nil => exact False.elim (hdirty h)
    | cons _ _ => rfl
  dsimp only
  simp only [merge, mergeWith, hempty]
  have h := mergeLoop_dirty_preserves digest
    (if packet.available then projectAll packet else [])
    { packet with
      projections :=
        putAssoc packet.projections packet.channel
          (if packet.available then projectAll packet else []) }
    pins
  exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem mergeLoop_preserves_projections (digest : OutputBase → String)
    (upstreamClean : Bool) (projs : ProjectionTable)
    (acc : OutputPacket) (pins : List (ElemId × OutputPin)) :
    (mergeLoopWith defaultOutputStages {} digest upstreamClean projs acc pins).projections =
      acc.projections := by
  induction pins generalizing acc with
  | nil => rfl
  | cons head rest ih =>
      rcases head with ⟨noteId, pin⟩
      simp only [mergeLoopWith]
      split
      · exact ih _
      · split
        · exact ih _
        · exact ih _
        · split
          · rw [ih]
            unfold applyValuesWith
            split <;> rfl
          · exact ih _

/-- 当 `packet.available = false` 时，`merge` 在本通道记录空投影表 `[]`，绝不伪造底料。 -/
theorem merge_unavailable_records_empty_projections (digest : OutputBase → String)
    (packet : OutputPacket) (pins : List (ElemId × OutputPin))
    (hunavail : packet.available = false) :
    lookupAssoc (merge digest packet pins).projections packet.channel = some [] := by
  simp only [merge, mergeWith, mergeLoop_preserves_projections]
  simp [hunavail, lookupAssoc_putAssoc_self]

/-- `merge` 记录到 `packet.projections[packet.channel]` 的始终是进入本阶段前的原始 producer 快照，
不受本阶段任何已应用 pin 修改 `values` 的污染。 -/
theorem merge_records_pre_merge_snapshot (digest : OutputBase → String)
    (packet : OutputPacket) (pins : List (ElemId × OutputPin))
    (havail : packet.available = true) :
    lookupAssoc (merge digest packet pins).projections packet.channel =
      some (projectAll packet) := by
  simp only [merge, mergeWith, mergeLoop_preserves_projections]
  simp [havail, projectAll, lookupAssoc_putAssoc_self]

/-- `OutputPipeline` 中 duration 严格先于 pitch 合并：传给 `runPitch` 的输入恰为 `merge digest durPacket durationPins`。 -/
theorem pipeline_duration_runs_before_pitch (digest : OutputBase → String)
    (durPacket pitchOut : OutputPacket)
    (durationPins pitchPins : List (ElemId × OutputPin))
    (runPitchFn : OutputPacket → Except String OutputPacket)
    (hpitch : runPitchFn (merge digest durPacket durationPins) = .ok pitchOut) :
    runPipeline digest ⟨.ok durPacket, runPitchFn⟩ durationPins pitchPins =
      .ok (merge digest
        { pitchOut with
          channel := .pitch
          projections := (merge digest durPacket durationPins).projections }
        pitchPins) := by
  simp [runPipeline_eq_reference, runPipelineReference, hpitch]

/-- 下游 pitch 模型失败时，`runPipeline` 不抹掉已取得的 `duration` 投影、
将 `pitch` 投影置空 `[]`（不伪造下游底料）、置 `available = false` 并追加 `kind := .model` 错误条目。 -/
theorem pipeline_pitch_failure_preserves_duration_projections
    (digest : OutputBase → String) (durPacket : OutputPacket)
    (durationPins pitchPins : List (ElemId × OutputPin))
    (reason : String)
    (hdurch : durPacket.channel = .duration)
    (hdurAvail : durPacket.available = true)
    (runPitchFn : OutputPacket → Except String OutputPacket)
    (hfail : runPitchFn (merge digest durPacket durationPins) = .error reason) :
    ∃ final,
      runPipeline digest ⟨.ok durPacket, runPitchFn⟩ durationPins pitchPins = .ok final ∧
        lookupAssoc final.projections .duration = some (projectAll durPacket) ∧
        lookupAssoc final.projections .pitch = some [] ∧
        final.available = false ∧
        ({ kind := .model
           channel := .pitch
           patchId := none
           noteId := none
           reason := .modelFailed reason } : OutputEntry) ∈ final.entries := by
  let afterDur := merge digest durPacket durationPins
  let modelEntry : OutputEntry :=
    { kind := .model
      channel := .pitch
      patchId := none
      noteId := none
      reason := .modelFailed reason }
  let failedPitch : OutputPacket :=
    { afterDur with
      channel := .pitch
      values := .pitch []
      entries := afterDur.entries ++ [modelEntry]
      available := false }
  let final := merge digest failedPitch pitchPins
  refine ⟨final, ?_, ?_, ?_, ?_, ?_⟩
  · simp [runPipeline_eq_reference, runPipelineReference, hfail, final, failedPitch, afterDur, modelEntry]
  · have hprojEq : final.projections = putAssoc afterDur.projections .pitch [] := by
      simp only [final, merge, mergeWith, mergeLoop_preserves_projections]
      simp [failedPitch]
    rw [hprojEq,
      lookupAssoc_putAssoc_ne afterDur.projections OutputChannel.pitch OutputChannel.duration []
        (by decide)]
    have hdurSnap := merge_records_pre_merge_snapshot digest durPacket durationPins hdurAvail
    simpa [afterDur, hdurch] using hdurSnap
  · exact merge_unavailable_records_empty_projections digest failedPitch pitchPins rfl
  · have hdirty : failedPitch.entries ≠ [] := by
      simp [failedPitch]
    have hloop :
        ∀ (acc : OutputPacket) (ps : List (ElemId × OutputPin)),
          (mergeLoopWith defaultOutputStages {} digest false [] acc ps).available = acc.available := by
      intro acc ps
      induction ps generalizing acc with
      | nil => rfl
      | cons head rest ih =>
          rcases head with ⟨nid, pin⟩
          simp only [mergeLoopWith]
          split
          · exact ih _
          · split
            · exact ih _
            · exact ih _
            · split
              · rw [ih]
                unfold applyValuesWith
                split <;> rfl
              · exact ih _
    have hempty : failedPitch.entries.isEmpty = false := by
      cases h : failedPitch.entries with
      | nil => exact False.elim (hdirty h)
      | cons _ _ => rfl
    simp only [final, merge, mergeWith, hempty, failedPitch]
    exact hloop _ _
  · have hdirty : failedPitch.entries ≠ [] := by
      simp [failedPitch]
    have hmc := merge_nonempty_upstream_all_conflict digest failedPitch pitchPins hdirty
    rw [hmc.2.2]
    simp [failedPitch, modelEntry]

/-- `splitPins` 将 output pin 与 普通 pin 严格划分为两个不相交集合。 -/
theorem splitPins_partition_schemas (pins : List ChannelPinRef) :
    (∀ p ∈ (splitPins pins).1, p.schema = .modelOutputV1) ∧
      (∀ p ∈ (splitPins pins).2, p.schema ≠ .modelOutputV1) := by
  constructor
  · intro p hp
    simp [splitPins, isOutputSchema] at hp
    exact hp.2
  · intro p hp
    simp [splitPins, isOutputSchema] at hp
    exact hp.2

-- ============================================================
-- 6. `OutputEditor` 门禁与双向隔离墙
-- ============================================================

/-- 被上游 duration 冲突阻断（`blocked = true`）的区域禁止 `fetchRegion` / `outputPut` / `outputRepatch` 沿用。 -/
theorem fetchRegion_blocked_rejects_upstream (extracted : ExtractedOutput)
    (noteId : ElemId) (channel : OutputChannel) (proj : OutputProjection)
    (hlookup : lookupAssoc extracted.regions (noteId, channel) =
      some { projection := proj, blocked := true }) :
    fetchRegion extracted noteId channel = .error .upstreamOutputConflict := by
  simp [fetchRegion, hlookup]

/-- 摘要过期时，`outputPut` 必拒绝并返回 `.error .outputContextChanged`。 -/
theorem outputPut_rejects_stale_digest (digest : OutputBase → String)
    (extracted : ExtractedOutput) (patches : List SlotPatch)
    (newPatchId : String) (noteId : ElemId) (channel : OutputChannel)
    (payload : OutputPayload) (expectedDigest : String) (proj : OutputProjection)
    (hregion : fetchRegion extracted noteId channel = .ok proj)
    (hstale : expectedDigest ≠ digest proj.base) :
    outputPut digest extracted patches newPatchId noteId channel payload expectedDigest =
      .error .outputContextChanged := by
  simp [outputPut, hregion, putProjection, checkOutputWith, admitOutputWith,
    Generic.Intervention.realize, Generic.Intervention.onMatch, inspectOutput,
    Generic.PinBinding.inspectAligned, Generic.PinBinding.exactSupport, hstale]

/-- 同槽存在任意 普通 在册 pin 时，`putProjection` 必返回 `ordinaryPinRequiresExplicitRemoval`
（绝不静默升级或覆盖输入型 pin）。 -/
theorem putProjection_rejects_non_output_existing (digest : OutputBase → String)
    (patches : List SlotPatch) (newPatchId : String)
    (noteId : ElemId) (channel : OutputChannel)
    (payload : OutputPayload) (proj : OutputProjection)
    (hvalid : validate channel payload proj = .ok ())
    (ordinary : SlotPatch) (hmem : ordinary ∈ patches)
    (hslot : sameSlot noteId channel ordinary = true)
    (hnonOut : ordinary.schema ≠ .modelOutputV1) :
    putProjection digest patches newPatchId noteId channel payload proj =
      .error .ordinaryPinRequiresExplicitRemoval := by
  have hvalid' : validateWith defaultOutputStages channel payload proj = .ok () := hvalid
  have hall : (patches.filter (sameSlot noteId channel)).all
      (fun p => isOutputSchema p.schema) = false := by
    rw [List.all_eq_false]
    refine ⟨ordinary, List.mem_filter.mpr ⟨hmem, hslot⟩, ?_⟩
    simp [isOutputSchema, hnonOut]
  simp [putProjection, checkOutputWith, admitOutputWith, Generic.Intervention.realize,
    Generic.Intervention.onMatch, Except.mapError, inspectOutput,
    Generic.PinBinding.inspectAligned, Generic.PinBinding.exactSupport, hvalid', hall]

/-- `outputRepatch` 在目标区域可用但 `putProjection` 失败时降级报告 `.degraded`，
且原在册 patch 列表一字不改。 -/
theorem outputRepatch_degraded_preserves_patches (digest : OutputBase → String)
    (extracted : ExtractedOutput) (patches : List SlotPatch)
    (patchId newPatchId : String) (patch : SlotPatch) (payload : OutputPayload)
    (proj : OutputProjection) (reason : OutputEditorError)
    (hfind : patches.find? (fun p => p.id == patchId) = some patch)
    (hschema : patch.schema = .modelOutputV1)
    (hpayload : patch.payload = some payload)
    (hregion : fetchRegion extracted patch.noteId patch.channel = .ok proj)
    (hputErr : putProjection digest patches newPatchId patch.noteId patch.channel payload proj none (patch.feature.map Prod.snd) =
      .error reason) :
    outputRepatch digest extracted patches patchId newPatchId =
      .ok (patches, .degraded reason) := by
  unfold outputRepatch
  rw [hfind]
  dsimp only
  rw [hschema, hpayload]
  rw [hregion]
  split <;> simp_all [PayloadSchema.modelOutputV1]

/-- 双向隔离墙总定理：
1. `replace_pin`（`canReplace`）双向拒绝以 `modelOutputV1` 为源或目标；
2. `OutputEditor.putProjection` 拒绝在同槽存在任何非 `modelOutputV1`（普通）在册 pin 时写入。
二者联合确保输入型 pin 与输出型 pin 之间只能通过显式 unmount 迁移，无任何隐式越界。 -/
theorem output_and_replace_bidirectional_isolation (old new : PayloadSchema)
    (digest : OutputBase → String) (patches : List SlotPatch) (newPatchId : String)
    (noteId : ElemId) (channel : OutputChannel) (payload : OutputPayload)
    (proj : OutputProjection) (ordinary : SlotPatch)
    (hvalid : validate channel payload proj = .ok ())
    (hmem : ordinary ∈ patches)
    (hslot : sameSlot noteId channel ordinary = true)
    (hnonOut : ordinary.schema ≠ .modelOutputV1) :
    canReplace old .modelOutputV1 = false ∧
      canReplace .modelOutputV1 new = false ∧
      putProjection digest patches newPatchId noteId channel payload proj =
        .error .ordinaryPinRequiresExplicitRemoval :=
  ⟨replacePin_rejects_modelOutput_target old,
   replacePin_rejects_modelOutput_source new,
   putProjection_rejects_non_output_existing digest patches newPatchId noteId channel payload proj
     hvalid ordinary hmem hslot hnonOut⟩

theorem stale_feature_rejected (digest : OutputBase → String) (channel : OutputChannel)
    (pin : OutputPin) (proj : OutputProjection) (reference : OutputBase) (tolerance : Coord)
    (anchored : pin.feature = some (reference, tolerance))
    (supported : pin.anchorVersion = outputAnchorVersion)
    (valid : validateOutputCapture ⟨pin.baseDigest, some (reference, tolerance)⟩ = .ok ())
    (stale : (digest reference == pin.baseDigest) = false) (warp : Warp) :
    checkPinOutput digest channel pin proj warp = .error .baseChanged := by
  have valid' : validateOutputCaptureWith defaultOutputStages
      { expected := pin.baseDigest, feature := some (reference, tolerance) } = .ok () := valid
  simp [checkPinOutput, checkPinOutputWith, admitOutputWith, Generic.Intervention.realize,
    Generic.Intervention.onMatch, inspectOutput, evaluateOutputAnchorWith, anchored, supported,
    valid', stale, Generic.Anchor.bind, Generic.Anchor.resolve, outputAnchorRegistryWith,
    modelOutputInterpreterWith, outputAnchorKey, outputAnchorVersion,
    Generic.PinBinding.inspectAligned, bind, Except.bind, pure, Except.pure]

theorem replay_preserves_anchor {patch : SlotPatch} {note : ElemId} {pin : OutputPin}
    (saved : patch.toOutputPin = .ok (note, pin)) :
    pin.feature = patch.feature ∧ pin.baseDigest = patch.baseDigest ∧ pin.anchorVersion = patch.anchorVersion := by
  cases payload : patch.payload <;>
    simp [SlotPatch.toOutputPin, payload, bind, Except.bind, pure, Except.pure] at saved
  all_goals split at saved <;> simp_all [throw]
  rw [← saved.2]
  exact ⟨rfl, rfl, rfl⟩

end Output

end NeumeCore
