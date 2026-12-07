import NeumeCore.SVS.RuntimeSpec

/-!
# NeumeCore.RuntimeSpecLaws

`RuntimeSpec` 三件套的机器检查定理：
1. `RenderJob`：合法性保持、`sourcePin` 不可变、终态吸收与非法跨态拒绝；
2. `MixRouting`：`TrackMix` 校验等价、`mute` 压制 `solo`、有/无 solo 充要条件、载荷无关性与路由幂等；
3. `GlobalsGate` & `TrackGlobals`：无短路聚合完备性、单条一票否决、空声明全拒绝、`nil` 删键与空写不留壳 / 无变化不落边。
-/

set_option autoImplicit false

namespace NeumeCore

-- ============================================================
-- 1. RenderJob 定理
-- ============================================================

namespace RenderJob

theorem new_valid {Artifact Err : Type} {id projectId : String} {sourcePin : NodeId}
    {job : RenderJob Artifact Err}
    (hnew : RenderJob.new id projectId sourcePin = .ok job) :
    RenderJob.Valid job ∧ job.id = id ∧ job.projectId = projectId ∧
      job.sourcePin = sourcePin ∧ job.status = .queued := by
  unfold RenderJob.new at hnew
  split at hnew
  · cases hnew
  · split at hnew
    · cases hnew
    · cases hnew
      refine ⟨⟨?_, ?_, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ <;> assumption

theorem start_preserves_valid {Artifact Err : Type} {job next : RenderJob Artifact Err}
    (hvalid : RenderJob.Valid job) (hstart : RenderJob.start job = .ok next) :
    RenderJob.Valid next ∧ next.id = job.id ∧ next.projectId = job.projectId ∧
      next.sourcePin = job.sourcePin ∧ next.status = .running := by
  rcases hvalid with ⟨hid, hpid, hfields⟩
  cases hst : job.status <;> simp [RenderJob.start, hst] at hstart
  cases hstart
  simp [hst] at hfields
  exact ⟨⟨hid, hpid, hfields⟩, rfl, rfl, rfl, rfl⟩

theorem complete_preserves_valid {Artifact Err : Type} {job next : RenderJob Artifact Err}
    {artifact : Option Artifact}
    (hvalid : RenderJob.Valid job) (hcomp : RenderJob.complete job artifact = .ok next) :
    RenderJob.Valid next ∧ next.id = job.id ∧ next.projectId = job.projectId ∧
      next.sourcePin = job.sourcePin ∧ next.status = .completed ∧
      next.artifact = artifact ∧ next.error = none := by
  rcases hvalid with ⟨hid, hpid, _⟩
  cases hst : job.status <;> simp [RenderJob.complete, hst] at hcomp
  cases artifact with
  | none => cases hcomp
  | some a =>
      cases hcomp
      exact ⟨⟨hid, hpid, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fail_preserves_valid {Artifact Err : Type} {job next : RenderJob Artifact Err}
    {reason : Option Err}
    (hvalid : RenderJob.Valid job) (hfail : RenderJob.fail job reason = .ok next) :
    RenderJob.Valid next ∧ next.id = job.id ∧ next.projectId = job.projectId ∧
      next.sourcePin = job.sourcePin ∧ next.status = .failed ∧
      next.artifact = none ∧ next.error = reason := by
  rcases hvalid with ⟨hid, hpid, _⟩
  cases hst : job.status <;> simp [RenderJob.fail, hst] at hfail
  cases reason with
  | none => cases hfail
  | some r =>
      cases hfail
      exact ⟨⟨hid, hpid, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cancel_preserves_valid {Artifact Err : Type} {job next : RenderJob Artifact Err}
    (hvalid : RenderJob.Valid job) (hcancel : RenderJob.cancel job = .ok next) :
    RenderJob.Valid next ∧ next.id = job.id ∧ next.projectId = job.projectId ∧
      next.sourcePin = job.sourcePin ∧ next.status = .cancelled := by
  rcases hvalid with ⟨hid, hpid, hfields⟩
  cases hst : job.status <;> simp [RenderJob.cancel, hst] at hcancel
  · cases hcancel
    simp [hst] at hfields
    exact ⟨⟨hid, hpid, hfields⟩, rfl, rfl, rfl, rfl⟩
  · cases hcancel
    simp [hst] at hfields
    exact ⟨⟨hid, hpid, hfields⟩, rfl, rfl, rfl, rfl⟩

/-- 终态吸收：任何处于终态的任务拒绝 `start`、`complete`、`fail`、`cancel` 四种转移。 -/
theorem terminal_rejects_all {Artifact Err : Type} (job : RenderJob Artifact Err)
    (hterm : job.status.isTerminal = true) (artifact : Option Artifact) (reason : Option Err) :
    RenderJob.start job = .error (.invalidTransition job.status .running) ∧
    RenderJob.complete job artifact = .error (.invalidTransition job.status .completed) ∧
    RenderJob.fail job reason = .error (.invalidTransition job.status .failed) ∧
    RenderJob.cancel job = .error (.invalidTransition job.status .cancelled) := by
  cases hst : job.status <;>
    simp [RenderJobStatus.isTerminal, RenderJob.start, RenderJob.complete,
      RenderJob.fail, RenderJob.cancel, hst] at hterm ⊢

/-- 排队中任务不可跳过 `running` 直接完成或失败。 -/
theorem queued_rejects_complete_and_fail {Artifact Err : Type} (job : RenderJob Artifact Err)
    (hqueued : job.status = .queued) (artifact : Option Artifact) (reason : Option Err) :
    RenderJob.complete job artifact = .error (.invalidTransition .queued .completed) ∧
    RenderJob.fail job reason = .error (.invalidTransition .queued .failed) := by
  simp [RenderJob.complete, RenderJob.fail, hqueued]

theorem complete_rejects_none {Artifact Err : Type} (job : RenderJob Artifact Err)
    (hrun : job.status = .running) :
    RenderJob.complete job none = .error .missingArtifact := by
  simp [RenderJob.complete, hrun]

theorem fail_rejects_none {Artifact Err : Type} (job : RenderJob Artifact Err)
    (hrun : job.status = .running) :
    RenderJob.fail job none = .error .missingFailureReason := by
  simp [RenderJob.fail, hrun]

end RenderJob

-- ============================================================
-- 2. TrackMix 与 MixRouting 定理
-- ============================================================

namespace TrackMix

theorem validate_iff_valid (m : TrackMix) :
    TrackMix.validate m = true ↔ TrackMix.Valid m := by
  simp [TrackMix.validate, TrackMix.Valid, Bool.and_eq_true, and_assoc]

theorem default_valid : TrackMix.Valid TrackMix.default := by
  rw [← validate_iff_valid]
  decide

end TrackMix

namespace MixRouting

/-- 按 `trackId` 非降序排列的列表谓词。 -/
def SortedById {Payload : Type} (tracks : List (RoutableTrack Payload)) : Prop :=
  tracks.Pairwise (fun a b => a.trackId ≤ b.trackId)

private theorem mem_insertByTrackId_iff {Payload : Type}
    (t x : RoutableTrack Payload) (xs : List (RoutableTrack Payload)) :
    x ∈ insertByTrackId t xs ↔ x = t ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByTrackId]
  | cons c rest ih =>
      unfold insertByTrackId
      split
      · simp
      · simp [ih, or_left_comm]

theorem sortByTrackId_mem_iff {Payload : Type}
    (t : RoutableTrack Payload) (tracks : List (RoutableTrack Payload)) :
    t ∈ sortByTrackId tracks ↔ t ∈ tracks := by
  induction tracks with
  | nil => simp [sortByTrackId]
  | cons head rest ih =>
      simp [sortByTrackId, mem_insertByTrackId_iff, ih]

private theorem any_sortByTrackId_eq {Payload : Type}
    (p : RoutableTrack Payload → Bool) (tracks : List (RoutableTrack Payload)) :
    (sortByTrackId tracks).any p = tracks.any p := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, sortByTrackId_mem_iff]

/-- 静音轨永远不会进入发声列表，即使同时开了 `solo`。 -/
theorem audibleTracks_excludes_muted {Payload : Type}
    (tracks : List (RoutableTrack Payload)) (t : RoutableTrack Payload)
    (hmute : t.mix.mute = true) :
    t ∉ audibleTracks tracks := by
  intro hmem
  unfold audibleTracks at hmem
  rw [List.mem_filter] at hmem
  have haud := hmem.2
  simp [isAudible, hmute] at haud

/-- 无任何 solo 轨时，发声轨精确等于所有非 mute 轨。 -/
theorem audibleTracks_no_solo_iff {Payload : Type}
    (tracks : List (RoutableTrack Payload))
    (hnosolo : ∀ t ∈ tracks, t.mix.solo = false)
    (t : RoutableTrack Payload) :
    t ∈ audibleTracks tracks ↔ t ∈ tracks ∧ t.mix.mute = false := by
  have hany : (sortByTrackId tracks).any (fun x => x.mix.solo) = false := by
    rw [any_sortByTrackId_eq, List.any_eq_false]
    intro x hx
    simp [hnosolo x hx]
  unfold audibleTracks
  dsimp only
  rw [hany, List.mem_filter, sortByTrackId_mem_iff]
  simp [isAudible]

/-- 存在至少一条 solo 轨时，发声轨精确等于所有 `solo ∧ ¬mute` 轨。 -/
theorem audibleTracks_with_solo_iff {Payload : Type}
    (tracks : List (RoutableTrack Payload))
    (hsolo : ∃ s ∈ tracks, s.mix.solo = true)
    (t : RoutableTrack Payload) :
    t ∈ audibleTracks tracks ↔ t ∈ tracks ∧ t.mix.solo = true ∧ t.mix.mute = false := by
  have hany : (sortByTrackId tracks).any (fun x => x.mix.solo) = true := by
    rw [any_sortByTrackId_eq, List.any_eq_true]
    exact hsolo
  unfold audibleTracks
  dsimp only
  rw [hany, List.mem_filter, sortByTrackId_mem_iff]
  simp [isAudible, and_comm]

/-- 全部静音时（无论是否 solo），发声列表必为空。 -/
theorem audibleTracks_all_muted_empty {Payload : Type}
    (tracks : List (RoutableTrack Payload))
    (hall : ∀ t ∈ tracks, t.mix.mute = true) :
    audibleTracks tracks = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t hmem
  have hmemOrig : t ∈ tracks := by
    unfold audibleTracks at hmem
    rw [List.mem_filter, sortByTrackId_mem_iff] at hmem
    exact hmem.1
  exact audibleTracks_excludes_muted tracks t (hall t hmemOrig) hmem

private theorem insertByTrackId_mapPayload {α β : Type} (f : α → β)
    (t : RoutableTrack α) (xs : List (RoutableTrack α)) :
    insertByTrackId (mapPayload f t) (xs.map (mapPayload f)) =
      (insertByTrackId t xs).map (mapPayload f) := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
      unfold insertByTrackId
      have hkey : (mapPayload f t).trackId = t.trackId ∧ (mapPayload f c).trackId = c.trackId :=
        ⟨rfl, rfl⟩
      by_cases hle : t.trackId ≤ c.trackId
      · simp [hkey.1, hkey.2, hle]
      · simp [hkey.1, hkey.2, hle, ih]

private theorem sortByTrackId_mapPayload {α β : Type} (f : α → β)
    (tracks : List (RoutableTrack α)) :
    sortByTrackId (tracks.map (mapPayload f)) = (sortByTrackId tracks).map (mapPayload f) := by
  induction tracks with
  | nil => rfl
  | cons head rest ih =>
      simp [sortByTrackId, ih, insertByTrackId_mapPayload]

/-- 路由与音符/乐句载荷完全无关：修改载荷与 `audibleTracks` 严格交换。 -/
theorem audibleTracks_payload_invariant {α β : Type} (f : α → β)
    (tracks : List (RoutableTrack α)) :
    audibleTracks (tracks.map (mapPayload f)) = (audibleTracks tracks).map (mapPayload f) := by
  unfold audibleTracks
  dsimp only
  rw [sortByTrackId_mapPayload]
  have hany :
      ((sortByTrackId tracks).map (mapPayload f)).any (fun t => t.mix.solo) =
        (sortByTrackId tracks).any (fun t => t.mix.solo) := by
    simp [List.any_map, Function.comp_def, mapPayload]
  rw [hany, List.filter_map]
  rfl

private theorem sortByTrackId_of_sorted {Payload : Type}
    (tracks : List (RoutableTrack Payload)) (hsorted : SortedById tracks) :
    sortByTrackId tracks = tracks := by
  induction tracks with
  | nil => rfl
  | cons head rest ih =>
      rw [SortedById, List.pairwise_cons] at hsorted
      have hrest := ih hsorted.2
      simp only [sortByTrackId, hrest]
      cases rest with
      | nil => rfl
      | cons c cs =>
          have hle : head.trackId ≤ c.trackId := hsorted.1 c (by simp)
          simp [insertByTrackId, hle]

private theorem sortedById_filter {Payload : Type}
    (p : RoutableTrack Payload → Bool) (tracks : List (RoutableTrack Payload))
    (hsorted : SortedById tracks) :
    SortedById (tracks.filter p) :=
  hsorted.filter p

/-- 已排序轨表上 `audibleTracks` 幂等：重复路由不会再次筛掉任何发声轨。 -/
theorem audibleTracks_idempotent_of_sorted {Payload : Type}
    (tracks : List (RoutableTrack Payload)) (hsorted : SortedById tracks) :
    audibleTracks (audibleTracks tracks) = audibleTracks tracks := by
  have h1 : audibleTracks tracks =
      tracks.filter (isAudible (tracks.any (fun t => t.mix.solo))) := by
    simp [audibleTracks, sortByTrackId_of_sorted tracks hsorted]
  rw [h1]
  have hsortedOut :
      SortedById (tracks.filter (isAudible (tracks.any (fun t => t.mix.solo)))) :=
    sortedById_filter _ tracks hsorted
  unfold audibleTracks
  dsimp only
  rw [sortByTrackId_of_sorted _ hsortedOut]
  apply List.filter_eq_self.mpr
  intro t ht
  rw [List.mem_filter] at ht
  have hnotMute : t.mix.mute = false := by
    have h := ht.2
    simp [isAudible] at h
    exact h.1
  cases hsolo : tracks.any (fun x => x.mix.solo)
  · have hnoOutSolo :
        (tracks.filter (isAudible false)).any (fun x => x.mix.solo) = false := by
      rw [List.any_eq_false]
      intro x hx
      rw [List.mem_filter] at hx
      rw [List.any_eq_false] at hsolo
      exact hsolo x hx.1
    rw [hnoOutSolo]
    simp [isAudible, hnotMute]
  · have htSolo : t.mix.solo = true := by
      have h := ht.2
      simp [isAudible, hsolo] at h
      exact h.2
    simp [isAudible, hnotMute, htSolo]

end MixRouting

-- ============================================================
-- 3. GlobalsGate 与 TrackGlobals 定理
-- ============================================================

namespace GlobalsGate

/-- 无短路聚合完备性：任意合法输入中的每条失败都精确出现在 `validateGlobals` 中。 -/
theorem validateGlobals_mem_iff
    (declared : List (String × GlobalSpec))
    (globals : List (String × GlobalValue))
    (entry : GlobalEntry) :
    entry ∈ validateGlobals declared globals ↔
      ∃ k v, (k, v) ∈ globals ∧ checkGlobal declared k v = some entry := by
  unfold validateGlobals
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, v⟩, hmem, hchk⟩
    exact ⟨k, v, hmem, hchk⟩
  · rintro ⟨k, v, hmem, hchk⟩
    exact ⟨(k, v), hmem, hchk⟩

/-- 一票否决等价律：门禁放行当且仅当每一条输入旋钮都通过校验。 -/
theorem runGate_passed_iff
    (declared : List (String × GlobalSpec))
    (globals : List (String × GlobalValue)) :
    runGate declared globals = .passed ↔
      ∀ k v, (k, v) ∈ globals → checkGlobal declared k v = none := by
  unfold runGate
  cases hval : validateGlobals declared globals with
  | nil =>
      simp only [true_iff]
      intro k v hmem
      cases hchk : checkGlobal declared k v with
      | none => rfl
      | some entry =>
          have hin : entry ∈ validateGlobals declared globals :=
            (validateGlobals_mem_iff declared globals entry).mpr ⟨k, v, hmem, hchk⟩
          rw [hval] at hin
          cases hin
  | cons head rest =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have hin : head ∈ validateGlobals declared globals := by rw [hval]; simp
      rcases (validateGlobals_mem_iff declared globals head).mp hin with ⟨k, v, hmem, hchk⟩
      have hnone := hall k v hmem
      rw [hnone] at hchk
      cases hchk

/-- 单条不合法旋钮即整体否决，且该失败条目必被聚合上报。 -/
theorem runGate_single_vetoes
    (declared : List (String × GlobalSpec))
    (globals : List (String × GlobalValue))
    {k : String} {v : GlobalValue} {entry : GlobalEntry}
    (hmem : (k, v) ∈ globals) (hchk : checkGlobal declared k v = some entry) :
    ∃ entries, runGate declared globals = .vetoed entries ∧ entry ∈ entries := by
  have hin : entry ∈ validateGlobals declared globals :=
    (validateGlobals_mem_iff declared globals entry).mpr ⟨k, v, hmem, hchk⟩
  unfold runGate
  cases hval : validateGlobals declared globals with
  | nil =>
      rw [hval] at hin
      cases hin
  | cons head rest =>
      rw [hval] at hin
      exact ⟨head :: rest, rfl, hin⟩

/-- 未声明任何 globals 的引擎拒绝所有非空 globals 输入（逐条报 `unknownGlobal`）。 -/
theorem runGate_empty_declared_vetoes_nonempty
    (k : String) (v : GlobalValue) (rest : List (String × GlobalValue)) :
    ∃ entries,
      runGate [] ((k, v) :: rest) = .vetoed entries ∧
        { key := k, reason := .unknownGlobal } ∈ entries :=
  runGate_single_vetoes [] ((k, v) :: rest) (k := k) (v := v)
    (entry := { key := k, reason := .unknownGlobal }) (by simp) (by simp [checkGlobal, lookupAssoc])

end GlobalsGate

namespace TrackGlobals

private theorem lookupAssoc_removeAssoc_self {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) :
    lookupAssoc (removeAssoc xs k) k = none := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h
        simp [removeAssoc, ih]
      · simp [removeAssoc, lookupAssoc, h, ih]

private theorem lookupAssoc_putAssoc_self {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (v : V) :
    lookupAssoc (putAssoc xs k v) k = some v := by
  induction xs with
  | nil => simp [putAssoc, lookupAssoc]
  | cons pair rest ih =>
      rcases pair with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h
        simp [putAssoc, lookupAssoc]
      · simp [putAssoc, lookupAssoc, h, ih]

/-- 以 `none` 更新单个键必从 globals 表中删除该键。 -/
theorem mergeKnobs_none_deletes (current : List (String × GlobalValue)) (k : String) :
    lookupAssoc (mergeKnobs current [(k, none)]) k = none := by
  simpa [mergeKnobs] using lookupAssoc_removeAssoc_self current k

/-- 以 `some v` 更新单个键必使查找精确命中 `some v`。 -/
theorem mergeKnobs_some_sets (current : List (String × GlobalValue))
    (k : String) (v : GlobalValue) :
    lookupAssoc (mergeKnobs current [(k, some v)]) k = some v := by
  simpa [mergeKnobs] using lookupAssoc_putAssoc_self current k v

/-- 清空 globals 且无声库/混音配置时，整体摘除 `extras[:neume]`，空写不留壳。 -/
theorem putNsGlobals_empty_no_shell (ns : Option NeumeExtras)
    (hnoVb : (ns.getD {}).voicebank = none)
    (hnoMix : (ns.getD {}).mix = none) :
    putNsGlobals ns [] = none := by
  simp [putNsGlobals, hnoVb, hnoMix]

/-- 规范化结果未改变原 `extras[:neume]` 时，严格返回 `none`（不落历史边）。 -/
theorem updateGlobalsEdge_unchanged_none (ns : Option NeumeExtras)
    (updates : List (String × Option GlobalValue))
    (heq : putNsGlobals ns (mergeKnobs (mountedGlobals ns) updates) = ns) :
    updateGlobalsEdge ns updates = none := by
  simp [updateGlobalsEdge, heq]

/-- 当结果相对原 `extras[:neume]` 实际变化时，精确产出待提交的新值。 -/
theorem updateGlobalsEdge_changed_some (ns : Option NeumeExtras)
    (updates : List (String × Option GlobalValue))
    (hne : putNsGlobals ns (mergeKnobs (mountedGlobals ns) updates) ≠ ns) :
    updateGlobalsEdge ns updates = some (putNsGlobals ns (mergeKnobs (mountedGlobals ns) updates)) := by
  simp [updateGlobalsEdge, hne]

end TrackGlobals

end NeumeCore
