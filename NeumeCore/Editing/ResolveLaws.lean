import NeumeCore.Editing.Resolve
import NeumeCore.Editing.WorkspaceLaws

/-!
# NeumeCore.ResolveLaws

C3 形式化不变量与定理（镜像 `Coconut.Render.Resolve` 全部契约）：
1. **阶段一守恒**：`transportTrack` / `transportTracks` / `transportAll` 对工作区全部存活 patch
   精确划分，绝无静默丢失。
2. **阶段二守恒、无短路聚合与 `:probe` 豁免**：
   - `resolveAll` 长度守恒与全流程端到端总守恒；
   - 四类失败精确刻画（`unknownChannel` / `projectionFailed` / `conflict` / `transport`）；
   - 无短路完备性（任意一条幸存 patch 裁决失败必出现在 `resolveEntries` 中）；
   - `:probe` 阶段恒返回 `.ok patch.payload`，与 `projection` / `digest` 完全无关。
3. **一票否决等价律（`runCheck`）**：
   - `runCheck` 返回 `.passed` 当且仅当两阶段失败列表均为空；
   - 任意单条 transport 或 resolve 失败即触发整体 `.failed` 否决；
   - 无 patch 工作区必返回 `.passed [] []`。
4. **端口折叠代数律**：
   - `foldResolved` 产出严格无重复端口键（`Nodup`）；
   - 同端口后写覆盖前写，未触及端口保持原值。
5. **写时 / 检查时传输幂等性**：
   - 串接 `Space.Valid` 与 `Workspace.Valid`：已对齐到轨道当前 `space.version` 的合法锚点，
     经 `Resolve.transportTrack` / `Resolve.transportAll` 必然零死亡且锚点原样不变。
-/

set_option autoImplicit false

namespace NeumeCore
namespace Resolve

-- ============================================================
-- 1. 阶段一：Transport 守恒与空轨性质
-- ============================================================

theorem transportTrack_empty_patches {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (track : Track V Meta Extras Payload)
    (hempty : track.patches = []) :
    transportTrack (ProjErr := ProjErr) ws track = ([], []) := by
  simp [transportTrack, hempty]

theorem transportTrack_conservation {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (track : Track V Meta Extras Payload) :
    let (surv, entries) := transportTrack (ProjErr := ProjErr) ws track
    surv.length + entries.length = track.patches.length := by
  unfold transportTrack
  cases hempty : track.patches.isEmpty with
  | true =>
      dsimp only
      cases h : track.patches with
      | nil => simp
      | cons _ _ => simp [h] at hempty
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcons := Track.transportPatches_conservation track
        (some (WarpProvider.forCoord track.coordDomain track.spansByVersion
          (Track.metricAnchors track.patches) (Workspace.warpContext ws track)))
      dsimp only at hcons ⊢
      rw [List.length_map]
      exact hcons

theorem transportTracks_conservation {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (tracks : List (TrackId × Track V Meta Extras Payload)) :
    let (surv, entries) := transportTracks (ProjErr := ProjErr) ws tracks
    surv.length + entries.length = (tracks.map (fun (_, t) => t.patches.length)).sum := by
  induction tracks with
  | nil => simp [transportTracks]
  | cons hd tl ih =>
      rcases hd with ⟨tid, track⟩
      dsimp only [transportTracks]
      have h1 := transportTrack_conservation (ProjErr := ProjErr) ws track
      dsimp only at h1 ih ⊢
      rw [List.length_append, List.length_append, List.map_cons, List.sum_cons]
      dsimp only
      omega

/-- 阶段一全量守恒律：工作区全部存活 patch（含 globals）经 Transport 后恰好划分为幸存与失败条目。 -/
theorem transportAll_conservation {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload) :
    let (surv, entries) := transportAll (ProjErr := ProjErr) ws
    surv.length + entries.length = totalPatches ws := by
  unfold transportAll totalPatches
  exact transportTracks_conservation ws (Workspace.allTracks ws)

theorem transportTracks_empty_of_no_patches {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (tracks : List (TrackId × Track V Meta Extras Payload))
    (hno : ∀ pair ∈ tracks, pair.2.patches = []) :
    transportTracks (ProjErr := ProjErr) ws tracks = ([], []) := by
  induction tracks with
  | nil => simp [transportTracks]
  | cons hd tl ih =>
      rcases hd with ⟨tid, track⟩
      have hhd : track.patches = [] := hno (tid, track) (by simp)
      have htl : ∀ pair ∈ tl, pair.2.patches = [] :=
        fun pair hp => hno pair (by simp [hp])
      simp [transportTracks, transportTrack_empty_patches ws track hhd, ih htl]

theorem transportAll_empty_of_no_patches {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (hno : ∀ pair ∈ Workspace.allTracks ws, pair.2.patches = []) :
    transportAll (ProjErr := ProjErr) ws = ([], []) :=
  transportTracks_empty_of_no_patches ws (Workspace.allTracks ws) hno

-- ============================================================
-- 2. 阶段二：Resolve 守恒、无短路聚合、四类错误与 `:probe` 豁免
-- ============================================================

theorem resolveAll_conservation {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (survivors : List (EditPatch Payload)) :
    let (resolved, entries) := resolveAll digest ws channels survivors
    resolved.length + entries.length = survivors.length := by
  induction survivors with
  | nil => simp [resolveAll]
  | cons p rest ih =>
      dsimp only [resolveAll]
      cases h : resolvePatch digest ws channels p with
      | ok payload =>
          dsimp only at ih ⊢
          simp only [List.length_cons]
          omega
      | error entry =>
          dsimp only at ih ⊢
          simp only [List.length_cons]
          omega

/-- 两阶段端到端总守恒律：工作区每条存活 patch 要么进入 `resolved`，要么化作一条可见 `CheckEntry`。 -/
theorem resolve_total_conservation {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val) :
    let (surv, tEntries) := transportAll (ProjErr := ProjErr) ws
    let (resolved, rEntries) := resolveAll digest ws channels surv
    resolved.length + (tEntries ++ rEntries).length = totalPatches ws := by
  have h1 := transportAll_conservation (ProjErr := ProjErr) ws
  have h2 := resolveAll_conservation digest ws channels (transportAll (ProjErr := ProjErr) ws).1
  dsimp only at h1 h2 ⊢
  rw [List.length_append]
  omega

/-- `:probe` 阶段豁免定理：绝不调用 `projection` / `digest`，恒返回 `.ok patch.payload`。 -/
theorem resolveOne_probe_ok {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (patch : EditPatch Payload)
    (spec : ChannelSpec (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (hprobe : spec.resolveStage = .probe) :
    resolveOne digest ws patch spec = .ok patch.payload := by
  simp [resolveOne, hprobe]

/-- `:probe` 阶段对 `projection` 与 `digest` 完全不敏感。 -/
theorem resolveOne_probe_projection_irrelevant
    {V Meta Extras Payload Base₁ Base₂ ProjErr Node Port Val : Type}
    (digest₁ : Base₁ → String) (digest₂ : Base₂ → String)
    (ws : Workspace V Meta Extras Payload)
    (patch : EditPatch Payload)
    (spec₁ : ChannelSpec (Workspace V Meta Extras Payload) Payload Base₁ ProjErr Node Port Val)
    (spec₂ : ChannelSpec (Workspace V Meta Extras Payload) Payload Base₂ ProjErr Node Port Val)
    (hp₁ : spec₁.resolveStage = .probe) (hp₂ : spec₂.resolveStage = .probe) :
    resolveOne digest₁ ws patch spec₁ = resolveOne digest₂ ws patch spec₂ := by
  simp [resolveOne, hp₁, hp₂]

theorem resolvePatch_unknown_channel {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (patch : EditPatch Payload)
    (hmiss : lookupAssoc channels patch.channel = none) :
    resolvePatch digest ws channels patch =
      .error { kind := .unknownChannel, trackId := patch.trackId, patch := patch, channel := patch.channel } := by
  simp [resolvePatch, hmiss]

theorem resolvePatch_projection_failed {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (patch : EditPatch Payload)
    (spec : ChannelSpec (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (err : ProjErr)
    (hlookup : lookupAssoc channels patch.channel = some spec)
    (hstatic : spec.resolveStage = .static)
    (hproj : spec.projection ws patch = .error err) :
    resolvePatch digest ws channels patch =
      .error { kind := .projectionFailed err, trackId := patch.trackId, patch := patch, channel := patch.channel } := by
  simp [resolvePatch, hlookup, resolveOne, hstatic, hproj]

theorem resolvePatch_conflict {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (patch : EditPatch Payload)
    (spec : ChannelSpec (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (freshBase : Base)
    (hlookup : lookupAssoc channels patch.channel = some spec)
    (hstatic : spec.resolveStage = .static)
    (hproj : spec.projection ws patch = .ok freshBase)
    (hne : digest freshBase ≠ patch.baseDigest) :
    resolvePatch digest ws channels patch =
      .error
        { kind := .conflict patch.baseDigest (digest freshBase)
          trackId := patch.trackId
          patch := patch
          channel := patch.channel } := by
  have hbeq : (digest freshBase == patch.baseDigest) = false := beq_false_of_ne hne
  simp [resolvePatch, hlookup, resolveOne, hstatic, hproj, resolveDigest, hbeq]

theorem resolvePatch_static_ok {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (patch : EditPatch Payload)
    (spec : ChannelSpec (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (freshBase : Base)
    (hlookup : lookupAssoc channels patch.channel = some spec)
    (hstatic : spec.resolveStage = .static)
    (hproj : spec.projection ws patch = .ok freshBase)
    (heq : digest freshBase = patch.baseDigest) :
    resolvePatch digest ws channels patch = .ok patch.payload := by
  simp [resolvePatch, hlookup, resolveOne, hstatic, hproj, resolveDigest, heq]

/-- 无短路完备性：`resolveEntries` 精确包含所有裁决失败的幸存 patch 所产出的错误条目。 -/
theorem resolveAll_mem_error_iff {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (survivors : List (EditPatch Payload))
    (entry : CheckEntry Payload ProjErr) :
    entry ∈ (resolveAll digest ws channels survivors).2 ↔
      ∃ p ∈ survivors, resolvePatch digest ws channels p = .error entry := by
  induction survivors with
  | nil => simp [resolveAll]
  | cons p rest ih =>
      dsimp only [resolveAll]
      cases h : resolvePatch digest ws channels p with
      | ok payload =>
          dsimp only
          rw [ih]
          constructor
          · rintro ⟨q, hq, hres⟩
            exact ⟨q, List.mem_cons_of_mem p hq, hres⟩
          · rintro ⟨q, hq, hres⟩
            rcases List.mem_cons.mp hq with rfl | hmem
            · rw [h] at hres; cases hres
            · exact ⟨q, hmem, hres⟩
      | error e =>
          dsimp only
          rw [List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨q, hq, hres⟩)
            · exact ⟨p, List.mem_cons_self, h⟩
            · exact ⟨q, List.mem_cons_of_mem p hq, hres⟩
          · rintro ⟨q, hq, hres⟩
            rcases List.mem_cons.mp hq with rfl | hmem
            · rw [h] at hres; cases hres; exact Or.inl rfl
            · exact Or.inr ⟨q, hmem, hres⟩

/-- 阶段二成功集合精确刻画。 -/
theorem resolveAll_mem_ok_iff {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (survivors : List (EditPatch Payload))
    (pair : EditPatch Payload × Payload) :
    pair ∈ (resolveAll digest ws channels survivors).1 ↔
      pair.1 ∈ survivors ∧ resolvePatch digest ws channels pair.1 = .ok pair.2 := by
  induction survivors with
  | nil => simp [resolveAll]
  | cons p rest ih =>
      dsimp only [resolveAll]
      cases h : resolvePatch digest ws channels p with
      | ok payload =>
          dsimp only
          rw [List.mem_cons, ih]
          constructor
          · rintro (heq | ⟨hmem, hres⟩)
            · rw [heq]; exact ⟨List.mem_cons_self, h⟩
            · exact ⟨List.mem_cons_of_mem p hmem, hres⟩
          · rintro ⟨hmem, hres⟩
            rcases List.mem_cons.mp hmem with hpeq | htail
            · rw [hpeq, h] at hres
              cases hres
              rcases pair with ⟨p', pay'⟩
              dsimp only at hpeq
              subst hpeq
              exact Or.inl rfl
            · exact Or.inr ⟨htail, hres⟩
      | error e =>
          dsimp only
          rw [ih]
          constructor
          · rintro ⟨hmem, hres⟩
            exact ⟨List.mem_cons_of_mem p hmem, hres⟩
          · rintro ⟨hmem, hres⟩
            rcases List.mem_cons.mp hmem with hpeq | htail
            · rw [hpeq, h] at hres; cases hres
            · exact ⟨htail, hres⟩

/-- 若全部幸存 patch 均属已注册的 `:probe` channel，则阶段二零冲突且原样放行所有 payload。 -/
theorem resolveAll_all_probe_clean {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (survivors : List (EditPatch Payload))
    (hall : ∀ p ∈ survivors, ∃ spec, lookupAssoc channels p.channel = some spec ∧ spec.resolveStage = .probe) :
    resolveAll digest ws channels survivors = (survivors.map (fun p => (p, p.payload)), []) := by
  induction survivors with
  | nil => simp [resolveAll]
  | cons p rest ih =>
      rcases hall p List.mem_cons_self with ⟨spec, hlookup, hprobe⟩
      have hrest := ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
      have hp : resolvePatch digest ws channels p = .ok p.payload := by
        simp [resolvePatch, hlookup, resolveOne, hprobe]
      simp [resolveAll, hrest, hp]

-- ============================================================
-- 3. 一票否决等价律与 `runCheck` 端到端定理
-- ============================================================

/-- 一票否决等价律：`runCheck` 通过当且仅当 Transport 与 Resolve 两阶段错误条目均为空。 -/
theorem runCheck_passed_iff {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val) :
    (∃ inter surv, runCheck digest ws channels = .passed inter surv) ↔
      (transportAll (ProjErr := ProjErr) ws).2 = [] ∧
      (resolveAll digest ws channels (transportAll (ProjErr := ProjErr) ws).1).2 = [] := by
  rw [runCheck_eq]
  cases htr : transportAll (ProjErr := ProjErr) ws with
  | mk surv tEntries =>
      dsimp only
      cases hres : resolveAll digest ws channels surv with
      | mk resolved rEntries =>
          dsimp only
          cases happ : tEntries ++ rEntries with
          | nil =>
              have hboth := List.append_eq_nil_iff.mp happ
              exact ⟨fun _ => hboth, fun _ => ⟨foldResolved channels resolved, surv, rfl⟩⟩
          | cons e es =>
              constructor
              · rintro ⟨inter, surv', h⟩; cases h
              · rintro ⟨ht, hr⟩
                rw [ht, hr] at happ
                cases happ

/-- `runCheck` 失败当且仅当合并条目非空，且返回的正是完整的 `tEntries ++ rEntries`。 -/
theorem runCheck_failed_iff {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (entries : List (CheckEntry Payload ProjErr)) :
    runCheck digest ws channels = .failed entries ↔
      entries =
        (transportAll (ProjErr := ProjErr) ws).2 ++
        (resolveAll digest ws channels (transportAll (ProjErr := ProjErr) ws).1).2 ∧
      entries ≠ [] := by
  rw [runCheck_eq]
  cases htr : transportAll (ProjErr := ProjErr) ws with
  | mk surv tEntries =>
      dsimp only
      cases hres : resolveAll digest ws channels surv with
      | mk resolved rEntries =>
          dsimp only
          cases happ : tEntries ++ rEntries with
          | nil =>
              constructor
              · intro h; cases h
              · rintro ⟨rfl, hne⟩; exact absurd rfl hne
          | cons e es =>
              constructor
              · intro h
                cases h
                exact ⟨rfl, List.cons_ne_nil e es⟩
              · rintro ⟨rfl, _⟩
                rfl

/-- 任一条 Transport 失败都一票否决整批检查并出现在返回条目中。 -/
theorem runCheck_single_transport_vetoes {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    {entry : CheckEntry Payload ProjErr}
    (hmem : entry ∈ (transportAll (ProjErr := ProjErr) ws).2) :
    ∃ entries, runCheck digest ws channels = .failed entries ∧ entry ∈ entries := by
  let entries :=
    (transportAll (ProjErr := ProjErr) ws).2 ++
    (resolveAll digest ws channels (transportAll (ProjErr := ProjErr) ws).1).2
  have hin : entry ∈ entries := List.mem_append_left _ hmem
  have hne : entries ≠ [] := by
    intro hempty
    rw [hempty] at hin
    cases hin
  refine ⟨entries, ?_, hin⟩
  exact (runCheck_failed_iff digest ws channels entries).mpr ⟨rfl, hne⟩

/-- 任一条 Resolve 失败（未知 channel / 投影失败 / 摘要冲突）都一票否决整批检查并出现在返回条目中。 -/
theorem runCheck_single_resolve_vetoes {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    {entry : CheckEntry Payload ProjErr}
    (hmem : entry ∈ (resolveAll digest ws channels (transportAll (ProjErr := ProjErr) ws).1).2) :
    ∃ entries, runCheck digest ws channels = .failed entries ∧ entry ∈ entries := by
  let entries :=
    (transportAll (ProjErr := ProjErr) ws).2 ++
    (resolveAll digest ws channels (transportAll (ProjErr := ProjErr) ws).1).2
  have hin : entry ∈ entries := List.mem_append_right _ hmem
  have hne : entries ≠ [] := by
    intro hempty
    rw [hempty] at hin
    cases hin
  refine ⟨entries, ?_, hin⟩
  exact (runCheck_failed_iff digest ws channels entries).mpr ⟨rfl, hne⟩

/-- 当 `runCheck` 通过时，幸存 patch 数量严格等于工作区总 patch 数量。 -/
theorem runCheck_passed_survivors_count {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    {inter : List (PortRef Node Port × Val)} {surv : List (EditPatch Payload)}
    (hpass : runCheck digest ws channels = .passed inter surv) :
    surv.length = totalPatches ws := by
  have hcons := transportAll_conservation (ProjErr := ProjErr) ws
  rw [runCheck_eq] at hpass
  cases htr : transportAll (ProjErr := ProjErr) ws with
  | mk surv0 tEntries =>
      rw [htr] at hpass hcons
      dsimp only at hpass hcons
      cases hres : resolveAll digest ws channels surv0 with
      | mk resolved rEntries =>
          rw [hres] at hpass
          dsimp only at hpass
          cases happ : tEntries ++ rEntries with
          | nil =>
              rw [happ] at hpass
              cases hpass
              have ht : tEntries = [] := (List.append_eq_nil_iff.mp happ).1
              rw [ht] at hcons
              simp at hcons
              exact hcons
          | cons e es =>
              rw [happ] at hpass
              cases hpass

/-- 空 patch 工作区必通过检查并产出空干预与空幸存列表。 -/
theorem runCheck_empty_patches {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (hno : ∀ pair ∈ Workspace.allTracks ws, pair.2.patches = []) :
    runCheck digest ws channels = .passed [] [] := by
  have htr := transportAll_empty_of_no_patches (ProjErr := ProjErr) ws hno
  simp [runCheck_eq, htr, resolveAll, foldResolved]

-- ============================================================
-- 4. 端口折叠代数律
-- ============================================================

theorem putBindings_keys_nodup {Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (acc bindings : List (PortRef Node Port × Val))
    (hnd : (acc.map Prod.fst).Nodup) :
    ((putBindings acc bindings).map Prod.fst).Nodup := by
  induction bindings generalizing acc with
  | nil => exact hnd
  | cons hd tl ih =>
      rcases hd with ⟨portRef, val⟩
      exact ih (putAssoc acc portRef val) (putAssoc_keys_nodup acc portRef val hnd)

/-- `foldResolved` 输出的端口干预映射严格无重复端口键。 -/
theorem foldResolved_keys_nodup {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (resolved : List (EditPatch Payload × Payload)) :
    ((foldResolved channels resolved).map Prod.fst).Nodup := by
  have hstep :
      ∀ (rs : List (EditPatch Payload × Payload)) (acc : List (PortRef Node Port × Val)),
        (acc.map Prod.fst).Nodup →
        ((rs.foldl (foldChannel channels) acc).map Prod.fst).Nodup := by
    intro rs
    induction rs with
    | nil => intro acc hnd; exact hnd
    | cons hd tl ih =>
        intro acc hnd
        rcases hd with ⟨patch, payload⟩
        dsimp only [List.foldl_cons]
        cases h : lookupAssoc channels patch.channel with
        | none => simpa only [foldChannel, h] using ih acc hnd
        | some spec =>
            simpa only [foldChannel, h] using ih _ (putBindings_keys_nodup acc (spec.target patch payload) hnd)
  unfold foldResolved
  exact hstep resolved [] (by simp)

theorem putBindings_append {Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (acc bs₁ bs₂ : List (PortRef Node Port × Val)) :
    putBindings acc (bs₁ ++ bs₂) = putBindings (putBindings acc bs₁) bs₂ := by
  unfold putBindings
  exact List.foldl_append

theorem putBindings_lookup_last {Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (acc bs : List (PortRef Node Port × Val)) (port : PortRef Node Port) (val : Val) :
    lookupAssoc (putBindings acc (bs ++ [(port, val)])) port = some val := by
  rw [putBindings_append]
  simp [putBindings, lookupAssoc_putAssoc_eq]

theorem putBindings_lookup_ne {Node Port Val : Type} [DecidableEq Node] [DecidableEq Port]
    (acc bs : List (PortRef Node Port × Val)) (port : PortRef Node Port)
    (hnot : port ∉ bs.map Prod.fst) :
    lookupAssoc (putBindings acc bs) port = lookupAssoc acc port := by
  induction bs generalizing acc with
  | nil => simp [putBindings]
  | cons hd tl ih =>
      rcases hd with ⟨p', v'⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      rcases hnot with ⟨hne, hrest⟩
      unfold putBindings
      dsimp only [List.foldl_cons]
      change lookupAssoc (putBindings (putAssoc acc p' v') tl) port = lookupAssoc acc port
      rw [ih (putAssoc acc p' v') hrest]
      exact lookupAssoc_putAssoc_ne acc v' hne

/-- 同端口后写覆盖前写定理。 -/
theorem foldResolved_append_last_write_wins {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (rs : List (EditPatch Payload × Payload))
    (patch : EditPatch Payload) (payload : Payload)
    (spec : ChannelSpec (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val)
    (prefixBindings : List (PortRef Node Port × Val))
    (port : PortRef Node Port) (val : Val)
    (hlookup : lookupAssoc channels patch.channel = some spec)
    (htarget : spec.target patch payload = prefixBindings ++ [(port, val)]) :
    lookupAssoc (foldResolved channels (rs ++ [(patch, payload)])) port = some val := by
  unfold foldResolved
  rw [List.foldl_append]
  dsimp only [List.foldl_cons, List.foldl_nil]
  simp only [foldChannel, hlookup]
  rw [htarget]
  exact putBindings_lookup_last _ prefixBindings port val

-- ============================================================
-- 5. 写时 / 检查时传输幂等性（串接 `Space.Valid` 与 `Workspace.Valid`）
-- ============================================================

/-- 对合法身份空间，从当前最新版本 `space.version` 读取日志恒为空。 -/
theorem space_logFrom_version_eq_nil {Id : Type} [DecidableEq Id]
    {space : Space Id} (hv : Space.Valid space) :
    Space.logFrom space space.version = .ok [] := by
  unfold Space.logFrom
  have hnotgt : ¬ space.version > space.version := Nat.lt_irrefl _
  have hnotlt : ¬ space.version < space.baseVersion := Nat.not_lt.mpr hv.baseLeVersion
  simp only [hnotgt, ↓reduceIte, hnotlt]
  congr 1
  rw [List.filter_eq_nil_iff]
  intro e he
  have hle : e.1 ≤ space.version := (hv.logBounds e he).2
  simp [Nat.not_lt.mpr hle]

/-- 锚点与当前轨道空间对齐且结构合法（即刚由写时 transport 产出的存活锚状态）。 -/
def AnchorAligned (space : Space ElemId) : Anchor ElemId CoordDomain → Prop
  | .ordinal o =>
      o.atVersion = space.version ∧
      Transport.firstMissing space.ids o.refs = none ∧
      (o.adjacent = true → Transport.consecutive o.refs space.ids = true)
  | .relative r =>
      r.atVersion = space.version ∧
      Transport.firstMissing space.ids [r.ref] = none
  | .metric m =>
      m.atVersion = space.version ∧
      m.start ≤ m.stop

/-- 对齐到合法空间当前版本的单条 patch，再执行 `Track.transportOne` 必原样存活。 -/
theorem transportOne_aligned_eq_self {Payload : Type}
    (patch : EditPatch Payload) (space : Space ElemId)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError))
    (hv : Space.Valid space)
    (halign : AnchorAligned space patch.anchor)
    (hprov : ∀ m, patch.anchor = .metric m → provider.isSome = true) :
    Track.transportOne patch space provider = .ok (.ok patch.anchor) := by
  have hlog : Space.logFrom space space.version = .ok [] := space_logFrom_version_eq_nil hv
  cases hanch : patch.anchor with
  | ordinal o =>
      rw [hanch] at halign
      rcases halign with ⟨hver, hmiss, hadj⟩
      unfold Track.transportOne
      rw [hanch]
      simp only [Transport.transport, Transport.ordinalResult, Transport.transportOrdinalCore,
        hver, hlog, List.flatMap_nil, Transport.remapAll, Transport.finishOrdinal, hmiss]
      have hnotlt : ¬ o.refs.length < o.refs.length := Nat.lt_irrefl _
      cases ho : o.adjacent with
      | false =>
          rcases o with ⟨refs, adj, atVer⟩
          dsimp only at ho hver
          subst ho; subst hver
          simp
      | true =>
          have hcons : Transport.consecutive o.refs space.ids = true := hadj ho
          rcases o with ⟨refs, adj, atVer⟩
          dsimp only at ho hver hcons hnotlt
          subst ho; subst hver
          simp [hnotlt, hcons]
  | relative r =>
      rw [hanch] at halign
      rcases halign with ⟨hver, hmiss⟩
      unfold Track.transportOne
      rw [hanch]
      simp only [Transport.transport, Transport.relativeResult, Transport.transportRelativeCore,
        Transport.transportOrdinalCore, hver, hlog, List.flatMap_nil, Transport.remapAll,
        Transport.finishOrdinal, hmiss]
      rcases r with ⟨ref, fromOff, toOff, atVer⟩
      dsimp only at hver
      subst hver
      simp
  | metric m =>
      rw [hanch] at halign
      rcases halign with ⟨hver, hle⟩
      have hsome := hprov m hanch
      cases provider with
      | none => simp at hsome
      | some wp =>
          have hnotlt : ¬ m.stop < m.start := Rat.not_lt.mpr hle
          unfold Track.transportOne
          rw [hanch]
          simp only [Transport.transport, Transport.transportMetric, hnotlt, ↓reduceIte,
            Transport.foldWarp, hver, hlog, Transport.foldWarp.loop, Warp.mapInterval]
          rcases m with ⟨coord, start, stop, atVer⟩
          dsimp only at hver hle hnotlt
          subst hver
          simp

private theorem transportPatchesGo_aligned {Payload : Type}
    (space : Space ElemId)
    (provider : Option (Transport.WarpProvider ElemId CoordDomain WarpProviderError))
    (hv : Space.Valid space)
    (survAcc : List (EditPatch Payload))
    (deadAcc : List (EditPatch Payload × DeadReason))
    (patches : List (EditPatch Payload))
    (halign : ∀ p ∈ patches, AnchorAligned space p.anchor)
    (hprov : ∀ p ∈ patches, ∀ m, p.anchor = .metric m → provider.isSome = true) :
    Track.transportPatchesGo space provider survAcc deadAcc patches =
      (survAcc.reverse ++ patches, deadAcc.reverse) := by
  induction patches generalizing survAcc deadAcc with
  | nil => simp [Track.transportPatchesGo]
  | cons p rest ih =>
      have hp_align := halign p List.mem_cons_self
      have hp_prov := hprov p List.mem_cons_self
      have hone := transportOne_aligned_eq_self p space provider hv hp_align hp_prov
      dsimp only [Track.transportPatchesGo]
      rw [hone]
      dsimp only
      have hpEq : { p with anchor := p.anchor } = p := by
        cases p; rfl
      rw [hpEq]
      have hrest := ih (p :: survAcc) deadAcc
        (fun q hq => halign q (List.mem_cons_of_mem p hq))
        (fun q hq => hprov q (List.mem_cons_of_mem p hq))
      rw [hrest]
      simp [List.reverse_cons]

/-- 对齐轨道上的检查期 Transport 幂等定理：零死亡且按原序返回全部 patch（锚点不变）。 -/
theorem transportTrack_aligned_zero_dead {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (track : Track V Meta Extras Payload)
    (hv : Space.Valid track.space)
    (halign : ∀ p ∈ track.patches, AnchorAligned track.space p.anchor) :
    transportTrack (ProjErr := ProjErr) ws track = (track.patches, []) := by
  unfold transportTrack
  cases hempty : track.patches.isEmpty with
  | true =>
      dsimp only
      cases h : track.patches with
      | nil => rfl
      | cons _ _ => simp [h] at hempty
  | false =>
      dsimp only
      unfold Track.transportPatches
      have hgo := transportPatchesGo_aligned track.space
        (some (WarpProvider.forCoord track.coordDomain track.spansByVersion
          (Track.metricAnchors track.patches) (Workspace.warpContext ws track)))
        hv [] [] track.patches halign (fun _ _ _ _ => rfl)
      rw [hgo]
      simp

private theorem transportTracks_aligned_zero_dead {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (tracks : List (TrackId × Track V Meta Extras Payload))
    (hvalid : ∀ pair ∈ tracks, Space.Valid pair.2.space)
    (halign : ∀ pair ∈ tracks, ∀ p ∈ pair.2.patches, AnchorAligned pair.2.space p.anchor) :
    transportTracks (ProjErr := ProjErr) ws tracks =
      (tracks.flatMap (fun (_, t) => t.patches), []) := by
  induction tracks with
  | nil => simp [transportTracks]
  | cons hd tl ih =>
      rcases hd with ⟨tid, track⟩
      have hv_hd : Space.Valid track.space := hvalid (tid, track) List.mem_cons_self
      have ha_hd : ∀ p ∈ track.patches, AnchorAligned track.space p.anchor :=
        halign (tid, track) List.mem_cons_self
      have htr_hd := transportTrack_aligned_zero_dead (ProjErr := ProjErr) ws track hv_hd ha_hd
      have htr_tl := ih
        (fun pair hp => hvalid pair (List.mem_cons_of_mem _ hp))
        (fun pair hp => halign pair (List.mem_cons_of_mem _ hp))
      simp [transportTracks, htr_hd, htr_tl]

private theorem mem_assoc_lookup_of_nodup {K V : Type} [DecidableEq K] :
    ∀ {xs : List (K × V)}, (xs.map Prod.fst).Nodup →
      ∀ {k : K} {v : V}, (k, v) ∈ xs → lookupAssoc xs k = some v
  | [], _, _, _, hm => by cases hm
  | (k', v') :: rest, hnd, k, v, hm => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd_tl⟩
      simp only [List.mem_cons] at hm
      rcases hm with ⟨rfl, rfl⟩ | htl
      · simp [lookupAssoc]
      · have hne : k' ≠ k := by
          intro heq
          subst heq
          exact hnot (List.mem_map_of_mem htl)
        simp only [lookupAssoc, hne, ↓reduceIte]
        exact mem_assoc_lookup_of_nodup hnd_tl htl

/--
写时 / 检查时传输幂等性（全工作区版）：
若 `Workspace.Valid ws` 且全部轨道的存活 patch 已对齐到轨道当前版本（例如刚由写时 transport 落账），
则 `Resolve.transportAll` 必然零死亡并按轨道原序返回全部 patch。
-/
theorem transportAll_aligned_zero_dead {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (hvalid : Workspace.Valid ws)
    (halign : ∀ pair ∈ Workspace.allTracks ws, ∀ p ∈ pair.2.patches, AnchorAligned pair.2.space p.anchor) :
    transportAll (ProjErr := ProjErr) ws =
      ((Workspace.allTracks ws).flatMap (fun (_, t) => t.patches), []) := by
  unfold transportAll
  apply transportTracks_aligned_zero_dead ws (Workspace.allTracks ws)
  · intro pair hp
    rcases pair with ⟨tid, track⟩
    unfold Workspace.allTracks at hp
    rcases List.mem_append.mp hp with hg | ht
    · have hl := mem_assoc_lookup_of_nodup hvalid.globals_nodup hg
      exact (hvalid.globals_wellFormed tid track hl).2.2.1
    · have hl := mem_assoc_lookup_of_nodup hvalid.tracks_nodup ht
      exact (hvalid.tracks_wellFormed tid track hl).2.2.2.1
  · exact halign

end Resolve
end NeumeCore
