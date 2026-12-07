import NeumeCore.SVS.PinLifecycle
import NeumeCore.Generic.CheckPipelineLaws
import NeumeCore.Generic.RepatchLaws

/-! 冻结迁移前的 checkedProbe 编排，用于逐输入行为保持证明。 -/

set_option autoImplicit false

namespace NeumeCore.PinLifecycle

def checkedProbeReference (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List TrackPatch) (legacyChecked : LoweredPins) (probe : ProbeInput) :
    CheckOutcome :=
  let staticIssues :=
    patches.filterMap fun p =>
      if p.anchorAligned then none
      else some
        { stage := .static
          trackId := trackId
          patchId := some p.id
          noteId := some p.noteId
          channel := some p.channel
          reason := .staticTransportFailed (.discarded "unaligned") }
  if !staticIssues.isEmpty then
    .failed staticIssues
  else
    match resolvePins trackId patches with
    | .error issue => .failed [issue]
    | .ok resolved =>
        match loweredPins caps notes resolved legacyChecked with
        | .error err =>
            let pinIssue : CheckIssue :=
              { stage := .pin, trackId := trackId, reason := err }
            let idIssues := adjudicate digest trackId notes voicebankDigest phonologyDigest patches
            .failed (pinIssue :: idIssues)
        | .ok pins =>
            let modelIssues :=
              probe.modelErrors.map fun msg =>
                { stage := .model, trackId := trackId, reason := .modelProbeFailed msg }
            let idIssues := adjudicate digest trackId notes voicebankDigest phonologyDigest patches
            let all := modelIssues ++ idIssues
            if all.isEmpty then .passed pins else .failed all


/-- 所有输入上，新入口与迁移前编排逐值相等（包括条目顺序和失败优先级）。 -/
theorem checkedProbe_eq_reference (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List TrackPatch) (legacyChecked : LoweredPins) (probe : ProbeInput) :
    checkedProbe digest caps trackId notes vb ph patches legacyChecked probe =
      checkedProbeReference digest caps trackId notes vb ph patches legacyChecked probe := by
  unfold checkedProbe checkedProbeReference checkedProbeStages Generic.runCheckPipeline
  dsimp only
  split
  · rfl
  · cases hr : resolvePins trackId patches with
    | error issue => rfl
    | ok resolved =>
        dsimp only
        cases hl : loweredPins caps notes resolved legacyChecked with
        | error err => rfl
        | ok pins =>
            dsimp only
            split <;> rfl

/-- 现有入口直接复用公共成功契约，不重证一份独立的控制流性质。 -/
theorem checkedProbe_passed_iff_stages_clean (digest : PinBase → String)
    (caps : RuntimeCapabilities) (trackId : TrackId) (notes : List PinNote)
    (vb ph : Option String) (patches : List TrackPatch) (legacyChecked : LoweredPins)
    (probe : ProbeInput) (pins : LoweredPins) :
    let stages := checkedProbeStages digest caps trackId notes vb ph patches legacyChecked probe
    checkedProbe digest caps trackId notes vb ph patches legacyChecked probe = .passed pins ↔
      stages.staticIssues () = [] ∧ ∃ resolved,
        stages.resolve () = .ok resolved ∧ stages.lower resolved = .ok pins ∧
        stages.modelIssues pins = [] ∧ stages.identityIssues () = [] := by
  dsimp only
  rw [← Generic.pipeline_passed_iff]
  unfold checkedProbe
  cases Generic.runCheckPipeline
    (checkedProbeStages digest caps trackId notes vb ph patches legacyChecked probe) <;>
    simp [Generic.PipelineOutcome.fold]

theorem planRepatchAux_eq_generic {Ph : Type} (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (np : NotePhonemes Ph) (targets : List (TrackPatch × String))
    (discards : List String) (attaches : List TrackPatch) (results : List RepatchItemResult) :
    let batch := Generic.planReplacementsAux (repatchPolicy digest trackId notes vb ph np)
      discards attaches results targets
    planRepatchAux digest trackId notes vb ph np discards attaches results targets =
      ⟨batch.discards, batch.attaches, batch.reports⟩ := by
  induction targets generalizing discards attaches results with
  | nil => rfl
  | cons target rest ih =>
      rcases target with ⟨patch, newId⟩
      cases he : planRepatchOne digest trackId notes vb ph np patch newId with
      | error err =>
          simpa [planRepatchAux, Generic.planReplacementsAux, repatchPolicy, he] using
            ih discards attaches (⟨patch.id, .degraded err⟩ :: results)
      | ok candidate =>
          rcases candidate with ⟨replacement, redirected⟩
          simpa [planRepatchAux, Generic.planReplacementsAux, repatchPolicy, he] using
            ih (patch.id :: discards) (replacement :: attaches)
              (⟨patch.id, .repatched redirected⟩ :: results)

theorem planRepatch_eq_reference {Ph : Type} (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (np : NotePhonemes Ph) (targets : List (TrackPatch × String)) :
    planRepatch digest trackId notes vb ph np targets =
      planRepatchAux digest trackId notes vb ph np [] [] [] targets := by
  exact (planRepatchAux_eq_generic digest trackId notes vb ph np targets [] [] []).symm

end NeumeCore.PinLifecycle

