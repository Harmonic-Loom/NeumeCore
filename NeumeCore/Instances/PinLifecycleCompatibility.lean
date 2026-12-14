import NeumeCore.SVS.PinLifecycle
import NeumeCore.Generic.CheckPipelineLaws
import NeumeCore.Generic.RepatchLaws

/-! 冻结迁移前的 checkedProbe 编排，用于逐输入行为保持证明。 -/

set_option autoImplicit false

namespace NeumeCore.PinLifecycle

def checkedProbeReference (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (patches : List SvsPatch) (legacyChecked : LoweredPins) (probe : ProbeInput)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {}) :
    CheckOutcome :=
  let staticIssues :=
    patches.filterMap fun p =>
      if p.alignedIn space then none
      else some
        { stage := .static
          trackId := trackId
          patchId := some p.pid
          noteId := some p.noteId
          channel := p.pinChannel?
          reason := .staticTransportFailed (.discarded "unaligned") }
  if !staticIssues.isEmpty then
    .failed staticIssues
  else
    match resolvePins trackId patches extras with
    | .error issue => .failed [issue]
    | .ok resolved =>
        match loweredPins caps notes resolved legacyChecked with
        | .error err =>
            let pinIssue : CheckIssue :=
              { stage := .pin, trackId := trackId, reason := err }
            let idIssues := adjudicate digest trackId notes voicebankDigest phonologyDigest patches extras
            .failed (pinIssue :: idIssues)
        | .ok pins =>
            let modelIssues :=
              probe.modelErrors.map fun msg =>
                { stage := .model, trackId := trackId, reason := .modelProbeFailed msg }
            let idIssues := adjudicate digest trackId notes voicebankDigest phonologyDigest patches extras
            let all := modelIssues ++ idIssues
            if all.isEmpty then .passed pins else .failed all


/-- 所有输入上，新入口与迁移前编排逐值相等（包括条目顺序和失败优先级）。 -/
theorem checkedProbe_eq_reference (digest : PinBase → String) (caps : RuntimeCapabilities)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (patches : List SvsPatch) (legacyChecked : LoweredPins) (probe : ProbeInput)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {}) :
    checkedProbe digest caps trackId notes vb ph patches legacyChecked probe space extras =
      checkedProbeReference digest caps trackId notes vb ph patches legacyChecked probe space extras := by
  unfold checkedProbe checkedProbeReference checkedProbeStages Generic.runCheckPipeline
  dsimp only
  split
  · rfl
  · cases hr : resolvePins trackId patches extras with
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
    (vb ph : Option String) (patches : List SvsPatch) (legacyChecked : LoweredPins)
    (probe : ProbeInput) (pins : LoweredPins)
    (space : Space ElemId := { ids := [], seen := [], version := 0, baseVersion := 0, log := [] })
    (extras : SvsExtras := {}) :
    let stages := checkedProbeStages digest caps trackId notes vb ph patches legacyChecked probe space extras
    checkedProbe digest caps trackId notes vb ph patches legacyChecked probe space extras = .passed pins ↔
      stages.staticIssues () = [] ∧ ∃ resolved,
        stages.resolve () = .ok resolved ∧ stages.lower resolved = .ok pins ∧
        stages.modelIssues pins = [] ∧ stages.identityIssues () = [] := by
  dsimp only
  rw [← Generic.pipeline_passed_iff]
  unfold checkedProbe
  cases Generic.runCheckPipeline
    (checkedProbeStages digest caps trackId notes vb ph patches legacyChecked probe space extras) <;>
    simp [Generic.PipelineOutcome.fold]

def planRepatchAux {Ph : Type} (digest : PinBase → String) (trackId : TrackId)
    (notes : List PinNote) (voicebankDigest phonologyDigest : Option String)
    (notePhonemes : NotePhonemes Ph) (discards : List String) (attaches : List SvsPatch)
    (results : List RepatchItemResult) (extras : SvsExtras := {}) :
    List (SvsPatch × String) → RepatchPlan
  | [] =>
      { discards := discards.reverse
        attaches := attaches.reverse
        results := results.reverse }
  | (patch, newId) :: rest =>
      match planRepatchOne digest trackId notes voicebankDigest phonologyDigest
          notePhonemes patch newId extras with
      | .ok (replacement, redirected) =>
          let res : RepatchItemResult :=
            { patchId := patch.pid, status := .repatched redirected }
          planRepatchAux digest trackId notes voicebankDigest phonologyDigest notePhonemes
            (patch.pid :: discards) (replacement :: attaches) (res :: results) extras rest
      | .error reason =>
          let res : RepatchItemResult :=
            { patchId := patch.pid, status := .degraded reason }
          planRepatchAux digest trackId notes voicebankDigest phonologyDigest notePhonemes
            discards attaches (res :: results) extras rest

theorem planRepatchAux_eq_generic {Ph : Type} (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (np : NotePhonemes Ph) (targets : List (SvsPatch × String))
    (discards : List String) (attaches : List SvsPatch) (results : List RepatchItemResult)
    (extras : SvsExtras := {}) :
    let batch := Generic.planReplacementsAux (repatchPolicy digest trackId notes vb ph np extras)
      discards attaches results targets
    planRepatchAux digest trackId notes vb ph np discards attaches results extras targets =
      ⟨batch.discards, batch.attaches, batch.reports⟩ := by
  induction targets generalizing discards attaches results with
  | nil => rfl
  | cons target rest ih =>
      rcases target with ⟨patch, newId⟩
      cases he : planRepatchOne digest trackId notes vb ph np patch newId extras with
      | error err =>
          simpa [planRepatchAux, Generic.planReplacementsAux, repatchPolicy, he] using
            ih discards attaches (⟨patch.pid, .degraded err⟩ :: results)
      | ok candidate =>
          rcases candidate with ⟨replacement, redirected⟩
          simpa [planRepatchAux, Generic.planReplacementsAux, repatchPolicy, he] using
            ih (patch.pid :: discards) (replacement :: attaches)
              (⟨patch.pid, .repatched redirected⟩ :: results)

theorem planRepatch_eq_reference {Ph : Type} (digest : PinBase → String)
    (trackId : TrackId) (notes : List PinNote) (vb ph : Option String)
    (np : NotePhonemes Ph) (targets : List (SvsPatch × String)) (extras : SvsExtras := {}) :
    planRepatch digest trackId notes vb ph np targets extras =
      planRepatchAux digest trackId notes vb ph np [] [] [] extras targets := by
  exact (planRepatchAux_eq_generic digest trackId notes vb ph np targets [] [] [] extras).symm

end NeumeCore.PinLifecycle
