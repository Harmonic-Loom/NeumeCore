import NeumeCore.Generic.CascadeGraph

set_option autoImplicit false
namespace NeumeCore.Generic

theorem cascadeGraph_first {P E : Type} (c : Cascade P E) :
    evaluate cascadeGraph (fun _ => c) cascadeCompute ⟨0, by decide⟩ =
      (c.first ()).map c.prepare := by
  rw [evaluate.eq_def]
  simp [cascadeCompute]

theorem runCascadeGraph_eq_cascade {P E : Type} (c : Cascade P E) :
    runCascadeGraph c = runCascade c := by
  unfold runCascadeGraph
  rw [evaluate.eq_def]
  change c.complete (evaluate cascadeGraph (fun _ => c) cascadeCompute ⟨0, by decide⟩) = _
  rw [cascadeGraph_first, runCascade]

end NeumeCore.Generic
