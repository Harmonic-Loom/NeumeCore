import NeumeCore.Generic.PinBinding

set_option autoImplicit false

namespace NeumeCore.Generic.PinBinding

variable {Target Payload Position Support Context Key : Type} [DecidableEq Position]
  {Failure : Type} (adapter : Adapter Target Payload Position Support Context Key Failure)
  (pin : Binding Target Payload Position Support) (current : Context)

theorem cache_independent [DecidableEq Key] (old fresh : Key) :
    (review adapter pin old current).decision = (review adapter pin fresh current).decision := rfl

theorem ambiguity_preserved (first second : Position) (rest : List Position)
    (aligned : adapter.align current pin.target pin.position = first :: second :: rest) :
    decideBinding adapter pin current = .ambiguous first second rest := by
  simp [decideBinding, inspectBinding, aligned, Evidence.decision]

omit [DecidableEq Position] in
theorem rejection_preserved (position : Position) (reason : Failure)
    (aligned : adapter.align current pin.target pin.position = [position])
    (accepted : adapter.accepts pin.support (adapter.project current pin.target pin.payload position) = true)
    (failed : adapter.applicable current pin.target pin.payload position = .error reason) :
    inspectBinding adapter pin current = .rejected position reason := by
  simp [inspectBinding, Generic.PinBinding.inspectAligned, aligned, accepted, failed]

omit [DecidableEq Position] in
theorem scope_preserves_evidence {Conflict : Type}
    (pins : List (Binding Target Payload Position Support))
    (joint : Context → List (Target × Payload × Position) → Except Conflict Unit) :
    (inspectScope adapter current pins joint).evidence =
      pins.map (fun item => inspectBinding adapter item current) := by
  unfold inspectScope
  dsimp only
  split
  · rfl
  · split <;> rfl

end NeumeCore.Generic.PinBinding
