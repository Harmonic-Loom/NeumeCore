import NeumeCore.Generic.Anchor

set_option autoImplicit false

namespace NeumeCore.Generic.Anchor

variable {Position Support Failure : Type}

@[simp] theorem Condition.evidence_allOf
    (first : Condition Position Support Failure)
    (rest : List (Condition Position Support Failure)) :
    (Condition.allOf first rest).evidence =
      first.evidence ++ rest.flatMap Condition.evidence := by
  simp [Condition.evidence]

@[simp] theorem Condition.evidence_anyOf
    (first : Condition Position Support Failure)
    (rest : List (Condition Position Support Failure)) :
    (Condition.anyOf first rest).evidence =
      first.evidence ++ rest.flatMap Condition.evidence := by
  simp [Condition.evidence]

theorem Guarded.summary_of_blocked [DecidableEq Position]
    (guarded : Guarded Position Support Failure)
    (blocked : ∀ original position, guarded.gate.summary ≠ .matched original position) :
    guarded.summary = guarded.gate.summary := by
  unfold Guarded.summary
  split
  · rename_i original position matched
    exact absurd matched (blocked original position)
  · rfl

/-- 强制门禁失败时，替代条件不能把意图变成可执行。 -/
theorem Guarded.blocked_does_not_execute [DecidableEq Position]
    (guarded : Guarded Position Support Failure)
    (blocked : ∀ original position, guarded.gate.summary ≠ .matched original position) :
    guarded.executes = false := by
  simp only [Guarded.executes, Guarded.summary_of_blocked guarded blocked]

/-- 选择枝的证据仍完整保留；门禁失败不会在收集证据时提前停止。 -/
theorem Guarded.evidence_with_choice
    (guarded : Guarded Position Support Failure)
    (choice : Condition Position Support Failure)
    (hasChoice : guarded.choice = some choice) :
    guarded.evidence = guarded.gate.evidence ++ choice.evidence := by
  simp [Guarded.evidence, hasChoice]

/-- 任意解析失败都不产生领域证据，因而不能被 AnyOf/AllOf 当成可组合结果。 -/
theorem bind_error_not_evidence {Capture Context Outcome : Type}
    (registry : List (Interpreter Capture Context Outcome))
    (saved : Description Capture) (error : Error)
    (failed : bind registry saved = .error error) :
    ∀ evidence, bind registry saved ≠ .ok evidence := by
  intro evidence
  rw [failed]
  intro same
  cases same

end NeumeCore.Generic.Anchor
