import NeumeCore.Generic.Repatch

set_option autoImplicit false

namespace NeumeCore.Generic

theorem plan_reports_aux {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (inputs : List I) (discards : List D) (attaches : List A) (reports : List R) :
    (planReplacementsAux p discards attaches reports inputs).reports =
      reports.reverse ++ inputs.map (replacementReport p) := by
  induction inputs generalizing discards attaches reports with
  | nil => simp [planReplacementsAux]
  | cons input rest ih =>
      cases h : p.attempt input <;>
        simp [planReplacementsAux, h, ih, replacementReport, List.append_assoc]

/-- 不短路且顺序不变：所有输入恰好产生一个报告。 -/
theorem plan_reports_eq_map {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (inputs : List I) :
    (planReplacements p inputs).reports = inputs.map (replacementReport p) := by
  simpa [planReplacements] using plan_reports_aux p inputs [] [] []

theorem plan_report_count {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (inputs : List I) : (planReplacements p inputs).reports.length = inputs.length := by
  rw [plan_reports_eq_map, List.length_map]

theorem plan_all_degraded_aux {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (inputs : List I) (discards : List D) (attaches : List A) (reports : List R)
    (h : ∀ input ∈ inputs, ∃ err, p.attempt input = .error err) :
    (planReplacementsAux p discards attaches reports inputs).discards = discards.reverse ∧
      (planReplacementsAux p discards attaches reports inputs).attaches = attaches.reverse := by
  induction inputs generalizing reports with
  | nil => exact ⟨rfl, rfl⟩
  | cons input rest ih =>
      obtain ⟨err, he⟩ := h input (by simp)
      simp only [planReplacementsAux, he]
      exact ih _ (fun item hi => h item (List.mem_cons_of_mem _ hi))

/-- 全部降级不产生破坏性编辑，但报告仍然保留。 -/
theorem plan_all_degraded_empty {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (inputs : List I) (h : ∀ input ∈ inputs, ∃ err, p.attempt input = .error err) :
    (planReplacements p inputs).discards = [] ∧ (planReplacements p inputs).attaches = [] :=
  plan_all_degraded_aux p inputs [] [] [] h

end NeumeCore.Generic
