import NeumeCore.Generic.CheckPipeline

set_option autoImplicit false

namespace NeumeCore.Generic

theorem pipeline_static_veto {R V I E : Type} (p : CheckPipeline R V I E)
    (h : p.staticIssues () ≠ []) :
    runCheckPipeline p = .failed (p.staticIssues ()) := by
  cases hs : p.staticIssues () with
  | nil => exact False.elim (h hs)
  | cons _ _ => simp [runCheckPipeline, hs]

theorem pipeline_resolve_veto {R V I E : Type} (p : CheckPipeline R V I E)
    (hs : p.staticIssues () = []) (issue : I) (hr : p.resolve () = .error issue) :
    runCheckPipeline p = .failed [issue] := by
  simp [runCheckPipeline, hs, hr]

theorem pipeline_lower_failure_collects_identity {R V I E : Type}
    (p : CheckPipeline R V I E) (resolved : R) (err : E)
    (hs : p.staticIssues () = []) (hr : p.resolve () = .ok resolved)
    (hl : p.lower resolved = .error err) :
    runCheckPipeline p = .failed (p.lowerIssue err :: p.identityIssues ()) := by
  simp [runCheckPipeline, hs, hr, hl]

theorem pipeline_passed_iff {R V I E : Type} (p : CheckPipeline R V I E) (value : V) :
    runCheckPipeline p = .passed value ↔
      p.staticIssues () = [] ∧ ∃ resolved,
        p.resolve () = .ok resolved ∧ p.lower resolved = .ok value ∧
        p.modelIssues value = [] ∧ p.identityIssues () = [] := by
  cases hs : p.staticIssues () with
  | cons hd tl => simp [runCheckPipeline, hs]
  | nil =>
      cases hr : p.resolve () with
      | error issue => simp [runCheckPipeline, hs, hr]
      | ok resolved =>
          cases hl : p.lower resolved with
          | error err => simp [runCheckPipeline, hs, hr, hl]
          | ok result =>
              by_cases hc : p.modelIssues result ++ p.identityIssues () = []
              · have parts := List.append_eq_nil_iff.mp hc
                simp [runCheckPipeline, hs, hr, hl, parts.1, parts.2]
                intro heq
                subst result
                exact parts.1
              · have hn : (p.modelIssues result ++ p.identityIssues ()).isEmpty = false := by
                  cases hm : p.modelIssues result ++ p.identityIssues () with
                  | nil => exact False.elim (hc hm)
                  | cons _ _ => rfl
                simp [runCheckPipeline, hs, hr, hl, hn]
                intro heq
                subst result
                intro hm hi
                exact hc (by rw [hm, hi]; rfl)

/-- 成功降低后，报告保留现场/身份检查的全部条目及顺序。 -/
theorem pipeline_final_issues {R V I E : Type} (p : CheckPipeline R V I E)
    (resolved : R) (value : V) (hs : p.staticIssues () = [])
    (hr : p.resolve () = .ok resolved) (hl : p.lower resolved = .ok value)
    (hn : p.modelIssues value ++ p.identityIssues () ≠ []) :
    runCheckPipeline p = .failed (p.modelIssues value ++ p.identityIssues ()) := by
  cases hi : p.modelIssues value ++ p.identityIssues () with
  | nil => exact False.elim (hn hi)
  | cons _ _ => simp [runCheckPipeline, hs, hr, hl, hi]

end NeumeCore.Generic
