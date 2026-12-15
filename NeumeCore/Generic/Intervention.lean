import NeumeCore.Generic.PinBinding

namespace NeumeCore.Generic.Intervention

open PinBinding

variable {Position Support Failure Result : Type}

def onMatch (evidence : Evidence Position Support Failure)
    (next : Position → Position → Result) : Except (Evidence Position Support Failure) Result :=
  match evidence with
  | .matched original current _ _ => .ok (next original current)
  | blocked => .error blocked

theorem success_requires_match (evidence : Evidence Position Support Failure)
    (next : Position → Position → Result) (result : Result)
    (success : onMatch evidence next = .ok result) :
    ∃ original current expected observed,
      evidence = .matched original current expected observed ∧ next original current = result := by
  cases evidence <;> simp only [onMatch, Except.ok.injEq, reduceCtorEq] at success <;> try contradiction
  exact ⟨_, _, _, _, rfl, success⟩

theorem blocked_preserves_evidence (evidence blocked : Evidence Position Support Failure)
    (next : Position → Position → Result) (failure : onMatch evidence next = .error blocked) :
    blocked = evidence := by
  cases evidence <;> simp_all [onMatch]

def realize {Intent : Type} (evidence : Evidence Position Support Failure) (intent : Intent)
    (interpret : Position → Position → Intent → Except Failure Result) :
    Except (Evidence Position Support Failure) Result :=
  match onMatch evidence (fun original current =>
    (interpret original current intent).mapError (fun reason =>
      Evidence.rejected (Support := Support) current reason)) with
  | .ok result => result
  | .error blocked => .error blocked

variable {Intent : Type}

theorem realize_blocked (evidence : Evidence Position Support Failure)
    (blocked : ∀ original current expected observed,
      evidence ≠ .matched original current expected observed)
    (intent : Intent) (interpret : Position → Position → Intent → Except Failure Result) :
    realize evidence intent interpret = .error evidence := by
  cases evidence with
  | matched original current expected observed =>
      exact False.elim (blocked original current expected observed rfl)
  | _ => rfl

theorem realize_success (original current : Position) (expected observed : Support)
    (intent : Intent) (interpret : Position → Position → Intent → Except Failure Result)
    (result : Result) (success : interpret original current intent = .ok result) :
    realize (.matched original current expected observed) intent interpret = .ok result := by
  simp only [realize, onMatch, success, Except.mapError]

theorem realize_rejected (original current : Position) (expected observed : Support)
    (intent : Intent) (interpret : Position → Position → Intent → Except Failure Result)
    (reason : Failure) (failure : interpret original current intent = .error reason) :
    realize (.matched original current expected observed) intent interpret =
      .error (.rejected current reason) := by
  simp only [realize, onMatch, failure, Except.mapError]

end NeumeCore.Generic.Intervention
