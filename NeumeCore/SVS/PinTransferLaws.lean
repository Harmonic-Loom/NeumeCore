import NeumeCore.SVS.PinTransfer
import NeumeCore.SVS.PinLifecycleLaws

set_option autoImplicit false

namespace NeumeCore.PinTransfer

open PinLifecycle

theorem zero_exact (reference observed : Coord) :
    accepts 0 reference observed = true ↔ reference = observed := by
  simp only [accepts, decide_eq_true_eq, Rat.add_zero]
  exact ⟨fun bounds => Rat.le_antisymm bounds.1 bounds.2, fun same => by
    subst observed; exact ⟨Rat.le_refl, Rat.le_refl⟩⟩

theorem remember_history {session tagged : Session} {address : Address} {name text : String}
    (saved : remember session address name text = .ok tagged) : tagged.history = session.history := by
  simp only [remember, bind, Except.bind, pure, Except.pure] at saved
  split at saved <;> simp_all [throw]
  all_goals repeat first | split at saved | contradiction | cases saved; rfl

theorem transplant_undo {digest : PinBase → String} {session result : Session} {request : Request}
    {sem : Nat → SvsWorkspace} (valid : History.Valid replay sem session.history)
    (window : 2 ≤ session.history.maxEdges) (tip : session.history.cursor = session.history.seq)
    {probe : Probe} (done : transplant digest session request probe = .ok result) :
    result.history.seq = session.history.seq + 1 ∧ result.history.cursor = session.history.seq + 1 ∧
    ∃ restored, History.undo replay result.history = .ok restored ∧
      restored.present = session.history.present := by
  unfold transplant at done
  simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at done
  cases planned : prepare digest session request probe with
  | error reason => simp [planned] at done
  | ok plan =>
    rw [planned] at done
    cases committed : History.run replay session.history plan.command (some request.cursor)
        (some "pin_transfer") with
    | error reason => simp [committed] at done
    | ok next =>
      simp [committed] at done
      subst result
      exact Generic.run_single_edge_and_undo_restores replay PinLifecycle.svsCommand_replayConsistent
        valid window tip _ _ _ committed

theorem merge_membership {Value : Type} {source target result : List Value}
    {key : Value → Int} {measure : Value → Coord} {tolerance : Coord}
    (merged : compose (.merge tolerance) source target key measure = .ok result) (value : Value) :
    value ∈ result ↔ value ∈ target ∨
      value ∈ source ∧ target.find? (fun item => key item == key value) = none := by
  simp only [compose, bind, Except.bind, pure, Except.pure] at merged
  split at merged <;> simp_all [throw]
  split at merged <;> simp_all
  subst result
  simp [List.mem_mergeSort]

theorem annotate_preserves_edit {session updated : Session} {subject : NodeId}
    {annotation : Editing.Annotation NodeId} (saved : annotate session subject annotation = .ok updated) :
    updated.history = session.history ∧ updated.archive = session.archive ∧
    updated.origins = session.origins ∧ updated.tags = session.tags := by
  cases observed : revisit session subject with
  | error reason => simp [annotate, observed, bind, Except.bind] at saved
  | ok snapshot =>
    simp [annotate, observed, bind, Except.bind, pure, Except.pure] at saved
    subst updated
    exact ⟨rfl, rfl, rfl, rfl⟩

end NeumeCore.PinTransfer
