import NeumeCore.Generic.Protocol

set_option autoImplicit false

namespace NeumeCore.Generic

theorem executeAll_refines {Abstract Action State Error : Type}
    {spec : TransitionSpec Abstract Action} (impl : Implementation spec State Error)
    (actions : List Action) (s last : State)
    (h : executeAll impl s actions = .ok last) :
    Trace spec (impl.abstractState s) actions (impl.abstractState last) := by
  induction actions generalizing s with
  | nil =>
      simp [executeAll] at h
      subst last
      exact .nil _
  | cons a rest ih =>
      cases he : impl.execute s a with
      | error e => simp [executeAll, he] at h
      | ok next =>
          simp [executeAll, he] at h
          exact .cons (impl.refines s a next he) (ih next h)

/-- 操作与输出能力组合时，结果同时满足公共状态变化关系和公共观测关系。 -/
theorem execute_observe_refines {Abstract Action State Error Output ObserveError : Type}
    {spec : TransitionSpec Abstract Action} (impl : Implementation spec State Error)
    {observation : ObservationSpec Abstract Output}
    (observer : Observer observation impl.abstractState ObserveError)
    (s next : State) (action : Action) (output : Output)
    (hs : impl.execute s action = .ok next) (ho : observer.observe next = .ok output) :
    spec.allowed (impl.abstractState s) action (impl.abstractState next) ∧
      observation.allowed (impl.abstractState next) output :=
  ⟨impl.refines s action next hs, observer.refines next output ho⟩

/-- 同一事实投影意味着同一公共适用性，不只是相同的实现返回值。 -/
theorem applicability_of_same_facts {State Intent Facts : Type}
    {spec : ApplicabilitySpec State Intent} (view : DependencyView spec Facts)
    (s t : State) (i : Intent) (h : view.project s i = view.project t i) :
    spec.applicable s i ↔ spec.applicable t i := by
  rw [← view.correct s i, ← view.correct t i, h]

/-- 编辑不改变相关事实时，已绑定意图的检查结果完全不变。 -/
theorem check_of_same_facts {State Intent Facts : Type} [DecidableEq Facts]
    {spec : ApplicabilitySpec State Intent} (view : DependencyView spec Facts)
    (s t : State) (bound : BoundIntent Intent Facts)
    (h : view.project s bound.intent = view.project t bound.intent) :
    check view s bound = check view t bound := by
  simp only [check, h]

theorem check_accepted_iff {State Intent Facts : Type} [DecidableEq Facts]
    {spec : ApplicabilitySpec State Intent} (view : DependencyView spec Facts)
    (s : State) (bound : BoundIntent Intent Facts) :
    check view s bound = .accepted ↔
      view.project s bound.intent = bound.base ∧ spec.applicable s bound.intent := by
  simp only [check]
  split
  · rename_i heq
    simp [heq, ← view.correct s bound.intent]
  · rename_i hne
    simp [hne]

/-- 重新绑定只更新身份底料，不会把本来不适用的意图变成适用。 -/
theorem bind_accepted_iff {State Intent Facts : Type} [DecidableEq Facts]
    {spec : ApplicabilitySpec State Intent} (view : DependencyView spec Facts)
    (s : State) (i : Intent) :
    check view s (bind view s i) = .accepted ↔ spec.applicable s i := by
  rw [check_accepted_iff]
  simp [bind]

end NeumeCore.Generic
