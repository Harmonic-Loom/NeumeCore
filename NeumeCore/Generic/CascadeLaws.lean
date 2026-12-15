import NeumeCore.Generic.Cascade

set_option autoImplicit false
namespace NeumeCore.Generic

theorem cascade_first_failure {P E : Type} (c : Cascade P E) (err : E)
    (h : c.first () = .error err) : runCascade c = .error err := by
  simp [runCascade, Cascade.complete, h, Except.map]

theorem cascade_second_failure {P E : Type} (c : Cascade P E) (packet : P) (err : E)
    (hfirst : c.first () = .ok packet) (hsecond : c.second (c.prepare packet) = .error err) :
    runCascade c = .ok (c.finish (c.recover (c.prepare packet) err)) := by
  simp [runCascade, Cascade.complete, hfirst, hsecond, Except.map]

/-- 恢复与最终处理都保持某项成果时，级联失败后该成果仍保留。
保留能力是实例的证明义务，不是通用管线擅自假定的生理/计算独立性。 -/
theorem cascade_failure_preserves {P E A : Type} (c : Cascade P E)
    (observe : P → A) (packet : P) (err : E)
    (hfirst : c.first () = .ok packet) (hsecond : c.second (c.prepare packet) = .error err)
    (hrecover : observe (c.recover (c.prepare packet) err) = observe (c.prepare packet))
    (hfinish : ∀ p, observe (c.finish p) = observe p) :
    ∃ result, runCascade c = .ok result ∧ observe result = observe (c.prepare packet) := by
  exact ⟨_, cascade_second_failure c packet err hfirst hsecond, (hfinish _).trans hrecover⟩

end NeumeCore.Generic
