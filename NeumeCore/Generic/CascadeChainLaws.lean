import NeumeCore.Generic.CascadeChain

/-! 级联链的首步失败、次步失败截断、全成功归约及与两阶段 `Cascade` 的桥接。 -/

set_option autoImplicit false

namespace NeumeCore.Generic

variable {Packet Error : Type}

theorem runChain_nil (initial : Packet) :
    runChain initial ([] : List (ChainStage Packet Error)) = .ok initial := by
  rfl

theorem runChain_first_error (initial : Packet) (s : ChainStage Packet Error)
    (err : Error) (h : s.run none = .error err) :
    runChain initial [s] = .error err := by
  simp [runChain, runChainFrom, h]

theorem runChain_second_error_stops (initial : Packet)
    (s₁ s₂ : ChainStage Packet Error) (raw₁ : Packet) (err : Error)
    (tail : List (ChainStage Packet Error))
    (h₁ : s₁.run none = .ok raw₁)
    (h₂ : s₂.run (some (s₁.mergeStage (s₁.onSuccess none raw₁))) = .error err) :
    runChain initial (s₁ :: s₂ :: tail) =
      .ok (s₂.mergeStage (s₂.onFailure (some (s₁.mergeStage (s₁.onSuccess none raw₁))) err)) := by
  simp [runChain, runChainFrom, h₁, h₂]

theorem runChain_failure_suffix_irrelevant (initial : Packet) (prev : Packet)
    (s : ChainStage Packet Error) (err : Error)
    (tail tail' : List (ChainStage Packet Error))
    (h : s.run (some prev) = .error err) :
    runChainFrom initial (some prev) (s :: tail) =
      runChainFrom initial (some prev) (s :: tail') := by
  simp [runChainFrom, h]

theorem runChain_all_success_two (initial : Packet)
    (s₁ s₂ : ChainStage Packet Error) (raw₁ raw₂ : Packet)
    (h₁ : s₁.run none = .ok raw₁)
    (h₂ : s₂.run (some (s₁.mergeStage (s₁.onSuccess none raw₁))) = .ok raw₂) :
    runChain initial [s₁, s₂] =
      .ok (s₂.mergeStage (s₂.onSuccess (some (s₁.mergeStage (s₁.onSuccess none raw₁))) raw₂)) := by
  simp [runChain, runChainFrom, h₁, h₂]

theorem runChain_all_success_three (initial : Packet)
    (s₁ s₂ s₃ : ChainStage Packet Error) (raw₁ raw₂ raw₃ : Packet)
    (h₁ : s₁.run none = .ok raw₁)
    (h₂ : s₂.run (some (s₁.mergeStage (s₁.onSuccess none raw₁))) = .ok raw₂)
    (h₃ : s₃.run (some (s₂.mergeStage
        (s₂.onSuccess (some (s₁.mergeStage (s₁.onSuccess none raw₁))) raw₂))) = .ok raw₃) :
    runChain initial [s₁, s₂, s₃] =
      .ok (s₃.mergeStage (s₃.onSuccess (some (s₂.mergeStage
        (s₂.onSuccess (some (s₁.mergeStage (s₁.onSuccess none raw₁))) raw₂))) raw₃)) := by
  simp [runChain, runChainFrom, h₁, h₂, h₃]

/-- 首阶段对应 `c.first` 与 `c.prepare` 后，次阶段成功分支与 `Cascade.complete` 一致。 -/
theorem runChain_bridge_cascade_second_ok
    (initial : Packet) (c : Cascade Packet Error)
    (s₁ s₂ : ChainStage Packet Error) (raw₁ raw₂ prepared : Packet)
    (h₁ : s₁.run none = c.first ())
    (hfirst : c.first () = .ok raw₁)
    (hprep : s₁.mergeStage (s₁.onSuccess none raw₁) = prepared)
    (hsecond : s₂.run (some prepared) = c.second prepared)
    (hsecondOk : c.second prepared = .ok raw₂)
    (hok : s₂.mergeStage (s₂.onSuccess (some prepared) raw₂) =
      c.finish (c.accept prepared raw₂)) :
    runChain initial [s₁, s₂] = Cascade.complete c (.ok prepared) := by
  have hs₂ : s₂.run (some prepared) = .ok raw₂ := hsecond.trans hsecondOk
  simp [runChain, runChainFrom, h₁, hfirst, hprep, hs₂, Cascade.complete, hsecondOk, hok]

/-- 首阶段对应 `c.first` 与 `c.prepare` 后，次阶段失败恢复分支与 `Cascade.complete` 一致。 -/
theorem runChain_bridge_cascade_second_error
    (initial : Packet) (c : Cascade Packet Error)
    (s₁ s₂ : ChainStage Packet Error) (raw₁ prepared : Packet) (err : Error)
    (h₁ : s₁.run none = c.first ())
    (hfirst : c.first () = .ok raw₁)
    (hprep : s₁.mergeStage (s₁.onSuccess none raw₁) = prepared)
    (hsecond : s₂.run (some prepared) = c.second prepared)
    (hsecondErr : c.second prepared = .error err)
    (herr : s₂.mergeStage (s₂.onFailure (some prepared) err) =
      c.finish (c.recover prepared err)) :
    runChain initial [s₁, s₂] = Cascade.complete c (.ok prepared) := by
  have hs₂ : s₂.run (some prepared) = .error err := hsecond.trans hsecondErr
  simp [runChain, runChainFrom, h₁, hfirst, hprep, hs₂, Cascade.complete, hsecondErr, herr]

theorem runChain_bridge_cascade_first_error
    (initial : Packet) (c : Cascade Packet Error)
    (s₁ s₂ : ChainStage Packet Error) (err : Error)
    (h₁ : s₁.run none = c.first ()) (hfirst : c.first () = .error err) :
    runChain initial [s₁, s₂] = Cascade.complete c (.error err) := by
  simp [runChain, runChainFrom, h₁, hfirst, Cascade.complete]

end NeumeCore.Generic
