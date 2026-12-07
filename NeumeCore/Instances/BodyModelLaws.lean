import NeumeCore.Instances.BodyModel
import NeumeCore.Generic.ProtocolLaws

set_option autoImplicit false

namespace NeumeCore.Instances.BodyModel

open NeumeCore.Generic

/-- 从公共协议导出的性质，适用于所有精化该协议的表示，而非只有两个样例。 -/
theorem successful_result_within_capacity {State Error : Type}
    (impl : Implementation semantics State Error) (s next : State) (request : Intent)
    (h : impl.execute s request = .ok next) :
    (impl.abstractState next).drive ≤ (impl.abstractState next).capacity := by
  obtain ⟨hrequest, hcapacity, hdrive⟩ := impl.refines s request next h
  rw [hdrive, hcapacity]
  exact hrequest

/-- 同一公共状态和意图下，两个表示的单步结果（含失败）在抽象层一致。 -/
theorem representations_agree (s : ExplicitState) (t : AllocatedState) (request : Intent)
    (h : s.body = decode t) :
    (explicitStep s request).map ExplicitState.body =
      (allocatedStep t request).map decode := by
  unfold explicitStep allocatedStep
  have hc : s.body.capacity = t.remaining + t.active := congrArg Body.capacity h
  rw [hc]
  split
  · rename_i hcap
    simp only [Except.map, decode, hc, Nat.sub_add_cancel hcap]
  · rfl

/-- 当前 drive 改变要求重新产生观测，但不改变同容量下请求的适用性。 -/
theorem drive_edit_preserves_check (body : Body) (drive : Nat)
    (bound : BoundIntent Intent Nat) :
    check dependencies body bound = check dependencies { body with drive := drive } bound :=
  check_of_same_facts dependencies body { body with drive := drive } bound rfl

theorem explicit_sequence_refines (actions : List Intent) (s last : ExplicitState)
    (h : executeAll explicitImpl s actions = .ok last) :
    Trace semantics s.body actions last.body :=
  executeAll_refines explicitImpl actions s last h

theorem allocated_sequence_refines (actions : List Intent) (s last : AllocatedState)
    (h : executeAll allocatedImpl s actions = .ok last) :
    Trace semantics (decode s) actions (decode last) :=
  executeAll_refines allocatedImpl actions s last h

end NeumeCore.Instances.BodyModel
