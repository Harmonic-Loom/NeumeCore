import NeumeCore.Generic.Protocol

/-!
# 无音符概念的有限资源发声主体示例

capacity / drive 只是可验证的离散资源约束，不是呼吸生理学模型，也不是声学模型。
同一公共语义由显式容量表示和“剩余量 + 已分配量”表示实现，检验表示独立性。
编辑层的 BoundIntent 不属于这里的本体状态。
-/

set_option autoImplicit false

namespace NeumeCore.Instances.BodyModel

open NeumeCore.Generic

structure Body where
  capacity : Nat
  drive : Nat
  deriving Repr, DecidableEq

/-- 请求分配资源；允许失败，不把“意图”误当成已实现的状态。 -/
abbrev Intent := Nat

/-- 独立公共关系：成功时保持容量、满足请求且不超额。 -/
def semantics : TransitionSpec Body Intent :=
  ⟨fun before request after =>
    request ≤ before.capacity ∧ after.capacity = before.capacity ∧ after.drive = request⟩

def applicability : ApplicabilitySpec Body Intent :=
  ⟨fun body request => request ≤ body.capacity⟩

def dependencies : DependencyView applicability Nat where
  project body _ := body.capacity
  accepts capacity request := decide (request ≤ capacity)
  correct _ _ := by simp [applicability]

inductive Failure where
  | insufficientCapacity
  deriving Repr, DecidableEq

structure ExplicitState where
  body : Body
  annotation : String := ""
  deriving Repr, DecidableEq

def explicitStep (s : ExplicitState) (request : Intent) : Except Failure ExplicitState :=
  if request ≤ s.body.capacity then
    .ok { s with body := { s.body with drive := request } }
  else .error .insufficientCapacity

def explicitImpl : Implementation semantics ExplicitState Failure where
  abstractState := ExplicitState.body
  execute := explicitStep
  refines s request next h := by
    unfold explicitStep at h
    split at h
    · rename_i hcap
      cases h
      exact ⟨hcap, rfl, rfl⟩
    · cases h

/-- 第二种内部表示：容量由两项之和解释，不保存显式总容量。 -/
structure AllocatedState where
  remaining : Nat
  active : Nat
  deriving Repr, DecidableEq

def decode (s : AllocatedState) : Body := ⟨s.remaining + s.active, s.active⟩

def allocatedStep (s : AllocatedState) (request : Intent) : Except Failure AllocatedState :=
  if request ≤ s.remaining + s.active then
    .ok ⟨s.remaining + s.active - request, request⟩
  else .error .insufficientCapacity

def allocatedImpl : Implementation semantics AllocatedState Failure where
  abstractState := decode
  execute := allocatedStep
  refines s request next h := by
    unfold allocatedStep at h
    split at h
    · rename_i hcap
      cases h
      refine ⟨hcap, ?_, rfl⟩
      simp only [decode]
      change request ≤ s.remaining + s.active at hcap
      exact Nat.sub_add_cancel hcap
    · cases h

/-- 输出能力只观察资源分配，不宣称生成声音或验证真实声学。 -/
def observation : ObservationSpec Body Nat := ⟨fun body output => output = body.drive⟩

def explicitObserver : Observer observation explicitImpl.abstractState Failure where
  observe s := .ok s.body.drive
  refines _ _ h := by cases h; rfl

def allocatedObserver : Observer observation allocatedImpl.abstractState Failure where
  observe s := .ok s.active
  refines _ _ h := by cases h; rfl

end NeumeCore.Instances.BodyModel
