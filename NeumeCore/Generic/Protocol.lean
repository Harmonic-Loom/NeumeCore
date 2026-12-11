/-!
# 公共行为契约

公共关系由协议使用方选定；实现提供抽象映射和成功执行的精化证明。
本层不依赖音符、时间轴、具体模型或工作区。失败允许发生；不宣称求解完备。
-/

set_option autoImplicit false

namespace NeumeCore.Generic

/-- 公共语义先于实现定义，允许一次行为有多个合法结果。 -/
structure TransitionSpec (Abstract Action : Type) where
  allowed : Abstract → Action → Abstract → Prop

/-- 实现的内部表示可以不同，但成功执行必须符合共同的状态变化关系。 -/
structure Implementation {Abstract Action : Type}
    (spec : TransitionSpec Abstract Action) (State Error : Type) where
  abstractState : State → Abstract
  execute : State → Action → Except Error State
  refines : ∀ s a next, execute s a = .ok next →
    spec.allowed (abstractState s) a (abstractState next)

/-- 多步公共语义：保留动作次序，不假定状态变化是确定的。 -/
inductive Trace {Abstract Action : Type} (spec : TransitionSpec Abstract Action) :
    Abstract → List Action → Abstract → Prop where
  | nil (s : Abstract) : Trace spec s [] s
  | cons {s middle last : Abstract} {a : Action} {rest : List Action} :
      spec.allowed s a middle → Trace spec middle rest last → Trace spec s (a :: rest) last

/-- 顺序执行；失败不返回一个伪装为成功的最终状态。事务提交由编辑层决定。 -/
def executeAll {Abstract Action State Error : Type}
    {spec : TransitionSpec Abstract Action} (impl : Implementation spec State Error)
    (s : State) : List Action → Except Error State
  | [] => .ok s
  | a :: rest =>
      match impl.execute s a with
      | .error e => .error e
      | .ok next => executeAll impl next rest

/-- 输出能力单独声明；并非每个可编辑状态都必须能够渲染。 -/
structure ObservationSpec (Abstract Output : Type) where
  allowed : Abstract → Output → Prop

structure Observer {Abstract Output State : Type}
    (spec : ObservationSpec Abstract Output) (abstractState : State → Abstract)
    (Error : Type) where
  observe : State → Except Error Output
  refines : ∀ s output, observe s = .ok output → spec.allowed (abstractState s) output

/-- 适用性语义由调用方独立给出，不能由某个实现私自弱化。 -/
structure ApplicabilitySpec (State Intent : Type) where
  applicable : State → Intent → Prop

/-- 有限事实投影及其判定器。实现必须证明判定器等价于外部适用性语义。 -/
structure DependencyView {State Intent : Type}
    (spec : ApplicabilitySpec State Intent) (Facts : Type) where
  project : State → Intent → Facts
  accepts : Facts → Intent → Bool
  correct : ∀ s i, accepts (project s i) i = true ↔ spec.applicable s i

/-- 编辑层保存的意图及其签署事实，不是本体状态。 -/
structure BoundIntent (Intent Facts : Type) where
  intent : Intent
  base : Facts
  deriving Repr, DecidableEq

inductive CheckResult where
  | accepted
  | baseChanged
  | inapplicable
  deriving Repr, DecidableEq

def bind {State Intent Facts : Type} {spec : ApplicabilitySpec State Intent}
    (view : DependencyView spec Facts) (s : State) (i : Intent) : BoundIntent Intent Facts :=
  ⟨i, view.project s i⟩

/-- 事实精确比较；摘要碰撞与运行时 probe 不在这个协议中被隐式假定为正确。 -/
def check {State Intent Facts : Type} [DecidableEq Facts]
    {spec : ApplicabilitySpec State Intent} (view : DependencyView spec Facts)
    (s : State) (bound : BoundIntent Intent Facts) : CheckResult :=
  if view.project s bound.intent = bound.base then
    if view.accepts (view.project s bound.intent) bound.intent then .accepted else .inapplicable
  else .baseChanged

/-- 通用格式世代替换门禁：世代只升不降，隔离世代禁止作为重签目标。 -/
structure GenerationPolicy (Schema : Type) where
  generation : Schema → Nat
  isolatedTarget : Schema → Bool := fun _ => false

/-- 禁止世代降级；隔离目标（如模型输出提取格式）拒绝直接替换。 -/
def GenerationPolicy.canReplace {Schema : Type} (p : GenerationPolicy Schema) (old new : Schema) : Bool :=
  !p.isolatedTarget new && decide (p.generation old ≤ p.generation new)

theorem GenerationPolicy.no_downgrade {Schema : Type} {p : GenerationPolicy Schema}
    {old new : Schema} (h : p.canReplace old new = true) : p.generation old ≤ p.generation new := by
  simp only [GenerationPolicy.canReplace, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem GenerationPolicy.rejects_isolated {Schema : Type} {p : GenerationPolicy Schema}
    {old new : Schema} (h : p.isolatedTarget new = true) : p.canReplace old new = false := by
  simp [GenerationPolicy.canReplace, h]

end NeumeCore.Generic
