import NeumeCore.Generic.DependencyGraph

set_option autoImplicit false

namespace NeumeCore.Generic

theorem affected_sound (g : DependencyGraph) (changed : Fin g.size → Bool)
    (node : Fin g.size) (h : affected g changed node = true) : Affected g changed node := by
  rw [affected] at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with direct | ⟨parent, _, hp⟩
  · exact .direct node direct
  · exact .downstream node parent.val parent.property
      (affected_sound g changed parent.val hp)
termination_by node.val
decreasing_by exact g.earlier node parent.val parent.property

theorem affected_complete (g : DependencyGraph) (changed : Fin g.size → Bool)
    (node : Fin g.size) (h : Affected g changed node) : affected g changed node = true := by
  induction h with
  | direct n hd =>
      rw [affected]
      simp only [hd, Bool.true_or]
  | downstream n parent hm _ ih =>
      rw [affected]
      simp only [Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      exact ⟨⟨parent, hm⟩, by simp, ih⟩

/-- 可执行传播不漏报也不多报图上的可达节点；不声称图描述了全部物理依赖。 -/
theorem affected_iff (g : DependencyGraph) (changed : Fin g.size → Bool)
    (node : Fin g.size) : affected g changed node = true ↔ Affected g changed node :=
  ⟨affected_sound g changed node, affected_complete g changed node⟩

theorem affected_monotone (g : DependencyGraph) (before after : Fin g.size → Bool)
    (h : ∀ n, before n = true → after n = true) (node : Fin g.size)
    (hn : affected g before node = true) : affected g after node = true := by
  apply (affected_iff g after node).mpr
  have ha := (affected_iff g before node).mp hn
  clear hn
  induction ha with
  | direct n hc => exact .direct n (h n hc)
  | downstream n p hm _ ih => exact .downstream n p hm ih

theorem affected_empty (g : DependencyGraph) (node : Fin g.size) :
    affected g (fun _ => false) node = false := by
  cases he : affected g (fun _ => false) node with
  | false => rfl
  | true =>
      have ha := (affected_iff g (fun _ => false) node).mp he
      clear he
      suffices False by contradiction
      induction ha with
      | direct _ hc => contradiction
      | downstream _ _ _ _ ih => exact ih

/-- 未被传播标记的节点可复用旧结果。
前提明确要求未标记的外部输入相同，节点计算函数也保持不变；
隐藏依赖或更换计算函数不在本定理保证范围内。 -/
theorem evaluate_unaffected {Input Value : Type} (g : DependencyGraph)
    (before after : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value)
    (changed : Fin g.size → Bool)
    (inputs_same : ∀ n, changed n = false → before n = after n)
    (node : Fin g.size) (h : affected g changed node = false) :
    evaluate g before compute node = evaluate g after compute node := by
  have hnot : ¬ Affected g changed node := by
    intro ha
    have ht := affected_complete g changed node ha
    rw [h] at ht
    contradiction
  have own : changed node = false :=
    Bool.eq_false_iff.mpr (fun hc => hnot (.direct node hc))
  rw [evaluate, evaluate, inputs_same node own]
  congr 1
  apply List.map_congr_left
  intro parent _
  have hp : affected g changed parent.val = false :=
    Bool.eq_false_iff.mpr (fun ht => hnot (.downstream node parent.val parent.property
      (affected_sound g changed parent.val ht)))
  exact evaluate_unaffected g before after compute changed inputs_same parent.val
    hp
termination_by node.val
decreasing_by exact g.earlier node parent.val parent.property

end NeumeCore.Generic
