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

theorem upstream_iff_downstream (graph : DependencyGraph) (source target : Fin graph.size) :
    source ∈ upstream graph target ↔ target ∈ downstream graph source := by
  simp [upstream, downstream]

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

/-- 单遍拓扑求值结束后，数组长度等于节点总数。 -/
theorem evaluateAll_go_size {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value)
    (k : Nat) (acc : Array Value) (hsize : acc.size = k) (hk : k ≤ g.size) :
    (evaluateAll.go g inputs compute k acc hsize hk).size = g.size := by
  rw [evaluateAll.go]
  split
  · next h =>
      exact evaluateAll_go_size g inputs compute (k + 1) (acc.push _) (by simp [hsize]) (by omega)
  · next h => omega
termination_by g.size - k
decreasing_by omega

/-- 后续追加不会改写已计算的前缀。 -/
theorem evaluateAll_go_prefix {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value)
    (k : Nat) (acc : Array Value) (hsize : acc.size = k) (hk : k ≤ g.size)
    (i : Nat) (hi : i < k) :
    (evaluateAll.go g inputs compute k acc hsize hk)[i]'(by
      rw [evaluateAll_go_size]; omega) = acc[i]'(by omega) := by
  unfold evaluateAll.go
  split
  · next h =>
      rw [evaluateAll_go_prefix g inputs compute (k + 1) (acc.push _) (by simp [hsize])
        (by omega) i (by omega)]
      rw [Array.getElem_push_lt (by omega)]
  · next h => rfl
termination_by g.size - k
decreasing_by omega

/-- 单遍拓扑求值在任意已计算前缀上与参考语义一致。 -/
theorem evaluateAll_go_get {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value)
    (k : Nat) (acc : Array Value) (hsize : acc.size = k) (hk : k ≤ g.size)
    (hinv : ∀ (i : Nat) (hi : i < k),
      acc[i]'(by omega) = evaluate g inputs compute ⟨i, by omega⟩)
    (node : Fin g.size) (hkn : k ≤ node.val) :
    (evaluateAll.go g inputs compute k acc hsize hk)[node.val]'(by
      rw [evaluateAll_go_size]; exact node.isLt) = evaluate g inputs compute node := by
  unfold evaluateAll.go
  split
  · next h =>
      let val := compute ⟨k, h⟩ (inputs ⟨k, h⟩)
        ((g.parents ⟨k, h⟩).attach.map fun parent =>
          acc[parent.val.val]'(by
            have hlt := g.earlier ⟨k, h⟩ parent.val parent.property
            change parent.val.val < k at hlt
            omega))
      have hnext : ∀ (i : Nat) (hi : i < k + 1),
          (acc.push val)[i]'(by simp [hsize, hi]) =
            evaluate g inputs compute ⟨i, by omega⟩ := by
        intro i hi
        by_cases hik : i < k
        · rw [Array.getElem_push_lt (by omega)]
          exact hinv i hik
        · have heq : i = k := by omega
          subst heq
          simp only [Array.getElem_push, show ¬ i < acc.size by omega, ↓reduceDIte]
          rw [evaluate.eq_def]
          dsimp only [val]
          congr 1
          apply List.map_congr_left
          intro parent _
          have hp := g.earlier ⟨i, h⟩ parent.val parent.property
          have hlt : parent.val.val < i := by simpa using hp
          exact hinv parent.val.val hlt
      by_cases hkn' : k < node.val
      · exact evaluateAll_go_get g inputs compute (k + 1) (acc.push val) (by simp [hsize])
          (by omega) hnext node (by omega)
      · have hnk : node.val = k := by omega
        rw [evaluateAll_go_prefix g inputs compute (k + 1) (acc.push val) (by simp [hsize])
          (by omega) node.val (by omega)]
        have hnode : node = ⟨k, h⟩ := Fin.ext hnk
        simpa only [hnode] using hnext node.val (by omega)
  · next h => omega
termination_by g.size - k
decreasing_by omega

/-- 单遍拓扑求值与良基递归参考求值逐点等价；共享子图只求值一次。 -/
theorem evaluateAll_eq_evaluate {Input Value : Type} (g : DependencyGraph)
    (inputs : Fin g.size → Input)
    (compute : Fin g.size → Input → List Value → Value) (node : Fin g.size) :
    (evaluateAll g inputs compute)[node.val]'(by
      unfold evaluateAll
      rw [evaluateAll_go_size]
      exact node.isLt) = evaluate g inputs compute node := by
  unfold evaluateAll
  exact evaluateAll_go_get g inputs compute 0 #[] (by rfl) (by omega)
    (by intro i hi; omega) node (by omega)

end NeumeCore.Generic
