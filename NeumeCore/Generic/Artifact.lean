/-!
# 候选产物与已验证产物

计算节点先产生候选产物（附带问题列表）；只有通过验证门禁的候选才能提升为
已验证产物，供下游节点消费或写入已验证缓存。运行时数据不内嵌证明字段，
合法性由 `verify` 的返回结果及外部定理表达。
-/
set_option autoImplicit false

namespace NeumeCore.Generic

/-- 刚计算出的候选值；`issues` 非空表示存在冲突或校验失败。 -/
structure Candidate (Value Issue : Type) where
  value : Value
  issues : List Issue
  deriving Repr, DecidableEq

/-- 已通过验证门禁的产物。 -/
structure Verified (Value : Type) where
  value : Value
  deriving Repr, DecidableEq

namespace Candidate

variable {Value Issue : Type}

/-- 候选不带任何问题时才算干净。 -/
def Clean (c : Candidate Value Issue) : Prop := c.issues = []

/-- 验证门禁：检查器可基于值追加问题；候选自身与检查结果全部为空才允许提升。 -/
def verify (check : Value → List Issue) (c : Candidate Value Issue) :
    Except (List Issue) (Verified Value) :=
  match c.issues ++ check c.value with
  | [] => .ok ⟨c.value⟩
  | issues => .error issues

/-- 不追加额外检查的提升：仅要求候选自身无问题。 -/
def promote (c : Candidate Value Issue) : Except (List Issue) (Verified Value) :=
  verify (fun _ => []) c

theorem verify_ok_iff {check : Value → List Issue} {c : Candidate Value Issue}
    {v : Verified Value} :
    verify check c = .ok v ↔ c.issues = [] ∧ check c.value = [] ∧ v.value = c.value := by
  unfold verify
  cases h : c.issues ++ check c.value with
  | nil =>
      have hnil := List.append_eq_nil_iff.mp h
      simp only [Except.ok.injEq]
      constructor
      · intro hv
        exact ⟨hnil.1, hnil.2, (Verified.mk.inj hv).symm⟩
      · rintro ⟨-, -, hv⟩
        exact congrArg Verified.mk hv.symm
  | cons iss rest =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, -⟩
      have he := List.append_eq_nil_iff.mpr ⟨h1, h2⟩
      rw [h] at he
      contradiction

theorem verify_error_iff {check : Value → List Issue} {c : Candidate Value Issue}
    {issues : List Issue} :
    verify check c = .error issues ↔ c.issues ++ check c.value = issues ∧ issues ≠ [] := by
  unfold verify
  cases h : c.issues ++ check c.value with
  | nil =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨he, heq⟩
      exact heq he.symm
  | cons iss rest =>
      simp only [Except.error.injEq]
      constructor
      · intro he
        refine ⟨he, fun heq => ?_⟩
        rw [heq] at he
        rw [he] at h
        contradiction
      · rintro ⟨rfl, -⟩
        rfl

/-- 带问题的候选绝不会被提升为已验证产物。 -/
theorem promote_error_of_issues {c : Candidate Value Issue} (h : c.issues ≠ []) :
    c.promote = .error c.issues := by
  unfold promote verify
  rw [List.append_nil]
  cases hc : c.issues with
  | nil => exact absurd hc h
  | cons _ _ => rfl

end Candidate
end NeumeCore.Generic
