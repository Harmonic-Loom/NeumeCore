import NeumeCore.Generic.CurveChannel

/-! 通道解析、桶隔离、输出冲突与重定向原错保留定理。 -/

set_option autoImplicit false

namespace NeumeCore.Generic.CurveChannel

variable {Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr : Type}
variable {K V : Type}
variable (onError : RegistryError → Err)

theorem resolve_unknown
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (channel : String)
    (h : registry.filter (fun s => s.id == channel) = []) :
    resolve onError registry channel = .error (onError (.unknownChannel channel)) := by
  simp [resolve, h]

theorem resolve_nil
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (channel : String) (hempty : registry = []) :
    resolve onError registry channel = .error (onError (.unknownChannel channel)) := by
  subst hempty
  simp [resolve]

theorem resolve_unique
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (channel : String) (s : Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr)
    (h : registry.filter (fun s => s.id == channel) = [s]) :
    resolve onError registry channel = .ok s := by
  simp [resolve, h]

theorem resolve_duplicate
    (s₁ s₂ : Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr)
    (channel : String) (h₁ : s₁.id = channel) (h₂ : s₂.id = channel)
    (rest : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr)) :
    resolve onError (s₁ :: s₂ :: rest) channel =
      .error (onError (.duplicateChannel channel)) := by
  simp [resolve, h₁, h₂]

theorem describePayload_unregistered_does_not_run
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (channel : String) (payload : Payload)
    (h : registry.filter (fun s => s.id == channel) = []) :
    describePayload onError registry channel payload =
      .error (onError (.unknownChannel channel)) := by
  simp [describePayload, resolve, h, Except.bind]

theorem assocLookup_assocPut_self [DecidableEq K] (xs : List (K × V)) (k : K) (v : V) :
    assocLookup (assocPut xs k v) k = some v := by
  induction xs with
  | nil => simp [assocPut, assocLookup]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h : k' = k <;> simp [assocPut, assocLookup, h, ih]

theorem assocLookup_assocPut_ne [DecidableEq K] (xs : List (K × V)) {j k : K} (v : V)
    (hne : j ≠ k) :
    assocLookup (assocPut xs k v) j = assocLookup xs j := by
  induction xs with
  | nil => simp [assocPut, assocLookup, Ne.symm hne]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases hk : k' = k
      · subst k'
        have hkj : ¬ k = j := Ne.symm hne
        simp [assocPut, assocLookup, hkj]
      · by_cases hj : k' = j
        · subst k'; simp [assocPut, assocLookup, hk]
        · simp [assocPut, assocLookup, hk, hj, ih]

theorem length_assocPut_of_lookup [DecidableEq K] (xs : List (K × V)) (k : K) (v old : V)
    (h : assocLookup xs k = some old) :
    (assocPut xs k v).length = xs.length := by
  induction xs with
  | nil => simp [assocLookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases hk : k' = k
      · simp [assocPut, hk]
      · simp [assocLookup, hk] at h
        simp [assocPut, hk, ih h]

private theorem putChannelPin_ok_parts
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (buckets next : BucketMap Target Lowered) (ch : String) (target : Target) (value : Lowered)
    (hok : putChannelPin onError registry buckets ch target value = .ok next) :
    ∃ s updated, resolve onError registry ch = .ok s ∧
      s.mergeBucket (lookupBucket buckets ch) target value = .ok updated ∧
      next = assocPut buckets ch updated := by
  unfold putChannelPin at hok
  cases hres : resolve onError registry ch with
  | error e => simp [hres, Except.bind] at hok
  | ok s =>
      cases hm : s.mergeBucket (lookupBucket buckets ch) target value with
      | error e => simp [hres, hm, Except.bind] at hok
      | ok updated =>
          simp [hres, hm, Except.bind] at hok
          exact ⟨s, updated, rfl, hm, hok.symm⟩

theorem lookupBucket_putChannelPin_other
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (buckets next : BucketMap Target Lowered) (ch other : String)
    (target : Target) (value : Lowered) (hne : ch ≠ other)
    (hok : putChannelPin onError registry buckets ch target value = .ok next) :
    lookupBucket next other = lookupBucket buckets other := by
  rcases putChannelPin_ok_parts onError registry buckets next ch target value hok with
    ⟨s, updated, _, _, hnext⟩
  subst next
  have hlookup : assocLookup (assocPut buckets ch updated) other = assocLookup buckets other :=
    assocLookup_assocPut_ne buckets updated (Ne.symm hne)
  simp [lookupBucket, hlookup]

theorem lookupBucket_putChannelPin_self
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (buckets next : BucketMap Target Lowered) (ch : String)
    (target : Target) (value : Lowered)
    (hok : putChannelPin onError registry buckets ch target value = .ok next) :
    ∃ s, resolve onError registry ch = .ok s ∧
      s.mergeBucket (lookupBucket buckets ch) target value = .ok (lookupBucket next ch) := by
  rcases putChannelPin_ok_parts onError registry buckets next ch target value hok with
    ⟨s, updated, hres, hm, hnext⟩
  refine ⟨s, hres, ?_⟩
  rw [hnext]
  have hl : lookupBucket (assocPut buckets ch updated) ch = updated := by
    simp [lookupBucket, assocLookup_assocPut_self]
  rw [hl]
  exact hm

theorem uniqueOrLaterWins_ordinary_replaces [DecidableEq Target]
    (isOutput : Lowered → Bool) (mkError : Err)
    (bucket : List (Target × Lowered)) (target : Target) (value prev : Lowered)
    (hprev : assocLookup bucket target = some prev)
    (hp : isOutput prev = false) (hv : isOutput value = false) :
    uniqueOrLaterWins isOutput mkError bucket target value =
        .ok (assocPut bucket target value) ∧
      (assocPut bucket target value).length = bucket.length := by
  constructor
  · simp [uniqueOrLaterWins, laterWriteWins, hprev, hp, hv]
  · exact length_assocPut_of_lookup bucket target value prev hprev

theorem uniqueOrLaterWins_rejects_if_either_output [DecidableEq Target]
    (isOutput : Lowered → Bool) (mkError : Err)
    (bucket : List (Target × Lowered)) (target : Target) (value prev : Lowered)
    (hprev : assocLookup bucket target = some prev)
    (hor : isOutput prev = true ∨ isOutput value = true) :
    uniqueOrLaterWins isOutput mkError bucket target value = .error mkError := by
  rcases hor with hp | hv
  · simp [uniqueOrLaterWins, hprev, hp]
  · simp [uniqueOrLaterWins, hprev, hv]

theorem expressibleOrRedirect_not_redirected
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (ctx : Ctx) (target : Target) (payload : Payload) (err : Err)
    (s : Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr)
    (hfind : findForPayload onError registry payload = .ok s)
    (hexpr : s.expressible ctx target payload = .error err)
    (hred : s.redirect ctx target payload = none) :
    expressibleOrRedirect onError registry ctx target payload = .error err := by
  simp [expressibleOrRedirect, hfind, hexpr, hred, Except.bind]

theorem redirect_preserves_original_error
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (ctx : Ctx) (target : Target) (payload redirected : Payload) (err err₂ : Err)
    (s : Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr)
    (hfind : findForPayload onError registry payload = .ok s)
    (hexpr : s.expressible ctx target payload = .error err)
    (hred : s.redirect ctx target payload = some redirected)
    (hexpr₂ : s.expressible ctx target redirected = .error err₂) :
    expressibleOrRedirect onError registry ctx target payload = .error err := by
  simp [expressibleOrRedirect, hfind, hexpr, hred, hexpr₂, Except.bind]

theorem expressibleOrRedirect_redirect_ok
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (ctx : Ctx) (target : Target) (payload redirected : Payload) (err : Err)
    (s : Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr)
    (hfind : findForPayload onError registry payload = .ok s)
    (hexpr : s.expressible ctx target payload = .error err)
    (hred : s.redirect ctx target payload = some redirected)
    (hexpr₂ : s.expressible ctx target redirected = .ok ()) :
    expressibleOrRedirect onError registry ctx target payload = .ok (redirected, true) := by
  simp [expressibleOrRedirect, hfind, hexpr, hred, hexpr₂, Except.bind]

end NeumeCore.Generic.CurveChannel
