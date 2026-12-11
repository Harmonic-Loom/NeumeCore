import NeumeCore.Generic.ContentCache
import NeumeCore.Generic.StageGraphLaws

set_option autoImplicit false

namespace NeumeCore.Generic

namespace KVStore

variable {Key Value : Type} [DecidableEq Key]

private theorem find?_filter_ne {entries : List (Key × Value)} {k k' : Key} (hne : k ≠ k') :
    (entries.filter (fun entry => entry.1 != k)).find? (fun entry => entry.1 == k') =
      entries.find? (fun entry => entry.1 == k') := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      by_cases hk : entry.1 = k
      · have h1 : (entry.1 != k) = false := by simp [hk]
        have h2 : (entry.1 == k') = false := by simp [hk, hne]
        simp only [List.filter, h1, List.find?, h2, ih]
      · have h1 : (entry.1 != k) = true := by simp [hk]
        simp only [List.filter, h1, List.find?, ih]

theorem get_put_self (store : KVStore Key Value) (key : Key) (value : Value) :
    (store.put key value).get key = some value := by
  simp [get, put]

theorem get_put_of_ne (store : KVStore Key Value) {key key' : Key} (value : Value)
    (hne : key ≠ key') :
    (store.put key value).get key' = store.get key' := by
  have hbeq : (key == key') = false := beq_false_of_ne hne
  simp [get, put, hbeq, find?_filter_ne hne]

theorem contains_put_self (store : KVStore Key Value) (key : Key) (value : Value) :
    (store.put key value).contains key = true := by
  simp [contains, get_put_self]

end KVStore

/-- 稳定化不改变已验证值时，缓存路径与纯参考语义完全重合。 -/
def ValuePreserving {Value : Type} (stabilize : Value → Value) : Prop :=
  ∀ v, stabilize v = v

theorem stabilizeOutcome_id {Value Issue : Type} {stabilize : Value → Value}
    (hstab : ValuePreserving stabilize) (outcome : StageOutcome Value Issue) :
    stabilizeOutcome stabilize outcome = outcome := by
  cases outcome with
  | error _ => rfl
  | ok verified =>
      cases verified with
      | mk v => simp only [stabilizeOutcome, hstab v]

theorem hydrate_dehydrate {Value Issue Key : Type} [DecidableEq Key]
    (storeId : String) (stabilize : Value → Value) (digestValue : Value → Key)
    (blobs : KVStore Key Value) (outcome : StageOutcome Value Issue) :
    hydrate storeId (dehydrate storeId stabilize digestValue blobs outcome).1
      (dehydrate storeId stabilize digestValue blobs outcome).2 =
      .ok (stabilizeOutcome stabilize outcome) := by
  cases outcome with
  | error issues => rfl
  | ok verified =>
      simp [dehydrate, hydrate, stabilizeOutcome, KVStore.get_put_self]

theorem hydrate_blobs_congr {Value Issue Key : Type} [DecidableEq Key]
    (storeId : String) {b₁ b₂ : KVStore Key Value} (h : ∀ k, b₁.get k = b₂.get k)
    (out : DehydratedOutcome Key Issue) :
    hydrate storeId b₁ out = hydrate storeId b₂ out := by
  cases out with
  | rejected _ => rfl
  | verified ref => simp only [hydrate, h]

/-- 脱水写入不驱逐既有有效 blob。 -/
def BlobStorePreserves (Value Issue Key : Type) [DecidableEq Key]
    (storeId : String) (stabilize : Value → Value) (digestValue : Value → Key)
    (blobs : KVStore Key Value) : Prop :=
  ∀ (outcome : StageOutcome Value Issue) (k : Key) (v : Value),
    blobs.get k = some v →
    (dehydrate storeId stabilize digestValue blobs outcome).1.get k = some v

/-- 内容寻址仓库中每个值都存放在自身内容哈希下。 -/
def BlobStoreWellFormed {Value Key : Type} [DecidableEq Key]
    (digestValue : Value → Key) (blobs : KVStore Key Value) : Prop :=
  ∀ (hash : Key) (v : Value), blobs.get hash = some v → digestValue v = hash

theorem dehydrate_preserves_blobs {Value Issue Key : Type} [DecidableEq Key]
    {storeId : String} {stabilize : Value → Value} {digestValue : Value → Key}
    (hinj : Function.Injective digestValue) {blobs : KVStore Key Value}
    (hwf : BlobStoreWellFormed digestValue blobs) (outcome : StageOutcome Value Issue) :
    BlobStorePreserves Value Issue Key storeId stabilize digestValue blobs ∧
    BlobStoreWellFormed digestValue (dehydrate storeId stabilize digestValue blobs outcome).1 := by
  constructor
  · intro out k v hk
    cases out with
    | error _ => exact hk
    | ok verified =>
        change (blobs.put (digestValue (stabilize verified.value)) (stabilize verified.value)).get k = some v
        by_cases heq : k = digestValue (stabilize verified.value)
        · subst heq
          have hv : v = stabilize verified.value := hinj (hwf _ v hk)
          rw [hv]
          exact KVStore.get_put_self _ _ _
        · rw [KVStore.get_put_of_ne _ _ (Ne.symm heq)]
          exact hk
  · intro hash v hv
    cases outcome with
    | error _ => exact hwf hash v hv
    | ok verified =>
        change (blobs.put (digestValue (stabilize verified.value)) (stabilize verified.value)).get hash = some v at hv
        by_cases heq : hash = digestValue (stabilize verified.value)
        · subst heq
          rw [KVStore.get_put_self] at hv
          cases hv
          rfl
        · rw [KVStore.get_put_of_ne _ _ (Ne.symm heq)] at hv
          exact hwf hash v hv

theorem hydrate_blobs_mono {Value Issue Key : Type} [DecidableEq Key]
    {storeId : String} {b₁ b₂ : KVStore Key Value}
    (hmono : ∀ (k : Key) (v : Value), b₁.get k = some v → b₂.get k = some v)
    (out : DehydratedOutcome Key Issue) {o : StageOutcome Value Issue}
    (h : hydrate storeId b₁ out = .ok o) :
    hydrate storeId b₂ out = .ok o := by
  cases out with
  | rejected _ => exact h
  | verified ref =>
      cases o with
      | error e =>
          simp only [hydrate] at h
          split at h
          · next => contradiction
          · next => split at h <;> simp_all
      | ok vv =>
          by_cases hne : (ref.storeId != storeId) = true
          · simp [hydrate, hne] at h
          · have hget : b₁.get ref.hash = some vv.value := by
              simp only [hydrate, hne, Bool.false_eq_true, ↓reduceIte] at h
              cases hg : b₁.get ref.hash with
              | none => rw [hg] at h; contradiction
              | some v => rw [hg] at h; cases h; rfl
            simp [hydrate, hne, hmono ref.hash vv.value hget]

/-- 节点在参考语义下的期望父节点输出列表。 -/
def expectedParents {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size) :
    List (StageOutcome Value Issue) :=
  if h : 0 < node.val then
    [stabilizeOutcome policy.stabilize (spec.run ctx ⟨node.val - 1, by omega⟩)]
  else []

theorem run_eq_of_expectedParents {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (hstab : ValuePreserving policy.stabilize)
    (hpar : parents = expectedParents spec policy ctx node) :
    spec.run ctx node =
      Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents) := by
  subst hpar
  rw [StageSpec.run]
  simp only [expectedParents, stabilizeOutcome_id hstab]
  split
  · next h => rfl
  · next h => rfl

/-- 内容缓存对当前上下文健全：任意命中返回的都已是指定节点的期望稳定化结果。 -/
def CacheSoundFor {stages : Nat} {Context Facts Value Issue Opts Key : Type} [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (cache : CacheState Key Value Issue) : Prop :=
  ∀ (node : Fin (stageChain stages).size) (entry : MetaEntry Key Issue),
    cache.metaStore.get (stepKey spec policy ctx node (expectedParents spec policy ctx node)) =
      some entry →
    hydrate cache.storeId cache.blobs entry.output =
      .ok (stabilizeOutcome policy.stabilize (spec.run ctx node))

/-- 截至指定节点的局部缓存健全性。 -/
def CacheSoundUpTo {stages : Nat} {Context Facts Value Issue Opts Key : Type} [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue) : Prop :=
  ∀ (m : Fin (stageChain stages).size) (_ : m.val ≤ node.val) (entry : MetaEntry Key Issue),
    cache.metaStore.get (stepKey spec policy ctx m (expectedParents spec policy ctx m)) = some entry →
    hydrate cache.storeId cache.blobs entry.output =
      .ok (stabilizeOutcome policy.stabilize (spec.run ctx m))

theorem CacheSoundFor.soundUpTo {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Key]
    {spec : StageSpec stages Context Facts Value Issue}
    {policy : CachePolicy stages Context Facts Value Issue Opts Key}
    {ctx : Context} {node : Fin (stageChain stages).size} {cache : CacheState Key Value Issue}
    (h : CacheSoundFor spec policy ctx cache) : CacheSoundUpTo spec policy ctx node cache :=
  fun m _ entry hget => h m entry hget

/-- 截至指定节点，所有节点都已有存活且健全的缓存条目。 -/
def CacheValidUpTo {stages : Nat} {Context Facts Value Issue Opts Key : Type} [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue) : Prop :=
  ∀ (m : Fin (stageChain stages).size) (_ : m.val ≤ node.val),
    ∃ entry, cache.metaStore.get (stepKey spec policy ctx m (expectedParents spec policy ctx m)) =
        some entry ∧
      hydrate cache.storeId cache.blobs entry.output =
        .ok (stabilizeOutcome policy.stabilize (spec.run ctx m))

/-- 任意两个共享缓存键的节点具有相同的期望输出（无有害哈希碰撞）。 -/
def KeyConsistent {stages : Nat} {Context Facts Value Issue Opts Key : Type} [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) : Prop :=
  ∀ (n₁ n₂ : Fin (stageChain stages).size),
    stepKey spec policy ctx n₁ (expectedParents spec policy ctx n₁) =
      stepKey spec policy ctx n₂ (expectedParents spec policy ctx n₂) →
    stabilizeOutcome policy.stabilize (spec.run ctx n₁) =
      stabilizeOutcome policy.stabilize (spec.run ctx n₂)

/-- 截至指定节点，共享缓存键的节点具有相同的期望输出。 -/
def KeyConsistentUpTo {stages : Nat} {Context Facts Value Issue Opts Key : Type} [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size) : Prop :=
  ∀ (n₁ n₂ : Fin (stageChain stages).size), n₁.val ≤ node.val → n₂.val ≤ node.val →
    stepKey spec policy ctx n₁ (expectedParents spec policy ctx n₁) =
      stepKey spec policy ctx n₂ (expectedParents spec policy ctx n₂) →
    stabilizeOutcome policy.stabilize (spec.run ctx n₁) =
      stabilizeOutcome policy.stabilize (spec.run ctx n₂)

theorem KeyConsistent.upTo {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Key]
    {spec : StageSpec stages Context Facts Value Issue}
    {policy : CachePolicy stages Context Facts Value Issue Opts Key}
    {ctx : Context} {node : Fin (stageChain stages).size}
    (h : KeyConsistent spec policy ctx) : KeyConsistentUpTo spec policy ctx node :=
  fun n₁ n₂ _ _ heq => h n₁ n₂ heq

theorem storeFresh_spec {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hpar : parents = expectedParents spec policy ctx node)
    (hsound : CacheSoundUpTo spec policy ctx node cache)
    (hconsistent : KeyConsistentUpTo spec policy ctx node)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs)
    (fresh : StageOutcome Value Issue)
    (hfresh : fresh = Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents)) :
    let res := storeFresh spec policy ctx node parents cache fresh
    res.1 = stabilizeOutcome policy.stabilize (spec.run ctx node) ∧
    res.2.1.storeId = cache.storeId ∧
    CacheSoundUpTo spec policy ctx node res.2.1 ∧
    BlobStoreWellFormed policy.digestValue res.2.1.blobs ∧
    (∀ (k : Key) (v : Value), cache.blobs.get k = some v → res.2.1.blobs.get k = some v) ∧
    (∃ entry, res.2.1.metaStore.get (stepKey spec policy ctx node parents) = some entry ∧
      hydrate res.2.1.storeId res.2.1.blobs entry.output =
        .ok (stabilizeOutcome policy.stabilize (spec.run ctx node))) := by
  subst fresh
  have hout : stabilizeOutcome policy.stabilize
      (Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents)) =
      stabilizeOutcome policy.stabilize (spec.run ctx node) := by
    rw [run_eq_of_expectedParents spec policy ctx node parents hstab hpar]
  have hkey : stepKey spec policy ctx node parents =
      stepKey spec policy ctx node (expectedParents spec policy ctx node) := by rw [hpar]
  rw [storeFresh]
  cases hdehy : dehydrate cache.storeId policy.stabilize policy.digestValue cache.blobs
      (Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents)) with
  | mk blobs' output =>
      have hhyd := hydrate_dehydrate cache.storeId policy.stabilize policy.digestValue cache.blobs
        (Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents))
      rw [hdehy] at hhyd
      have hmono : ∀ (k : Key) (v : Value), cache.blobs.get k = some v → blobs'.get k = some v := by
        intro k v hk
        have h := (dehydrate_preserves_blobs (Issue := Issue) (storeId := cache.storeId)
          (stabilize := policy.stabilize) hinj hwf
          (Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents))).1
        unfold BlobStorePreserves at h
        have h' := h (Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents)) k v hk
        rw [hdehy] at h'
        exact h'
      have hwf' : BlobStoreWellFormed policy.digestValue blobs' := by
        have h := (dehydrate_preserves_blobs (Issue := Issue) (storeId := cache.storeId)
          (stabilize := policy.stabilize) hinj hwf
          (Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents))).2
        rw [hdehy] at h
        exact h
      dsimp only at hhyd ⊢
      refine ⟨hout, rfl, ?_, hwf', hmono, ?_⟩
      · intro n₂ hn₂ e₂ hget₂
        by_cases heq : stepKey spec policy ctx n₂ (expectedParents spec policy ctx n₂) =
            stepKey spec policy ctx node parents
        · have hsame := hconsistent n₂ node hn₂ (Nat.le_refl _) (by rwa [hkey] at heq)
          rw [heq, KVStore.get_put_self] at hget₂
          cases hget₂
          rw [hsame, ← hout]
          exact hhyd
        · have hne : stepKey spec policy ctx node parents ≠
              stepKey spec policy ctx n₂ (expectedParents spec policy ctx n₂) := Ne.symm heq
          have hget_old : cache.metaStore.get
              (stepKey spec policy ctx n₂ (expectedParents spec policy ctx n₂)) = some e₂ := by
            simpa only [KVStore.get_put_of_ne _ _ hne] using hget₂
          exact hydrate_blobs_mono hmono e₂.output (hsound n₂ hn₂ e₂ hget_old)
      · refine ⟨⟨stepKey spec policy ctx node parents, output⟩, KVStore.get_put_self _ _ _, ?_⟩
        simpa only [hout] using hhyd

theorem cachedStep_spec {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hpar : parents = expectedParents spec policy ctx node)
    (hsound : CacheSoundUpTo spec policy ctx node cache)
    (hconsistent : KeyConsistentUpTo spec policy ctx node)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    let res := cachedStep spec policy ctx node parents cache
    res.1 = stabilizeOutcome policy.stabilize (spec.run ctx node) ∧
    res.2.1.storeId = cache.storeId ∧
    CacheSoundUpTo spec policy ctx node res.2.1 ∧
    BlobStoreWellFormed policy.digestValue res.2.1.blobs ∧
    (∀ (k : Key) (v : Value), cache.blobs.get k = some v → res.2.1.blobs.get k = some v) ∧
    (∃ entry, res.2.1.metaStore.get (stepKey spec policy ctx node parents) = some entry ∧
      hydrate res.2.1.storeId res.2.1.blobs entry.output =
        .ok (stabilizeOutcome policy.stabilize (spec.run ctx node))) := by
  have hkey : stepKey spec policy ctx node parents =
      stepKey spec policy ctx node (expectedParents spec policy ctx node) := by rw [hpar]
  rw [cachedStep]
  dsimp only
  split
  · next entry hget =>
      have hentry := hsound node (Nat.le_refl _) entry (by rwa [← hkey])
      split
      · next o hhydr =>
          rw [hentry] at hhydr
          cases hhydr
          refine ⟨rfl, rfl, ?_, hwf, fun _ _ h => h, ⟨entry, hget, hentry⟩⟩
          intro n₂ hn₂ e₂ hget₂
          exact hsound n₂ hn₂ e₂ (by simpa only using hget₂)
      · next err hhydr =>
          exact storeFresh_spec spec policy ctx node parents cache hstab hpar hsound hconsistent hinj hwf _ rfl
  · next hget =>
      exact storeFresh_spec spec policy ctx node parents cache hstab hpar hsound hconsistent hinj hwf _ rfl

theorem cachedStep_metaStore_get_of_ne {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue) {k : StepKey Key}
    (hne : k ≠ stepKey spec policy ctx node parents) :
    (cachedStep spec policy ctx node parents cache).2.1.metaStore.get k = cache.metaStore.get k := by
  rw [cachedStep]
  split
  · next entry hget =>
      split
      · rfl
      · exact KVStore.get_put_of_ne _ _ (Ne.symm hne)
  · next hget => exact KVStore.get_put_of_ne _ _ (Ne.symm hne)

theorem KVStore.isSome_get_put {Key Value : Type} [DecidableEq Key]
    (store : KVStore Key Value) (key key' : Key) (value : Value)
    (h : (store.get key').isSome = true) : ((store.put key value).get key').isSome = true := by
  by_cases heq : key = key'
  · subst heq; simp [KVStore.get_put_self]
  · rw [KVStore.get_put_of_ne _ _ heq]; exact h

theorem cachedRun_meta_isSome {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue) (key : StepKey Key)
    (h : (cache.metaStore.get key).isSome = true) :
    ((cachedRun spec policy ctx node cache).2.1.metaStore.get key).isSome = true := by
  cases node with
  | mk val hval =>
      cases val with
      | zero =>
          rw [cachedRun]
          simp only [Nat.not_lt_zero, ↓reduceDIte, cachedStep]
          split
          · split
            · next => exact h
            · next => rw [storeFresh]; exact KVStore.isSome_get_put _ _ _ _ h
          · rw [storeFresh]; exact KVStore.isSome_get_put _ _ _ _ h
      | succ k =>
          rw [cachedRun]
          simp only [Nat.zero_lt_succ, ↓reduceDIte]
          have ih' := cachedRun_meta_isSome spec policy ctx ⟨k, by omega⟩ cache key h
          rw [cachedStep]
          split
          · split
            · next => exact ih'
            · next => rw [storeFresh]; exact KVStore.isSome_get_put _ _ _ _ ih'
          · rw [storeFresh]; exact KVStore.isSome_get_put _ _ _ _ ih'
termination_by node.val
decreasing_by omega

theorem storeFresh_blobs_wf {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue)
    (fresh : StageOutcome Value Issue)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    BlobStoreWellFormed policy.digestValue (storeFresh spec policy ctx node parents cache fresh).2.1.blobs := by
  rw [storeFresh]
  exact (dehydrate_preserves_blobs hinj hwf fresh).2

theorem cachedRun_blobs_wf {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    BlobStoreWellFormed policy.digestValue (cachedRun spec policy ctx node cache).2.1.blobs := by
  cases node with
  | mk val hval =>
      cases val with
      | zero =>
          rw [cachedRun]; simp only [Nat.not_lt_zero, ↓reduceDIte]
          rw [cachedStep]
          split
          · split
            · next => exact hwf
            · next => exact storeFresh_blobs_wf _ _ _ _ _ _ _ hinj hwf
          · exact storeFresh_blobs_wf _ _ _ _ _ _ _ hinj hwf
      | succ k =>
          rw [cachedRun]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
          have ih := cachedRun_blobs_wf spec policy ctx ⟨k, by omega⟩ cache hinj hwf
          rw [cachedStep]
          split
          · split
            · next => exact ih
            · next => exact storeFresh_blobs_wf _ _ _ _ _ _ _ hinj ih
          · exact storeFresh_blobs_wf _ _ _ _ _ _ _ hinj ih
termination_by node.val
decreasing_by omega

theorem cachedRun_storeId {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue) :
    (cachedRun spec policy ctx node cache).2.1.storeId = cache.storeId := by
  cases node with
  | mk val hval =>
      cases val with
      | zero =>
          rw [cachedRun]; simp only [Nat.not_lt_zero, ↓reduceDIte]
          rw [cachedStep]
          split
          · split
            · next => rfl
            · next => rfl
          · rfl
      | succ k =>
          rw [cachedRun]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
          have ih := cachedRun_storeId spec policy ctx ⟨k, by omega⟩ cache
          rw [cachedStep]
          split
          · split
            · next => exact ih
            · next => rw [storeFresh]; exact ih
          · rw [storeFresh]; exact ih
termination_by node.val
decreasing_by omega

theorem storeFresh_preserves_key_sound {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue)
    (fresh : StageOutcome Value Issue)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs)
    (K : StepKey Key) (v : StageOutcome Value Issue)
    (hsoundK : ∀ entry, cache.metaStore.get K = some entry →
      hydrate cache.storeId cache.blobs entry.output = .ok v)
    (hkeyEq : stepKey spec policy ctx node parents = K →
      stabilizeOutcome policy.stabilize fresh = v) :
    ∀ entry, (storeFresh spec policy ctx node parents cache fresh).2.1.metaStore.get K = some entry →
      hydrate (storeFresh spec policy ctx node parents cache fresh).2.1.storeId
        (storeFresh spec policy ctx node parents cache fresh).2.1.blobs entry.output = .ok v := by
  rw [storeFresh]
  intro e₂ hget₂
  by_cases heq : K = stepKey spec policy ctx node parents
  · simp only [heq, KVStore.get_put_self] at hget₂
    cases hget₂
    rw [← hkeyEq heq.symm]
    exact hydrate_dehydrate _ _ _ _ _
  · rw [KVStore.get_put_of_ne _ _ (Ne.symm heq)] at hget₂
    have hmono := (dehydrate_preserves_blobs (storeId := cache.storeId)
      (stabilize := policy.stabilize) hinj hwf fresh).1
    unfold BlobStorePreserves at hmono
    exact hydrate_blobs_mono (fun k val hk => hmono fresh k val hk) e₂.output (hsoundK e₂ hget₂)

theorem cachedRun_preserves_soundAt {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs)
    (K : StepKey Key) (v : StageOutcome Value Issue)
    (hsoundK : ∀ entry, cache.metaStore.get K = some entry →
      hydrate cache.storeId cache.blobs entry.output = .ok v)
    (hkeyEq : ∀ (n : Fin (stageChain stages).size), n.val ≤ node.val →
      stepKey spec policy ctx n (expectedParents spec policy ctx n) = K →
      stabilizeOutcome policy.stabilize (spec.run ctx n) = v)
    (hvals : ∀ (m : Fin (stageChain stages).size), m.val < node.val →
      (cachedRun spec policy ctx m cache).1 = stabilizeOutcome policy.stabilize (spec.run ctx m)) :
    ∀ entry, (cachedRun spec policy ctx node cache).2.1.metaStore.get K = some entry →
      hydrate (cachedRun spec policy ctx node cache).2.1.storeId
        (cachedRun spec policy ctx node cache).2.1.blobs entry.output = .ok v := by
  cases node with
  | mk val hval =>
      cases val with
      | zero =>
          have hpar : ([] : List (StageOutcome Value Issue)) =
              expectedParents spec policy ctx ⟨0, hval⟩ := by simp [expectedParents]
          have hkey0 : stepKey spec policy ctx ⟨0, hval⟩ [] = K →
              stabilizeOutcome policy.stabilize
                (Candidate.verify (spec.check ⟨0, hval⟩) (spec.produce ⟨0, hval⟩ (spec.project ctx ⟨0, hval⟩) [])) = v := by
            intro hk
            rw [← run_eq_of_expectedParents spec policy ctx ⟨0, hval⟩ [] hstab hpar]
            exact hkeyEq ⟨0, hval⟩ (Nat.le_refl _) (by rwa [hpar] at hk)
          rw [cachedRun]; simp only [Nat.not_lt_zero, ↓reduceDIte]
          rw [cachedStep]
          split
          · next entry hget =>
              split
              · next =>
                  by_cases heq : K = stepKey spec policy ctx ⟨0, hval⟩ []
                  · exact fun e₂ hget₂ => hsoundK e₂ (by simpa only using hget₂)
                  · exact fun e₂ hget₂ => hsoundK e₂ (by simpa only using hget₂)
              · next =>
                  exact storeFresh_preserves_key_sound _ _ _ _ _ _ _ hinj hwf K v hsoundK hkey0
          · next =>
              exact storeFresh_preserves_key_sound _ _ _ _ _ _ _ hinj hwf K v hsoundK hkey0
      | succ k =>
          let prevRes := cachedRun spec policy ctx ⟨k, by omega⟩ cache
          have ih := cachedRun_preserves_soundAt spec policy ctx ⟨k, by omega⟩ cache hstab hinj hwf K v
            hsoundK
            (fun n hn => hkeyEq n (by change n.val ≤ k at hn; change n.val ≤ k + 1; omega))
            (fun m hm => hvals m (by change m.val < k at hm; change m.val < k + 1; omega))
          have hwfPrev : BlobStoreWellFormed policy.digestValue prevRes.2.1.blobs :=
            cachedRun_blobs_wf spec policy ctx ⟨k, by omega⟩ cache hinj hwf
          have hstorePrev : prevRes.2.1.storeId = cache.storeId :=
            cachedRun_storeId spec policy ctx ⟨k, by omega⟩ cache
          have hpar : [prevRes.1] = expectedParents spec policy ctx ⟨k + 1, hval⟩ := by
            have hp := hvals ⟨k, by omega⟩ (by change k < k + 1; omega)
            simp only [expectedParents, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, prevRes] at hp ⊢
            rw [hp]
          have hkeyK1 : stepKey spec policy ctx ⟨k + 1, hval⟩ [prevRes.1] = K →
              stabilizeOutcome policy.stabilize
                (Candidate.verify (spec.check ⟨k + 1, hval⟩)
                  (spec.produce ⟨k + 1, hval⟩ (spec.project ctx ⟨k + 1, hval⟩) [prevRes.1])) = v := by
            intro hk
            rw [← run_eq_of_expectedParents spec policy ctx ⟨k + 1, hval⟩ [prevRes.1] hstab hpar]
            exact hkeyEq ⟨k + 1, hval⟩ (Nat.le_refl _) (by rwa [hpar] at hk)
          rw [cachedRun]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
          rw [cachedStep]
          split
          · next entry hget =>
              split
              · next =>
                  by_cases heq : K = stepKey spec policy ctx ⟨k + 1, hval⟩ [prevRes.1]
                  · exact fun e₂ hget₂ => ih e₂ (by simpa only [prevRes, Nat.add_sub_cancel] using hget₂)
                  · exact fun e₂ hget₂ => ih e₂ (by simpa only [prevRes, Nat.add_sub_cancel] using hget₂)
              · next =>
                  exact storeFresh_preserves_key_sound spec policy ctx ⟨k + 1, hval⟩ [prevRes.1]
                    prevRes.2.1 _ hinj hwfPrev K v
                    (fun e he => by simpa only [prevRes, hstorePrev] using ih e he)
                    hkeyK1
          · next =>
              exact storeFresh_preserves_key_sound spec policy ctx ⟨k + 1, hval⟩ [prevRes.1]
                prevRes.2.1 _ hinj hwfPrev K v
                (fun e he => by simpa only [prevRes, hstorePrev] using ih e he)
                hkeyK1
termination_by node.val
decreasing_by simp_all [stageChain]

theorem cachedRun_upTo_k {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (k : Nat) (hk : k < (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hsound : CacheSoundUpTo spec policy ctx ⟨k, hk⟩ cache)
    (hconsistent : KeyConsistentUpTo spec policy ctx ⟨k, hk⟩)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    ∀ (node : Fin (stageChain stages).size), node.val ≤ k →
      let res := cachedRun spec policy ctx node cache
      res.1 = stabilizeOutcome policy.stabilize (spec.run ctx node) ∧
      res.2.1.storeId = cache.storeId ∧
      CacheSoundUpTo spec policy ctx node res.2.1 ∧
      CacheValidUpTo spec policy ctx node res.2.1 ∧
      BlobStoreWellFormed policy.digestValue res.2.1.blobs := by
  induction k with
  | zero =>
      intro node hnode
      have hnode0 : node = ⟨0, by omega⟩ := Fin.ext (by simpa using hnode)
      subst hnode0
      have hrun : cachedRun spec policy ctx ⟨0, hk⟩ cache =
          cachedStep spec policy ctx ⟨0, hk⟩ [] cache := by
        rw [cachedRun]; simp
      have hpar : ([] : List (StageOutcome Value Issue)) =
          expectedParents spec policy ctx ⟨0, hk⟩ := by simp [expectedParents]
      have hstep := cachedStep_spec spec policy ctx ⟨0, hk⟩ [] cache hstab hpar hsound hconsistent hinj hwf
      rw [hrun]
      refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_, hstep.2.2.2.1⟩
      intro m hm
      have hm0 : m = ⟨0, hk⟩ := Fin.ext (by simpa using hm)
      subst hm0
      obtain ⟨entry, hget, hhydr⟩ := hstep.2.2.2.2.2
      exact ⟨entry, by rwa [hpar] at hget, hhydr⟩
  | succ k ih =>
      intro node hnode
      let parent : Fin (stageChain stages).size := ⟨k, by omega⟩
      let nodeK1 : Fin (stageChain stages).size := ⟨k + 1, by have := node.isLt; omega⟩
      have ihPrev := ih (by have := node.isLt; omega)
        (fun m hm => hsound m (Nat.le_trans hm (Nat.le_succ k)))
        (fun n₁ n₂ h₁ h₂ => hconsistent n₁ n₂ (Nat.le_trans h₁ (Nat.le_succ k)) (Nat.le_trans h₂ (Nat.le_succ k)))
        parent (Nat.le_refl _)
      let prevRes := cachedRun spec policy ctx parent cache
      have hsound1 : CacheSoundUpTo spec policy ctx nodeK1 prevRes.2.1 := by
        intro m hm
        by_cases hmk : m.val ≤ k
        · exact ihPrev.2.2.1 m hmk
        · have hmeq : m = nodeK1 := Fin.ext (Nat.le_antisymm hm (Nat.not_le.mp hmk))
          subst hmeq
          exact (cachedRun_preserves_soundAt spec policy ctx parent cache hstab hinj hwf
            (stepKey spec policy ctx nodeK1 (expectedParents spec policy ctx nodeK1))
            (stabilizeOutcome policy.stabilize (spec.run ctx nodeK1))
            (hsound nodeK1 (Nat.le_refl _))
            (fun n hn heq => hconsistent n nodeK1 (by change n.val ≤ k at hn; change n.val ≤ k + 1; omega) (Nat.le_refl _) heq)
            (fun m hm => (ih (by have := node.isLt; omega)
              (fun n hn => hsound n (Nat.le_trans hn (Nat.le_succ k)))
              (fun n₁ n₂ h₁ h₂ => hconsistent n₁ n₂ (Nat.le_trans h₁ (Nat.le_succ k)) (Nat.le_trans h₂ (Nat.le_succ k))) m
              (by change m.val < k at hm; omega)).1))
      have hrun : cachedRun spec policy ctx nodeK1 cache =
          cachedStep spec policy ctx nodeK1 [prevRes.1] prevRes.2.1 := by
        rw [cachedRun]
        simp only [Nat.zero_lt_succ, ↓reduceDIte, nodeK1, Nat.add_sub_cancel, prevRes, parent]
      have hpar : [prevRes.1] = expectedParents spec policy ctx nodeK1 := by
        simp only [expectedParents, nodeK1, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
          ihPrev.1, prevRes, parent]
      have hstep := cachedStep_spec spec policy ctx nodeK1 [prevRes.1] prevRes.2.1
        hstab hpar hsound1 (fun n₁ n₂ h₁ h₂ => hconsistent n₁ n₂ (by change n₁.val ≤ k + 1 at h₁; omega)
          (by change n₂.val ≤ k + 1 at h₂; omega)) hinj ihPrev.2.2.2.2
      by_cases hnk : node.val ≤ k
      · exact ih (by have := node.isLt; omega)
          (fun m hm => hsound m (Nat.le_trans hm (Nat.le_succ k)))
          (fun n₁ n₂ h₁ h₂ => hconsistent n₁ n₂ (Nat.le_trans h₁ (Nat.le_succ k)) (Nat.le_trans h₂ (Nat.le_succ k)))
          node hnk
      · have hmeq : node = nodeK1 := Fin.ext (Nat.le_antisymm hnode (Nat.not_le.mp hnk))
        rw [hmeq]
        rw [hrun]
        refine ⟨hstep.1, hstep.2.1.trans ihPrev.2.1, hstep.2.2.1, ?_, hstep.2.2.2.1⟩
        intro m hm
        by_cases hmk : m.val ≤ k
        · obtain ⟨entry, hget, hhydr⟩ := ihPrev.2.2.2.1 m hmk
          by_cases heq : stepKey spec policy ctx m (expectedParents spec policy ctx m) =
              stepKey spec policy ctx nodeK1 (expectedParents spec policy ctx nodeK1)
          · have hsame := hconsistent m nodeK1 (by change m.val ≤ k + 1; omega) (Nat.le_refl _) heq
            obtain ⟨eNew, hgetNew, hhydrNew⟩ := hstep.2.2.2.2.2
            have hgetNew' : (cachedStep spec policy ctx nodeK1 [prevRes.1] prevRes.2.1).2.1.metaStore.get
                (stepKey spec policy ctx nodeK1 (expectedParents spec policy ctx nodeK1)) = some eNew := by
              rwa [← hpar]
            refine ⟨eNew, ?_, ?_⟩
            · rwa [heq]
            · rw [hhydrNew, ← hsame]
          · refine ⟨entry, ?_, ?_⟩
            · have hne : stepKey spec policy ctx m (expectedParents spec policy ctx m) ≠
                  stepKey spec policy ctx nodeK1 [prevRes.1] := by
                rw [hpar]; exact heq
              rw [cachedStep_metaStore_get_of_ne _ _ _ _ _ _ hne]
              exact hget
            · rw [hstep.2.1]
              exact hydrate_blobs_mono hstep.2.2.2.2.1 _ hhydr
        · have hmeq : m = nodeK1 := Fin.ext (Nat.le_antisymm hm (Nat.not_le.mp hmk))
          subst hmeq
          obtain ⟨entry, hget, hhydr⟩ := hstep.2.2.2.2.2
          have hget' : (cachedStep spec policy ctx nodeK1 [prevRes.1] prevRes.2.1).2.1.metaStore.get
              (stepKey spec policy ctx nodeK1 (expectedParents spec policy ctx nodeK1)) = some entry := by
            rw [← hpar]; exact hget
          exact ⟨entry, hget', hhydr⟩

theorem cachedRun_spec {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hsound : CacheSoundUpTo spec policy ctx node cache)
    (hconsistent : KeyConsistentUpTo spec policy ctx node)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    let res := cachedRun spec policy ctx node cache
    res.1 = stabilizeOutcome policy.stabilize (spec.run ctx node) ∧
    res.2.1.storeId = cache.storeId ∧
    CacheSoundUpTo spec policy ctx node res.2.1 ∧
    CacheValidUpTo spec policy ctx node res.2.1 ∧
    BlobStoreWellFormed policy.digestValue res.2.1.blobs :=
  cachedRun_upTo_k spec policy ctx node.val node.isLt cache hstab hsound hconsistent hinj hwf node (Nat.le_refl _)

/-- 缓存值保持时，带缓存求值与无缓存新鲜求值逐点相等。 -/
theorem cachedRun_eq_fresh {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hsound : CacheSoundFor spec policy ctx cache)
    (hconsistent : KeyConsistent spec policy ctx)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    (cachedRun spec policy ctx node cache).1 = spec.run ctx node := by
  rw [(cachedRun_spec spec policy ctx node cache hstab hsound.soundUpTo hconsistent.upTo hinj hwf).1,
    stabilizeOutcome_id hstab]

theorem stepKey_congr {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (before after : Context) (node : Fin (stageChain stages).size)
    (hfacts : ∀ i, i.val ≤ node.val → spec.project before i = spec.project after i)
    (hopts : ∀ i, i.val ≤ node.val → policy.projectOpts before i = policy.projectOpts after i) :
    stepKey spec policy before node (expectedParents spec policy before node) =
      stepKey spec policy after node (expectedParents spec policy after node) := by
  have hself := hfacts node (Nat.le_refl _)
  have hselfOpts := hopts node (Nat.le_refl _)
  by_cases h : 0 < node.val
  · have hprev := spec.run_eq_of_project_eq before after ⟨node.val - 1, by omega⟩
      (fun i hi => hfacts i (Nat.le_trans hi (Nat.sub_le _ _)))
    unfold stepKey expectedParents
    simp only [h, ↓reduceDIte]
    rw [hself, hselfOpts, hprev]
  · unfold stepKey expectedParents
    simp only [h, ↓reduceDIte, hself, hselfOpts]

/-- 指定目标键已存在且其上的缓存健全、同键输出一致时，求值必命中。 -/
theorem cachedRun_hit_of_soundAt {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs)
    (hsound : CacheSoundUpTo spec policy ctx node cache)
    (hkeyEq : ∀ (n : Fin (stageChain stages).size), n.val ≤ node.val →
      stepKey spec policy ctx n (expectedParents spec policy ctx n) =
        stepKey spec policy ctx node (expectedParents spec policy ctx node) →
      stabilizeOutcome policy.stabilize (spec.run ctx n) = stabilizeOutcome policy.stabilize (spec.run ctx node))
    (hconsistent : KeyConsistentUpTo spec policy ctx node)
    (hsome : (cache.metaStore.get (stepKey spec policy ctx node
      (expectedParents spec policy ctx node))).isSome = true) :
    (cachedRun spec policy ctx node cache).2.2 = true := by
  have hsoundAt := hsound node (Nat.le_refl _)
  cases node with
  | mk val hval =>
      cases val with
      | zero =>
          have hpar : ([] : List (StageOutcome Value Issue)) =
              expectedParents spec policy ctx ⟨0, hval⟩ := by simp [expectedParents]
          have hrun : cachedRun spec policy ctx ⟨0, hval⟩ cache =
              cachedStep spec policy ctx ⟨0, hval⟩ [] cache := by rw [cachedRun]; simp
          rw [hrun, cachedStep]
          rw [← hpar] at hsome
          cases hget : cache.metaStore.get (stepKey spec policy ctx ⟨0, hval⟩ []) with
          | none => rw [hget] at hsome; contradiction
          | some entry =>
              have hhyd := hsoundAt entry (by rw [← hpar]; exact hget)
              simp only [hhyd]
      | succ k =>
          let nodeK1 : Fin (stageChain stages).size := ⟨k + 1, hval⟩
          let prevRes := cachedRun spec policy ctx ⟨k, by omega⟩ cache
          have hsome' : (prevRes.2.1.metaStore.get (stepKey spec policy ctx nodeK1
              (expectedParents spec policy ctx nodeK1))).isSome = true :=
            cachedRun_meta_isSome spec policy ctx ⟨k, by omega⟩ cache _ hsome
          have hprev : prevRes.1 = stabilizeOutcome policy.stabilize (spec.run ctx ⟨k, by omega⟩) :=
            (cachedRun_spec spec policy ctx ⟨k, by omega⟩ cache hstab
              (fun m hm => hsound m (by change m.val ≤ k at hm; change m.val ≤ k + 1; omega))
              (fun n₁ n₂ h₁ h₂ => hconsistent n₁ n₂ (by change n₁.val ≤ k at h₁; change n₁.val ≤ k + 1; omega)
                (by change n₂.val ≤ k at h₂; change n₂.val ≤ k + 1; omega))
              hinj hwf).1
          have hsoundPrev := (cachedRun_preserves_soundAt spec policy ctx ⟨k, by omega⟩ cache hstab hinj hwf
            (stepKey spec policy ctx nodeK1 (expectedParents spec policy ctx nodeK1))
            (stabilizeOutcome policy.stabilize (spec.run ctx nodeK1))
            hsoundAt
            (fun n hn => hkeyEq n (by change n.val ≤ k at hn; change n.val ≤ k + 1; omega))
            (fun m hm => (cachedRun_spec spec policy ctx m cache hstab
              (fun n hn => hsound n (Nat.le_trans hn (by change m.val < k at hm; change m.val ≤ k + 1; omega)))
              (fun n₁ n₂ h₁ h₂ => hconsistent n₁ n₂ (Nat.le_trans h₁ (by change m.val < k at hm; change m.val ≤ k + 1; omega))
                (Nat.le_trans h₂ (by change m.val < k at hm; change m.val ≤ k + 1; omega))) hinj hwf).1))
          have hpar : [prevRes.1] = expectedParents spec policy ctx nodeK1 := by
            simp only [expectedParents, nodeK1, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
              prevRes, hprev]
          have hrun : cachedRun spec policy ctx nodeK1 cache =
              cachedStep spec policy ctx nodeK1 [prevRes.1] prevRes.2.1 := by
            rw [cachedRun]
            simp only [Nat.zero_lt_succ, ↓reduceDIte, nodeK1, Nat.add_sub_cancel, prevRes]
          rw [hrun, cachedStep]
          have hsome'' : (prevRes.2.1.metaStore.get (stepKey spec policy ctx nodeK1 [prevRes.1])).isSome = true := by
            rwa [hpar]
          cases hget : prevRes.2.1.metaStore.get (stepKey spec policy ctx nodeK1 [prevRes.1]) with
          | none => rw [hget] at hsome''; contradiction
          | some entry =>
              have hhyd := hsoundPrev entry (by simpa only [prevRes, Nat.add_sub_cancel, hpar] using hget)
              simp only [prevRes] at hhyd ⊢
              simp only [hhyd]

theorem cachedRun_hit_of_isSome {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hsound : CacheSoundUpTo spec policy ctx node cache)
    (hconsistent : KeyConsistentUpTo spec policy ctx node)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs)
    (hsome : (cache.metaStore.get (stepKey spec policy ctx node
      (expectedParents spec policy ctx node))).isSome = true) :
    (cachedRun spec policy ctx node cache).2.2 = true :=
  cachedRun_hit_of_soundAt spec policy ctx node cache hstab hinj hwf hsound
    (fun n hn heq => hconsistent n node hn (Nat.le_refl _) heq)
    hconsistent hsome

/-- 首次求值后再次执行同一上下文，目标节点直接命中缓存。 -/
theorem cachedRun_second_hit {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hsound : CacheSoundFor spec policy ctx cache)
    (hconsistent : KeyConsistent spec policy ctx)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs) :
    (cachedRun spec policy ctx node
      (cachedRun spec policy ctx node cache).2.1).2.2 = true := by
  have hspec := cachedRun_spec spec policy ctx node cache hstab hsound.soundUpTo hconsistent.upTo hinj hwf
  obtain ⟨entry, hget, _⟩ := hspec.2.2.2.1 node (Nat.le_refl _)
  exact cachedRun_hit_of_soundAt spec policy ctx node _ hstab hinj hspec.2.2.2.2
    hspec.2.2.1
    (fun n _ heq => hconsistent n node heq)
    hconsistent.upTo
    (by rw [hget]; rfl)

/-- 仅下游/Result 节点事实变化时，上游节点键保持不变并直接命中缓存。 -/
theorem unaffected_stage_hit {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (before after : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue)
    (hstab : ValuePreserving policy.stabilize)
    (hsound : CacheSoundFor spec policy before cache)
    (hconsistent : KeyConsistent spec policy before)
    (hinj : Function.Injective policy.digestValue)
    (hwf : BlobStoreWellFormed policy.digestValue cache.blobs)
    (hfacts : ∀ i, i.val ≤ node.val → spec.project before i = spec.project after i)
    (hopts : ∀ i, i.val ≤ node.val → policy.projectOpts before i = policy.projectOpts after i) :
    (cachedRun spec policy after node (cachedRun spec policy before node cache).2.1).2.2 = true := by
  have hspec := cachedRun_spec spec policy before node cache hstab hsound.soundUpTo hconsistent.upTo hinj hwf
  have hkey := stepKey_congr spec policy before after node hfacts hopts
  have hsoundAfter : CacheSoundUpTo spec policy after node
      (cachedRun spec policy before node cache).2.1 := by
    intro m hm entry hget
    have e1 := stepKey_congr spec policy before after m
      (fun i hi => hfacts i (Nat.le_trans hi hm))
      (fun i hi => hopts i (Nat.le_trans hi hm))
    rw [← e1] at hget
    have h1 := hspec.2.2.1 m hm entry hget
    have h2 := spec.run_eq_of_project_eq before after m (fun i hi => hfacts i (Nat.le_trans hi hm))
    rw [← h2]
    exact h1
  have hkeyEq : ∀ (n : Fin (stageChain stages).size), n.val ≤ node.val →
      stepKey spec policy after n (expectedParents spec policy after n) =
        stepKey spec policy after node (expectedParents spec policy after node) →
      stabilizeOutcome policy.stabilize (spec.run after n) =
        stabilizeOutcome policy.stabilize (spec.run after node) := by
    intro n hn heq
    have e1 := stepKey_congr spec policy before after n
      (fun i hi => hfacts i (Nat.le_trans hi hn))
      (fun i hi => hopts i (Nat.le_trans hi hn))
    have heq' : stepKey spec policy before n (expectedParents spec policy before n) =
        stepKey spec policy before node (expectedParents spec policy before node) := by
      rw [e1, hkey]; exact heq
    have hout := hconsistent n node heq'
    have r1 := spec.run_eq_of_project_eq before after n (fun i hi => hfacts i (Nat.le_trans hi hn))
    have r2 := spec.run_eq_of_project_eq before after node hfacts
    rw [← r1, ← r2]
    exact hout
  have hconsistentAfter : KeyConsistentUpTo spec policy after node := by
    intro n₁ n₂ h₁ h₂ heq
    have e1 := stepKey_congr spec policy before after n₁
      (fun i hi => hfacts i (Nat.le_trans hi h₁))
      (fun i hi => hopts i (Nat.le_trans hi h₁))
    have e2 := stepKey_congr spec policy before after n₂
      (fun i hi => hfacts i (Nat.le_trans hi h₂))
      (fun i hi => hopts i (Nat.le_trans hi h₂))
    have heq' : stepKey spec policy before n₁ (expectedParents spec policy before n₁) =
        stepKey spec policy before n₂ (expectedParents spec policy before n₂) := by
      rw [e1, e2]; exact heq
    have hout := hconsistent n₁ n₂ heq'
    have r1 := spec.run_eq_of_project_eq before after n₁ (fun i hi => hfacts i (Nat.le_trans hi h₁))
    have r2 := spec.run_eq_of_project_eq before after n₂ (fun i hi => hfacts i (Nat.le_trans hi h₂))
    rw [← r1, ← r2]
    exact hout
  exact cachedRun_hit_of_soundAt spec policy after node _ hstab hinj hspec.2.2.2.2 hsoundAfter hkeyEq
    hconsistentAfter
    (by rw [← hkey]; obtain ⟨entry, hget, _⟩ := hspec.2.2.2.1 node (Nat.le_refl _); rw [hget]; rfl)

end NeumeCore.Generic
