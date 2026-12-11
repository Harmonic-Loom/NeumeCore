import NeumeCore.Generic.StageGraph

/-!
# 内容寻址缓存与 Pure-FP 执行契约

参考 OrchidStratum：节点缓存键由实现身份、投影事实摘要、父节点产物摘要及
白名单选项摘要共同决定；Meta Store 记录脱水后的产物引用，Blob Store 保存实际负载。
命中前必须确认全部引用仍然存活；执行后先经调用方稳定化函数再入库，
避免推理 arena 释放后留下悬空张量引用。运行时选项（worker、session 等）不进入缓存键。
-/
set_option autoImplicit false

namespace NeumeCore.Generic

/-- 内容寻址引用；`storeId` 区分多会话/多租户存储。 -/
structure BlobRef (Key : Type) where
  storeId : String
  hash : Key
  deriving Repr, DecidableEq

/-- 步骤缓存键：实现身份 + 投影事实摘要 + 父节点产物摘要 + 白名单选项摘要。 -/
structure StepKey (Key : Type) where
  impl : String
  factsDigest : Key
  parentDigests : List Key
  optsDigest : Key
  deriving Repr, DecidableEq

/-- 纯函数键值仓库参考实现；宿主可替换为 ETS、数据库或对象存储适配器。 -/
structure KVStore (Key Value : Type) where
  entries : List (Key × Value) := []
  deriving Repr, DecidableEq

namespace KVStore

variable {Key Value : Type} [DecidableEq Key]

def get (store : KVStore Key Value) (key : Key) : Option Value :=
  (store.entries.find? (fun entry => entry.1 == key)).map Prod.snd

/-- 新值前置并移除同键旧条目；不驱逐任何其他键。 -/
def put (store : KVStore Key Value) (key : Key) (value : Value) : KVStore Key Value :=
  ⟨(key, value) :: store.entries.filter (fun entry => entry.1 != key)⟩

def contains (store : KVStore Key Value) (key : Key) : Bool :=
  (store.get key).isSome

end KVStore

/-- 脱水后的节点输出：已验证值以内容引用保存，被拒绝的候选只保留问题列表。 -/
inductive DehydratedOutcome (Key Issue : Type) where
  | verified (ref : BlobRef Key)
  | rejected (issues : List Issue)
  deriving Repr, DecidableEq

/-- Meta Store 条目：记录步骤键与脱水后的输出。 -/
structure MetaEntry (Key Issue : Type) where
  key : StepKey Key
  output : DehydratedOutcome Key Issue
  deriving Repr, DecidableEq

/-- 会话级缓存状态；跨多次求值复用。 -/
structure CacheState (Key Value Issue : Type) where
  storeId : String := "default"
  metaStore : KVStore (StepKey Key) (MetaEntry Key Issue) := {}
  blobs : KVStore Key Value := {}

inductive CacheError (Key : Type) where
  | missingBlob (ref : BlobRef Key)
  deriving Repr, DecidableEq

/-- 输出内容的缓存指纹。 -/
def outcomeDigest {Value Issue Key : Type}
    (digestValue : Value → Key) (digestIssues : List Issue → Key) :
    StageOutcome Value Issue → Key
  | .ok verified => digestValue verified.value
  | .error issues => digestIssues issues

/-- 将已验证值规范化为稳定表示；命中与未命中返回同一表示。 -/
def stabilizeOutcome {Value Issue : Type} (stabilize : Value → Value) :
    StageOutcome Value Issue → StageOutcome Value Issue
  | .ok verified => .ok ⟨stabilize verified.value⟩
  | .error issues => .error issues

/-- 稳定化并脱水：先经 `stabilize` 把运行时句柄/arena 张量转为自包含纯值，再哈希入库。 -/
def dehydrate {Value Issue Key : Type} [DecidableEq Key]
    (storeId : String) (stabilize : Value → Value) (digestValue : Value → Key)
    (blobs : KVStore Key Value) (outcome : StageOutcome Value Issue) :
    KVStore Key Value × DehydratedOutcome Key Issue :=
  match outcome with
  | .error issues => (blobs, .rejected issues)
  | .ok verified =>
      let stable := stabilize verified.value
      let hash := digestValue stable
      (blobs.put hash stable, .verified ⟨storeId, hash⟩)

/-- 水合：引用指向的 blob 已逐出时返回显式错误，交由上层按 miss 重算。 -/
def hydrate {Value Issue Key : Type} [DecidableEq Key]
    (storeId : String) (blobs : KVStore Key Value) :
    DehydratedOutcome Key Issue → Except (CacheError Key) (StageOutcome Value Issue)
  | .rejected issues => .ok (.error issues)
  | .verified ref =>
      if ref.storeId != storeId then .error (.missingBlob ref)
      else
        match blobs.get ref.hash with
        | some value => .ok (.ok ⟨value⟩)
        | none => .error (.missingBlob ref)

/-- 内容缓存策略：只有 `projectOpts` 选出的选项参与键计算，运行时选项天然隔离。 -/
structure CachePolicy (stages : Nat) (Context Facts Value Issue Opts Key : Type) where
  implId : Fin (stageChain stages).size → String
  digestFacts : Facts → Key
  digestValue : Value → Key
  digestIssues : List Issue → Key
  projectOpts : Context → Fin (stageChain stages).size → Opts
  digestOpts : Opts → Key
  stabilize : Value → Value := id

/-- 派生节点缓存键。 -/
def stepKey {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue)) : StepKey Key :=
  { impl := policy.implId node
    factsDigest := policy.digestFacts (spec.project ctx node)
    parentDigests := parents.map (outcomeDigest policy.digestValue policy.digestIssues)
    optsDigest := policy.digestOpts (policy.projectOpts ctx node) }

/-- 未命中时执行结果稳定化、脱水并写入 Meta/Blob 两级存储。 -/
def storeFresh {stages : Nat} {Context Facts Value Issue Opts Key : Type} [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue)
    (fresh : StageOutcome Value Issue) :
    StageOutcome Value Issue × CacheState Key Value Issue × Bool :=
  let d := dehydrate cache.storeId policy.stabilize policy.digestValue cache.blobs fresh
  let key := stepKey spec policy ctx node parents
  (stabilizeOutcome policy.stabilize fresh,
    { cache with blobs := d.1, metaStore := cache.metaStore.put key ⟨key, d.2⟩ },
    false)

/-- 单步缓存查找：命中且 blob 存活则直接复用，否则执行节点函数、稳定化并脱水入库。 -/
def cachedStep {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (parents : List (StageOutcome Value Issue))
    (cache : CacheState Key Value Issue) :
    StageOutcome Value Issue × CacheState Key Value Issue × Bool :=
  let key := stepKey spec policy ctx node parents
  let fresh := Candidate.verify (spec.check node) (spec.produce node (spec.project ctx node) parents)
  match cache.metaStore.get key with
  | some entry =>
      match hydrate cache.storeId cache.blobs entry.output with
      | .ok outcome => (outcome, cache, true)
      | .error _ => storeFresh spec policy ctx node parents cache fresh
  | none => storeFresh spec policy ctx node parents cache fresh

/-- 带缓存的链式求值：按拓扑序先求父节点，再执行单步缓存查找。 -/
def cachedRun {stages : Nat} {Context Facts Value Issue Opts Key : Type}
    [DecidableEq Facts] [DecidableEq Key]
    (spec : StageSpec stages Context Facts Value Issue)
    (policy : CachePolicy stages Context Facts Value Issue Opts Key)
    (ctx : Context) (node : Fin (stageChain stages).size)
    (cache : CacheState Key Value Issue) :
    StageOutcome Value Issue × CacheState Key Value Issue × Bool :=
  if h : 0 < node.val then
    let (prev, cache1, _) := cachedRun spec policy ctx ⟨node.val - 1, by omega⟩ cache
    cachedStep spec policy ctx node [prev] cache1
  else
    cachedStep spec policy ctx node [] cache
termination_by node.val
decreasing_by omega

end NeumeCore.Generic
