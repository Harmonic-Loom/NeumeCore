# 宿主契约（HOST_CONTRACTS）

NeumeCore 的内核是**纯函数与纯数据类型**：不读时钟、不发网络、不推理模型、不落盘、不生成随机数。
这些能力通过**函数参数**交给外部实现，也就是本文所说的「宿主」。

这份文档是跨语言移植时的边界清单：内核**没有**替宿主证明的那些前提，逐条写在这里。
它不是 API 参考——函数签名以源码为准；这里记的是**签字画押的义务**。

## 怎么读

每条契约有固定的几块：

- **内核形状**：Lean 里的类型，移植时你的函数必须能接上这个位置；
- **义务**：类型系统表达不了的约束（确定性、覆盖范围、失败语义……）；
- **违反时**：内核会怎样表现——通常是带标签的错误或少见的分支，而不是崩溃；
- **验例**：`vectors.json` 里能观察到这条边界的 suite。

约定：

1. 「必须」= 若做不到，语义不等价；「可换」= 目标语言内部表示自由。
2. `vectors.json` 的 `fixtures` 是**测试替身**，不是生产实现。比如 `testDigest` 只是把底料
   拼成 `"sha:…"` 的字符串。正式实现可以换算法／换 ID 方案；但**回放向量时必须改用
   `*Checks.lean` 里同名 fixture 的行为**，否则记录的 `result` 会对不上。详见
   [PORTING.md](PORTING.md#5-回放向量时fixture-怎么接)。
3. 有些义务在 Lean 里已经写成命题（`ReplayConsistent`、`CacheSound`、`Realizes`、
   `DependencyView.correct`）。命题只覆盖参数化的那部分；其余靠这里的文字与检查套件。

当前基线：675 条向量全部是 `op`/`trace`（`assert` 0），见 [README](../README.md#conformance-vector-导出)
与 [tools/conformance/README.md](../tools/conformance/README.md)。

## 总表

| ID | 能力 | 内核里的形状 | 主要调用方 | 一句话义务 |
| --- | --- | --- | --- | --- |
| HC-01 | `WarpProvider` | `CoordTag → Entry Id → Except ProviderError Warp` | `Transport`、SVS `pins` | 每条日志边给出精确 Warp，失败必须带标签 |
| HC-02 | `PatchIdMinter` | `Nat → Nat → PatchId` | `Workspace.attachPatch(es)`、`Command` | 同 `(seq, idx)` 同 ID；不撞已用/已删 ID |
| HC-03 | digest | `Base → String` | `Resolve`、`PinLifecycle`、`PinTransfer`、`Output`、`Anchor` | 纯函数；同一底料永远同一摘要；容不下「差不多」 |
| HC-04 | `exec` / 重放 | `S → C → Except E (S × C)` | `History.run`、`undo`/`redo`/`restore` | `ReplayConsistent`：重放 resolved 命令与 live 执行同状态 |
| HC-05 | 运行期 probe | `Probe`、`ProbeInput.modelErrors`、`joint` | `PinTransfer.prepare`、`checkedProbe`、`PinBinding.inspectScope` | 现场事实要真、要稳定；没有就 `none`，不许猜 |
| HC-06 | `Anchor.Interpreter` | `key/version/validate/evaluate` | `Anchor.evaluate`、`bind` | 精确按 `(key, version)` 注册；版本不回落 |
| HC-07 | `OutputProducer` | `runDuration`、`runPitch : OutputPacket → Except String OutputPacket` | `runPipeline` | pitch 阶段只消费合并后的 duration；失败走恢复路径 |
| HC-08 | `RenderContext.frameWarp` | `ElemId → OutputPin → Warp` | `Output.merge`、`runPipeline` | 只作本次渲染证据；必须证明整窗等距平移，不落盘 |
| HC-09 | `FactReader` | `input : SvsWorkspace → TrackId → ElemId → Option String` 等 | `Generation.inputOrigins`、`fragmentInputs` | 从传入的历史快照读；读不到返回 `none`，不得改读当前状态 |
| HC-10 | `ComputationView` host | `host`、`project`、`compute` | `DependencyGraph.evaluate`、`StageSpec.host` | `Realizes`：宿主函数 = `compute(project ctx node, parents)` |
| HC-11 | 内容缓存策略 | `CachePolicy` + `KVStore` + `stabilize` | `ContentCache.cachedRun` | 键要覆盖一切能改变结果的输入；命中 = 新鲜重算 |
| HC-12 | channel / stage 策略 | `ChannelSpec`、`CheckPipeline` | `Resolve.runCheck`、`checkedProbe` | 纯回调；阶段次序与短路规则不得改 |
| HC-13 | 窗口渲染与缓存 | `Renderer`、`Cache` | `Windowing.Replay.cachedRender(All)` | `CacheSound`：命中值必须等于同一完整 key 的新鲜渲染 |
| HC-14 | 音高投影 | `Pitch → PitchProjection`、`toMidi?`、`toFrequencyRatio?` | `PinNote.pitch`、绝对音高 pin、宿主渲染与 MIDI 导出 | 精确值留在内核；只有在宿主边界才可换为带参考频率的浮点 Hz/MIDI，且不得回写摘要或历史 |

---

## HC-01 WarpProvider

**内核形状**（`NeumeCore/Temporal/Transport.lean`）：

```lean
abbrev Entry (Id : Type) := Version × List (Op Id)
abbrev WarpProvider (Id CoordTag ProviderError : Type) :=
  CoordTag → Entry Id → Except ProviderError Warp
```

`NeumeCore/Editing/WarpProvider.lean` 的 `FrameContext` 是 tick→frame 提供者的上下文：

```lean
structure FrameContext where
  tempoPairAt : Version → Option (List TempoStep × List TempoStep)  -- 旧/新 tempo 阶梯
  frameRate : Coord
  tpqn : Nat
```

**义务**

- 对每个被请求的 `(coord, entry)` 返回**精确**映射；`Warp` 是分段线性有理映射，
  不能返回浮点近似，不能用「大概」的区间。`:tick` 的 v1 非 ripple 规则由
  `WarpProvider.intent` 定义；`:frame` 经 `tempoPairAt` 复合（`frameOverTick`）。
- 失败用 `ProviderError` 的标签返回（`constructionFailed reason` / `warpProviderRequired`）；
  与「引用自然消失」的 `undefined` 是两回事。provider 失败会中止整个 fold，不会静默丢弃。
- `FrameContext.tempoPairAt v` 返回该版本的前后两份 tempo 阶梯（`TempoStep = Nat × Nat`，
  即 `(tick, milliBpm)`）；合法阶梯须非空、首项 tick 为 0、`milliBpm > 0`、tick 严格递增。
  `frameRate > 0`；缺上下文要显式 `warpProviderRequired`，不能假装恒等映射。
- `forCoord` 的分派规则：`:frame` 轨用 `frame`；`:tick` 轨带 `frameCtx` 时可服务 `:frame`
  （`frameOverTick`），无 `frameCtx` 时 `:tick` 正常、`:frame` 报错。

**违反时**：`Transport.Error.provider` / `.warpProviderRequired` / `.invalidLog`，
或带 `WarpConstructionError` 的原因；后续 anchor 运输得到 `undefined` 或错误而非默默改位置。

**验例**：`WarpProvider` 48、`Temporal` 95（`op`+`trace`）。

## HC-02 PatchIdMinter

**内核形状**（`NeumeCore/Editing/Workspace.lean`）：

```lean
abbrev PatchIdMinter := Nat → Nat → PatchId
def defaultPatchIdMinter : PatchIdMinter := fun seq idx => s!"Patch_{seq}_{idx}"
```

**义务**

- 纯函数：同样的 `(seq, idx)` 永远给出同一个 `PatchId`。`seq` 来自 Workspace 的
  `nextPatchSeq`，`idx` 是同一批内的下标。若你的 ID 方案依赖随机数/全局计数器，
  它必须发生在**生成 resolved 命令**的那一步并被记录；重放时不能重新抽签。
- 结果不得与所属 Track 的已有 ID、同批重复 ID、或 `seenPatchIds`（含已删除的墓碑）冲突；
  内核用 `Track.reservePatches` / `validateNewPatches` 检查，冲突会返回
  `duplicatePatchId`，不会替你换一个。
- 默认铸造器只保证**同一 Workspace 的 Track 内**唯一。跨 Workspace 的持久引用要由宿主
  额外给出 Workspace 身份（见 `docs/ARCHITECTURE.md` / `Track.lean` 的注释）。

**违反时**：`WorkspaceError.trackInvalid ...` 包裹 `TrackError.duplicatePatchId` 等；
`resolved` 重放不一致会在 undo/redo/snapshot 恢复时暴露（见 HC-04）。

**验例**：`Workspace` 52、`History` 47、`PinLifecycle` 33 等。

## HC-03 digest

**内核形状**：凡是写成 `digest : Base → String` 的参数都是这个契约，例如
`Resolve.runCheck digest ws channels`、`PinLifecycle.adjudicate digest ...`、
`PinTransfer.prepare digest ...`、`Output.merge digest packet pins ...`、
`Anchor` 的输出实例由 `outputAnchorRegistry digest` 创建。

**义务**

- 纯函数：同一底料永远得到同一字符串；跨进程/跨版本/跨机器不能漂移
  （`baseDigest` 会进工程、快照与历史）。
- `Base` 由内核构造：例如 `ScoreRegionV1` 由 `deriveScoreRegionV1` 得出（只含轨道、音符身份
  与 `note_tick` 约定）；输出那边是 `OutputBase`。宿主只做摘要，**不要**自行比较更少或更多字段。
- 比较是精确字符串 `==`。碰撞概率必须可接受；算法自由，可换成 BLAKE3 / SHA-256 / xxh3 等，
  但序列化必须是稳定的规范形式。
- 摘要与容差是两件事：`acceptsFrames` 的逐帧容差检查不能替代摘要；摘要失配仍是硬失败
  （见 H9）。

**违反时**：`CheckEntryKind.conflict expected actual` / `Verdict.failed`；
Pin 层返回 `.baseChanged` 等标签；Output 层 `.baseChanged` 或
`.outputContextChanged`；Anchor 层 `evidence` 变为 `changed`/`rejected`，不静默通过。

**验例**：`Resolve` 22、`PinTransfer` 71、`PinLifecycle` 33、`Output` 36。
回放时注意 HC 开头约定 2：向量里的 `testDigest` 是 fixture。

## HC-04 exec / ReplayConsistent

**内核形状**（`NeumeCore/Editing/History.lean`、`HistoryLaws.lean`）：

```lean
-- History.exec : S → C → Except E (S × C)
def ReplayConsistent (exec : S → C → Except E (S × C)) : Prop :=
  ∀ s cmd s' resolved,
    exec s cmd = .ok (s', resolved) →
    ∃ resolved', exec s resolved = .ok (s', resolved')
```

**义务**

- 确定性：`exec s cmd` 的结果只由 `(s, cmd)` 决定。失败不产生半写状态：
  `History.run` 会把它包成 `.execFailed e`，历史原样不动。
- `exec` 成功时返回 `(s', resolved)`；把 `resolved` 当作 cmd 在**原始状态**上再跑一遍，
  必须得到同一个 `s'`。这就是 `ReplayConsistent`，也是 undo / redo / snapshot restore /
  squash 后物化的基础（这些路径都会重放已记录的命令）。
- SVS 的命令实例是 `Command.executeReplay minter`；它有
  `Command.execute_idempotent` 与 `Command.executeReplay_replayConsistent` 两条定理。
  换语言时这两条就是你的单元测试目标；`minter` 一旦自定义，也要满足 HC-02。

**违反时**：不会立刻报错，而是 undo 后状态不同、恢复后 `present` 漂移、重放历史与 live
执行分叉——这是最危险的一类沉默失败。

**验例**：`History` 47、`Workspace` 52（含 11 种命令的重放）、各 pin/gesture 套件。

## HC-05 运行期 probe 事实

**内核形状**：

```lean
-- NeumeCore/SVS/PinTransfer.lean
abbrev Probe := SvsWorkspace → TrackId → ElemId → Option Pronunciation
structure Pronunciation where
  dictionary : String
  phonemes : List String
-- NeumeCore/SVS/PinLifecycle.lean
structure ProbeInput where
  modelErrors : List String := []
-- NeumeCore/Generic/PinBinding.lean（scope 的联合判定）
joint : Context → List (Target × Payload × Position) → Except Conflict Unit
```

**义务**

- `Probe` 返回**传入快照**上的读音事实：`none` 表示拿不到——调用方转成
  `correspondenceUnavailable`，不能就近猜一个；`some` 时 `phonemes` 的顺序就是
  unit/member 的依据，且与原/现读音的比较是精确的（不同即 `correspondenceMismatch`）。
- `probe.modelErrors` 是模型 probe 已经得到的错误列表；`checkedProbe` 会全部收进
  `CheckOutcome.failed` 的 `.model` 条目，不短路也不丢顺序。
- `joint` 只在所有 binding 都已 `matched` 后被调用，收到的是按输入顺序的
  `(target, payload, resolvedPosition)` 三元组；返回 `.error reason` 得到 `conflict reason`，
  `.ok ()` 得到 `applicable`；任一 binding 未通过时 `joint` 根本不会被调用（`.blocked`）。
- 这些回调都是纯的：同一快照同一结果。不得把运行时结论写回静态裁决（H5）。

**验例**：`PinTransfer` 71、`PinLifecycle` 33、`PinBinding` 17、`Anchor`/`GridAnchor`。

## HC-06 Anchor.Interpreter

**内核形状**（`NeumeCore/Generic/Anchor.lean`）：

```lean
structure Description (Capture : Type) where
  interpreter : String
  version : Nat
  capture : Capture
structure Interpreter (Capture Context Outcome : Type) where
  key : String
  version : Nat
  validate : Capture → Except String Unit
  evaluate : Capture → Context → Outcome
```

**义务**

- `Description` 只含纯数据（可 Repr、可快照），不含闭包或会话；`bind` 把
  `(registry, description)` 解析成运行时 `Closure`，`evaluate` 立刻在给定上下文运行。
- 注册表必须对每个 `(key, version)` **恰好一个**解释器：缺 → `.missingInterpreter`；
  版本不支持 → `.unsupportedVersion`（**绝不**回落到同 key 的其它版本）；重复 →
  `.duplicateInterpreter`；`validate` 失败 → `.invalidCapture key version detail`。
- `validate` 只回答捕获本身是否合法（如负容差、形状不匹配）；`evaluate` 只依赖
  `capture` 与本次 `Context`，不得读外部可变状态。版本是语义的一部分：改规则要升版本。
- 领域实例：`scoreRegionV1`、`phonemeCorrespondenceV1`、`modelOutputBaseV1`（SVS 的
  三个 first-class 实例）以及二维 `GridAnchor`。`OutputAnchor` 的 `digest` 与
  `feature` 容差分支也走这套解释器注册。

**违反时**：`Generic.Anchor.Error` 的四种标签；证据 `Evidence` 保持原始位置与失败原因，
不会伪装成「变化」。

**验例**：`Anchor` 25、`GridAnchor` 24、`PinLifecycle` 33。

## HC-07 OutputProducer

**内核形状**（`NeumeCore/SVS/OutputPipeline.lean`）：

```lean
structure OutputProducer where
  runDuration : Except String OutputPacket
  runPitch : OutputPacket → Except String OutputPacket
```

**义务**

- 调用顺序固定：`runDuration` 的结果先经 `merge` 合并 duration pins，再把**合并后的**
  `afterDur` 传给 `runPitch`；`runPitch` 必须读取这个 `afterDur`（不能保留一份合并前的副本）。
- `runDuration` 失败直接成为管线失败；`runPitch` 的 `.error reason` 不抹掉 duration：
  内核设置 `channel := .pitch`、`values := .pitch []`、`available := false`，追加
  `.model / .modelFailed reason`，保留 duration 的 `projections`，随后仍执行 pitch 阶段
  `merge`（投影表为空）。H11。
- 产物是 `OutputPacket` 纯值；同输入同输出（无隐藏可变状态）。`runPitch` 的输入含
  duration 的投影与 entries；不要通过闭包读取外部可变缓存以外的世界。

**违反时**：`Except String` 错误进入上述恢复路径；若返回的 packet 字段不合法，
后续 `merge`/`acceptsFrames` 会以 `.conflict` 等标签拒绝。

**验例**：`Output` 36（`D05l`/`D05m`/`D05af` 等）。

**泛化入口**：`ModelStage`（`channel : String`、`run`、`emptyValues`）列表通过 `runModelStages` 交给
`Generic.runChain` 执行，每阶段的 pin 由 `pinsByChannel` 提供、阶段投影/校验/写回由 `stages` 参数中的
`OutputStageSpec` 提供。规则对任意有序列表一致：首阶段失败返回 `.error`；非首阶段 `s` 失败保留上游
已合并投影，写入 `s` 通道的 `.modelFailed` 条目并置 `available := false`、执行 `s` 阶段 `merge`，随后停止
不再调用后续阶段生产者。默认 `runPipeline` 对应两元素 `defaultModelStages` 列表，它与
`runModelStages` 的等价性由 `Instances/OutputStageChainLaws.runModelStages_default_eq_runPipeline` 证明。`OutputStageSpec` 也是
宿主扩展接口：投影、校验、写回、特征容差（`featureAccepts`/`validateFeature`）与 `upstreamBlockers`
均由实例回调提供，未注册通道在投影或校验时返回 `.unknownChannel` 标签错误。

## HC-08 RenderContext.frameWarp

**内核形状**（`NeumeCore/SVS/OutputCore.lean`）：

```lean
structure RenderContext where
  frameWarp : ElemId → OutputPin → Warp := fun _ _ => .identity
```

**义务**

- 它**只用于本次渲染**：由宿主在调用 `merge` / `runPipeline` 时传入；不随工程保存，
  不从 Pin 的 `feature` 推导，也不得自动调用 `outputRepatch` 去刷新锚（H9）。
  恢复后由宿主重新提供。
- `frameWarp` 的 `Warp` 必须证明整个参考帧窗的**等距平移**：`acceptsFrames` 的
  `coversTranslation` 要求 `.identity` 只对应 `delta = 0`；`.pieces` 必须从
  `reference.startFrame` 起无缺口、无重叠地覆盖到 `reference.endFrame`，每段
  `newStart = oldStart + delta`、`newStop = oldStop + delta`（`delta` 是观测起点差）。
  有缺口、重叠、需要重采样/变速，都拒绝（D05ad 三条）。
- 平移不豁免摘要或容差：摘要错、容差外仍拒绝（D05ae）。

**违反时**：输出合并产生条目（`entries` 非空，类型多为 `baseChanged` 等）；不会悄悄
把 pin 值改写成新帧。

**验例**：`Output` 36（`D05ac`–`D05ae`、`D05u`–`D05z`、`D05aa`）。

## HC-09 FactReader

**内核形状**（`NeumeCore/SVS/PinTransfer.lean`）：

```lean
structure FactReader where
  input : SvsWorkspace → TrackId → ElemId → Option String := fun _ _ _ => none
  seed  : NodeId → String → Option Nat := fun _ _ => none
```

**义务**

- `input` 在**传入的快照**上读取某 `(track, note)` 的当前摘要，`seed` 读取某节点某 stage
  的种子；它们只在 `Generation.inputOrigins` / `fragmentInputs` / `factOrigin` 的
  来源追踪里使用。读不到返回 `none`（→ `Origin.unavailable`），不得退回去读
  `session.history.present` 或进程全局状态。
- 返回值用于和 `Fact.input`/`Fact.seed` 中记录的摘要/数值比较：一致时由
  `archive.origin` 给出 `changedAt` / `baseline` 的来源戳（`.output` 类事实固定是
  `derived`）；不一致是 `mismatch`，读不到是 `unavailable`。
- 这两种回调只是报告来源，不参与「意图是否仍有效」的裁决——不要把来源信息塞回
  身份底料（见 H9、H10）。

**验例**：`PinTransfer` 71（`Generation.*`、`factOrigin` 等）。

## HC-10 ComputationView 的宿主函数

**内核形状**（`NeumeCore/Generic/ComputationView.lean`、`Protocol.lean`）：

```lean
structure ComputationView (g : DependencyGraph) (Context Facts Value : Type) where
  project : Context → Fin g.size → Facts
  compute : Fin g.size → Facts → List Value → Value

def Realizes (view : ComputationView g C F V)
    (host : Fin g.size → C → List V → V) : Prop :=
  ∀ node context parents,
    host node context parents = view.compute node (view.project context node) parents

structure DependencyView {State Intent : Type}
    (spec : ApplicabilitySpec State Intent) (Facts : Type) where
  project : State → Intent → Facts
  accepts : Facts → Intent → Bool
  correct : ∀ s i, accepts (project s i) i = true ↔ spec.applicable s i
```

**义务**

- 能读完整上下文的 `host` 函数不得偷读未声明输入：它只能使用 `project` 出的事实与父结果，
  等式 `Realizes` 必须成立。否则 DAG 的无变化保持定理不适用（失效集合会不可靠）。
- `DependencyView.accepts` 必须与外部适用性语义 `spec.applicable` 等价（`correct`）；
  `bind` 保存 `(intent, project s intent)`，`check` 先比事实精确相等，再调用 `accepts`：
  事实变先报 `baseChanged`；事实不变但不可适用报 `inapplicable`；否则 `accepted`。
- `StageSpec` 的 `project`、`produce`、`check` 是同一类宿主回调；`StageSpec.host` 已自动满足
  `Realizes`（`StageGraphLaws`）。`Candidate.verify` 的检查器不得被绕过。

**违反时**：DAG 仍会跑，但「未受影响的节点结果保持」之类的定理前提失效——这是
证明义务，不是运行时会抛的错。`vectors.json` 的 `Generic` 61 条是算例级验证。

## HC-11 内容缓存策略、KVStore、stabilize

**内核形状**（`NeumeCore/Generic/ContentCache.lean`）：

```lean
structure CachePolicy (stages : Nat)
    (Context Facts Value Issue Opts Key : Type) where
  implId : Fin (stageChain stages).size → String
  digestFacts : Facts → Key
  digestValue : Value → Key
  digestIssues : List Issue → Key
  projectOpts : Context → Fin (stageChain stages).size → Opts
  digestOpts : Opts → Key
  stabilize : Value → Value := id

structure KVStore (Key Value : Type) where
  entries : List (Key × Value) := []
```

**义务**

- `StepKey` 必须覆盖一切能改变结果的输入：`implId`（实现版本）、`digestFacts`（事实投影）、
  `parentDigests`（父产物）、`digestOpts`（白名单选项）。运行时选项（worker、session 等）
  不进入键——不要把非确定的东西掺进去。
- `implId` 必须随实现版本改变（GA61 的 v1→v2 检查）；`projectOpts` 只选白名单选项。
- `stabilize` 把运行时句柄/arena 张量转成自包含的纯值；它必须纯、确定，并且不能改变
  语义值。缓存命中与新鲜重算必须给出同一表示：这就是 `CacheSound`（`ContentCacheLaws`）。
- `KVStore` 的三项操作语义（`get` 取首条匹配、`put` 把新值放前面并移除同键旧条目）
  可换成 ETS / 数据库 / 对象存储，但 `BlobRef.storeId` 的作用域与 `hydrate` 的
  storeId 校验必须保留：ref 指向别的 store 或 blob 已驱逐 → `missingBlob` → 按 miss 重算。

**违反时**：陈旧结果被当缓存命中（不会报错，但结果错）；`hydrate` 缺失 blob 时
`.error (.missingBlob ref)`，`cachedStep` 走 `storeFresh`。

**验例**：`Generic` 61 的 GA56–GA61，`Windowing` 20 的 `D02p`–`D02t`。

## HC-12 channel 与 stage 策略

**内核形状**（`NeumeCore/Generic/CheckEngine.lean`、`CheckPipeline.lean`）：

```lean
structure ChannelSpec (Ctx Payload Base ProjErr Node Port Val : Type) where
  resolveStage : ResolveStage := .static
  projection : Ctx → EditPatch Payload → Except ProjErr Base
  target : EditPatch Payload → Payload → List (PortRef Node Port × Val)

structure CheckPipeline (Resolved Value Issue LowerError : Type) where
  staticIssues : Unit → List Issue
  resolve : Unit → Except Issue Resolved
  lower : Resolved → Except LowerError Value
  lowerIssue : LowerError → Issue
  identityIssues : Unit → List Issue
  modelIssues : Value → List Issue
```

**义务**

- `ChannelSpec.projection` 对 `.static` channel 给出新鲜底料；`.probe` 阶段内核**不调用**
  `projection`，直接放行 payload（H5）——不要把 probe 的运行时判定写回静态阶段。
  `resolveStage` 决定哪类 channel。
- `target` 按顺序给出 `(PortRef, Val)` 绑定；同端口后写覆盖前写，端口键按遍历顺序折叠。
- `CheckPipeline` 的阶段次序与规则不可改：`staticIssues` 非空 → 只返回它；
  `resolve` 失败 → 只返回该 issue；`lower` 失败 → `lowerIssue err :: identityIssues ()`
  （**仍要**收 identity）；`lower` 成功 → `modelIssues value ++ identityIssues ()`。
  全空才 `passed value`。不短路/不重排/不去重的义务由 `CheckPipelineLaws` 命题给出。
- 这些回调都必须纯且确定；同一输入得到同一输出。领域 channel 注册表
  （`lyric`、`pitch`、`fanout`、`probe_pin`、`broken` 等）是宿主扩展，不由内核写死。
- Pin/曲线通道同理走 `Generic/CurveChannel.lean` 的 `Spec` 注册表（SVS 实例为 `SvsCurveSpec`，见
  `Instances/PitchCurve.lean`、`Instances/DurationCurve.lean`、`Instances/ScalarCurve.lean`）：
  通道 `id` 是字符串，重复 `id` 报 `duplicateChannel`、未注册报 `unknownChannel`、无匹配载荷报
  `unsupportedPayload`；每个实例自带 `describe`、`deriveBase`、`expressible`、`redirect`、`lower`、
  `mergeBucket`、`projectFrames` 回调，内核 `PinLifecycle` 不硬编码列举具体通道或 payload 构造子。
  `PinTransfer` 的点列移植另用 `codecs : List PointKind.Codec` 注册编解码器。

**验例**：`Resolve` 22、`PinLifecycle` 33、`Output` 36。

## HC-13 Windowing.Replay 的渲染器与缓存

**内核形状**（`NeumeCore/SVS/Windowing.lean`）：

```lean
structure RenderKey (Inputs Noise : Type) where
  inputs : Inputs
  noise : Noise
abbrev Renderer (Inputs Noise Artifact : Type) := RenderKey Inputs Noise → Artifact
abbrev Cache (Inputs Noise Artifact : Type) := RenderKey Inputs Noise → Option Artifact
def CacheSound (render : Renderer ...) (cache : Cache ...) : Prop :=
  ∀ key artifact, cache key = some artifact → render key = artifact
```

**义务**

- `inputs` 必须是全部确定性输入，`noise` 显式包含全部随机性；渲染器不能读隐藏环境或
  第二个随机源。同一 key 必须得到同一 artifact。
- `Cache` 只读：命中即相当于同 key 的新鲜渲染（`CacheSound`）；不得为了「命中」返回
  另一个输入的组合。

**验例**：`Windowing` 20。

---

## HC-14 音高投影到 MIDI / 频率

**内核形状**（`NeumeCore/SVS/Pitch.lean`）：

```lean
inductive Pitch where
  | midi (semitones : Coord)
  | ratio (ratio : Coord)

inductive PitchProjection where
  | midi (semitones : Coord)
  | frequencyRatio (ratio : Coord)

def Pitch.exact : Pitch → PitchProjection
```

**义务**

- `Pitch.midi` 是精确半音坐标：整数 MIDI 音号直接放入，N-TET 步进用
  `12 * step / N` 表达；`Pitch.ratio` 是相对参考频率（1/1）的精确频率比，比例来自纯律、
  五度相生律等系统。需要构造校验时用 `Pitch.ofRatio` / `Pitch.ofEdo`；公开构造器本身
  不承担业务范围校验，宿主不能把未校验值当作合法工程数据写回。
- `Pitch.exact` 与 `toMidi?` / `toFrequencyRatio?` 只在对应精确域返回值；无法精确投影的
  一侧是 `none`。`Pitch -> Hz` 或 `ratio -> MIDI key` 需要参考频率、对数/指数与浮点，
  只能在宿主或声学引擎边界完成，结果不得写进 `PinNote`、pin payload、History 或摘要。
- MIDI 是交换投影，不是内部真值。把 `Pitch.ratio` 导出成普通 MIDI key number 是有损的；
  导出器必须使用 MTS / pitch bend 等真音高编码，或显式告知调用方舍入/损失。
- 模型输出的 `OutputCore` pitch 仍是帧域 MIDI 投影（`[0,127]` 校验）；宿主在进入模型前
  把 `Pitch` 投影成模型所要求的 MIDI/Hz。该输出投影不反向约束乐谱音高类型。

**验例**：`Pitch` 14（`PitchChecks`）。

---

## 不是内核契约的「调用方回调」

下面这些也出现在 API 签名里，但它们是可替换的观察/扩展点，内核不规定其语义，
移植时按调用场景实现即可：

- `Annotation.status annotation available`：`available : Ref → Bool` 由调用方回答引用是否
  仍可解析；`some`/`none` 的判断规则在调用方。
- `PinTransfer.compareStates … observe : SvsWorkspace → Value`、
  `compareObservations … observe`、`PinLifecycle.projectIntent …` 等投影函数：
  内核只负责按给定函数比较。
- `PinBinding.Adapter` 的 `align / project / accepts / applicable / artifactKey`、
  `Intervention` 的 `interpret` 等：实例可以自带领域规则；它们被向量里的 fixture
  固定时才成为测试断言的一部分。
- `PinTransfer.Fragment.selects` 等纯过滤谓词。

## 对应的证明义务（Lean 命题）

| 命题 | 位置 | 含义 |
| --- | --- | --- |
| `History.ReplayConsistent exec` | `Editing/HistoryLaws.lean` | HC-04 的形式化 |
| `CacheSound render cache` | `SVS/Windowing.lean` | HC-13 的形式化 |
| `ComputationView.Realizes view host` | `Generic/ComputationView.lean` | HC-10 的形式化 |
| `DependencyView.correct` | `Generic/Protocol.lean` | HC-10 的适用性等价 |
| `Command.execute_idempotent` | `Editing/WorkspaceLaws.lean` | HC-04 的 SVS 实例 |
| `Command.executeReplay_replayConsistent` | `Editing/WorkspaceLaws.lean` | 同上，`ReplayConsistent` 包装 |

移植时**不需要**把证明搬过去，但这些命题是你应当写测试或用类型系统保证的性质。

## 数据型输入（不是回调，但同样有语义）

有些「宿主输入」是纯数据而不是函数，这里也列出以免漏掉：

- `Workspace` 的 `tpqn`、`frameRate : Option Coord`、`timeSigs`；
- `voicebankDigest`、`phonologyDigest : Option String`（进入 `PinBase` 的派生）；
- tempo 阶梯 `List TempoStep`（合法性见 HC-01）；
- `SvsExtras` 等工程扩展数据——它们参与 `semanticsImplemented` 等判断，必须如实序列化；
- `History` 的 `checkpointInterval`、`maxEdges` 与 `NodeId` 单调性由内核维护，宿主只初始化。

## 与向量和测试替身的关系

- `vectors.json` 的每条向量有 `fixtures` 名字。那些是 **test doubles**：例如 `testDigest`
  固定成某字符串拼接、`defaultPatchIdMinter` 固定成 `Patch_<seq>_<idx>`。它们让
  `result`/`expect` 是可比较的确定值，并不要求你的正式实现也这么算。
- 要让**同一份**向量在你的实现上回放，回放 harness 必须能按名字注入这些 fixture 的
  **等价物**（实现见 `*Checks.lean` 顶部的 `fixtures`/同名字段）；正式运行再用你的
  生产实现替换。回放驱动器 [tools/conformance/replay.py](../tools/conformance/replay.py)
  的 `FIXTURES` / `ctx.fixtures` 就是给这个用的。
- 向量只在采样场景上验证契约；`ReplayConsistent`、`CacheSound`、`Realizes` 这类
  全称命题，参考实现的证明是**设计论证**，目标语言应补自己的测试。
