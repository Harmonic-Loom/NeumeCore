# 架构：十一层语义与它们的依赖方向

NeumeCore 不是"一个算法库"，而是一叠**单向依赖的语义层**。每一层只回答一个问题，
且只允许向下依赖。理解这张图，比读完全部 2 万行更快建立正确的心智模型。

## 源码位置

`NeumeCore/Temporal/` 对应 L0–L1，`NeumeCore/Editing/` 对应 L2–L3，
`NeumeCore/SVS/` 对应 L4–L6。各层定义及其 `*Laws.lean` 证明放在一起；
`*Checks.lean` 集中在 `NeumeCore/Checks/`，基础坐标与 Warp 检查仍在 `Main.lean`。
公共协议与编排位于 `NeumeCore/Generic/`，具体实现和兼容性证明位于 `NeumeCore/Instances/`。
这些目录用于按职责导航，不改变下述依赖约束。

声明命名空间不随目录迁移改变；统一入口仍是 `import NeumeCore`。
直接导入子模块需使用新路径，例如 `import NeumeCore.Editing.History`。

## 分层依赖图

```text
                         ┌──────────────────────────────┐
   L6 运行时与手势         │  RuntimeSpec      Gestures    │
                         └───────────────┬──────────────┘
                                         │
                         ┌───────────────▼──────────────┐
   L5 干预与输出           │  Pin   PinLifecycle   Output  │
                         └───────────────┬──────────────┘
                                         │
                         ┌───────────────▼──────────────┐
   L4 语音学               │  Syllable  Windowing  Refs    │
                         └───────────────┬──────────────┘
                                         │
                         ┌───────────────▼──────────────┐
   L3 编辑历史             │ History Track Workspace       │
                         │ Command  Resolve              │
                         └───────────────┬──────────────┘
                                         │
                         ┌───────────────▼──────────────┐
   L2 宿主接口             │  WarpProvider                 │
                         └───────────────┬──────────────┘
                                         │
                         ┌───────────────▼──────────────┐
   L1 时间映射             │ Warp  Op  Space  Anchor  Transport │
                         └───────────────┬──────────────┘
                                         │
                         ┌───────────────▼──────────────┐
   L0 精确时间             │  Coord   Types                │
                         └──────────────────────────────┘
```

**铁律：箭头只能向下。** 下层不知道上层的存在。这张图描述既有时间线/SVS 实例；
新公共协议不要求任意本体状态都能降解为时间区间。

## 公共架构扩展

`Generic/Protocol` 与 `Generic/DependencyGraph` 是独立于上述领域层的公共协议与依赖计算基础，
不导入音符、音素或工作区。`Instances/ScoreAdapter` 桥接现有 score 身份；
`Instances/BodyModel` 用两种无音符的状态表示检验协议。实例依赖公共层，公共层不依赖实例。
现有 checkedProbe、批量重签计划和输出两阶段级联已复用公共编排并证明行为保持；输出级联已接入固定 DAG 求值器，领域恢复策略位于 `SVS/OutputPipeline`。完整边界见
[GENERIC_ARCHITECTURE.md](GENERIC_ARCHITECTURE.md)。

## 每层解决什么问题

`Generic/ComputationView` 连接上下文事实投影与 DAG 求值；变化集合来自投影比较，
不依赖编辑类型矩阵。宿主通过 `Realizes` 证明没有绕过投影读取影响结果的事实后，
可继承未受影响结果保持定理。意图适用性继续由独立的 `DependencyView` 处理。
`Generic/Artifact` 区分候选产物与经门禁提升的已验证产物；`Generic/StageGraph` 将任意固定数量的
计算阶段与独立 `Result` 节点组成 `0 → 1 → … → n` 链并复用 `ComputationView` 保持定理；
`DependencyGraph.evaluateAll` 提供与参考递归求值逐点等价的单遍拓扑求值；
`Generic/CheckEngine` 承载与 `Workspace` 解耦的两阶段检查引擎；
`Generic/ContentCache` 提供面向 Pure-FP Runner 的通用内容寻址缓存契约（`StepKey` / `BlobRef` / `cachedRun`）。

### L0 精确时间 —— `Coord.lean`、`Types.lean`

所有坐标是有理数的规范形式。这一层存在的唯一理由是**禁止浮点进入编辑语义**：
浮点在复合映射后必然漂移，而漂移会让"用户没改任何东西"的编辑产生假冲突。

### L1 时间映射 —— `Warp.lean`、`Op.lean`、`Space.lean`、`Anchor.lean`、`Transport.lean`

- `Warp`：分段严格线性映射，支持点传输、偏复合、形式逆与区间映射（`Ok / Clip / Undefined`）。
- `Op` / `Space`：六种编辑操作作用在**带永久墓碑的线性版本空间**上。
- `Anchor`：三类锚的封闭代数——锚是"用户钉住的东西"，必须能在映射下被运输。
- `Transport`：日志运输，把历史里的操作搬到新坐标系。

### L2 宿主接口 —— `WarpProvider.lean`

`tick` 与 `frame`（采样帧）两套坐标系之间的桥。核心是 `W_frame = T_new ∘ W_tick ∘ T_old⁻¹`
以及 `tickPreimageBound`：证明所有非负帧锚在逆映射下都能被无裁剪覆盖。

### L3 编辑历史 —— `History.lean`、`Track.lean`、`Workspace.lean`、`Command.lean`、`Resolve.lean`

- `History`：对 `(S, C, exec)` 参数化的**分支**历史树，节点 id 递减做良基递归，不需要 fuel。
  支持 `g-` / `g+` 游标、周期 checkpoint、`squash` 压缩与 `restore` 持久化往返。
- `Track` / `Workspace`：轨道聚合与多轨编辑根。写时 `transport`、Tempo Echo、命名空间硬隔离。
  Patch ID 按 Track 作用域并永久去重，Track ID 删除后不可重建；tempo 历史读取 `editVersion` 快照。
- `Command`：11 种写命令的统一执行入口，全部满足重放一致性。
- `Resolve`：**引擎无关**的两阶段检查。静态阶段比对 digest，`:probe` 阶段放行给宿主。

这一层是整座建筑的地基：上层的每一次"编辑"最终都表现为这里的一条历史边。

### L4 语音学 —— `Syllable.lean`、`Windowing.lean`、`PhonologyRef.lean`

- `Syllable`：melisma（跨音符音节组）的纯派生。组不是持久对象，只是"显式旗标 + 贴接"的函数。
- `Windowing`：`RestSplit3Beats` 分窗规则（三拍阈值、前 1 后 2 拍归属、死区）与缓存等价性。
- `PhonologyRef`：稳定的 `(unit, member, index)` 音素引用，跨编辑存活，失败必须吵闹。

### L5 干预与输出 —— `SVS/Workspace.lean`、`Pin.lean`、`PinLifecycle.lean`、`Output.lean`

- `SVS/Workspace`：统一的 SVS 工程状态 `SvsWorkspace` / `SvsPatch` / `SvsHistory`（基于 `Editing/Workspace`），
  消除 Pin 生命周期与手势层之间的平行状态。
- `Pin`：**身份底料**的数学定义。底料 = 决定"这个干预是否还对得上"的输入事实集合。
- `PinLifecycle`：挂载、重挂（repatch）、替换、降级（lowering）、probe 三阶段聚合。
- `Output`：模型输出干预（`model_output_v1`）的局部投影、级联管线与 普通 隔离墙。

这一层承载了整个范式最贵的一条经验：**pin 底料钉得越多，假冲突越多；钉得越少，错误复用越多。**

### L6 运行时与手势 —— `RuntimeSpec.lean`、`Gestures.lean`

- `RuntimeSpec`：`RenderJob` 五态纯值状态机、`TrackMix` 校验与 solo/mute 路由、`GlobalsGate` 门禁。
- `Gestures`：跨层复合手势（拆分、合并、跨轨拖动）的规划器，编译为标准 `SvsCommand.batch` 并在 `SvsHistory` 上单边提交。

这一层是**纯值**的：不持有进程、不持有句柄、不做调度。运行态由上层宿主管理。

## 模块三件套

每个语义域都由三个文件构成，职责严格分离：

| 后缀 | 内容 | 谁会读 |
| --- | --- | --- |
| `X.lean` | 类型与函数定义 | 所有人（**移植必读**） |
| `XLaws.lean` | 定理与证明 | 想知道"这条规则为什么不能删"的人 |
| `XChecks.lean` | 具体输入/输出的可执行算例 | 移植者（**最好的测试用例来源**） |

`Main.lean` 汇总所有 `run` 入口，一次跑完 **721 项**检查（其中 Generic 套件 61 项为公共架构与内容缓存场景，CurveChannel 套件 26 项为曲线/模型阶段扩展性场景）。

### Pin 的判定和重放边界

先按 [存量审计](PIN_AUDIT.md) 确认载荷、身份和写入口，再看 [历史、引用和移植](PIN_TRANSFER.md)。`V1` 是各自 schema 的版本号，不代表统一的兼容等级。

`Generic.PinBinding` 负责对齐候选、支持集证据及联合裁决。通道适配器选择支持集、容差和可表达条件。`PinBindingChecks` 的 NB01–17 分别用乐谱时间、谐波联合约束和带感受野的帧对齐检验这些边界；公共层无需认识音高或频谱。

`Generic.Anchor` 负责把「保存下来的捕获描述」解析成版本化求值器并绑定成等待显式上下文的闭包。`Description` 只含解释器身份、语义版本、捕获数据和策略参数；解释器缺失、版本不支持、捕获非法是与特征变化分离的错误。`Condition` / `Gate` / `Guarded` 对子证据做有序合取、析取与强制门禁：门禁只允许叶子与合取，`AnyOf` 在类型上不能成为门禁；优先规则为歧义 > 缺失 > 拒绝 > 需重绑。真实 SVS 路径（`scoreRegionV1`、`phonemeCorrespondenceV1` 与 `modelOutputBaseV1`）和二维盲测实例（`Instances/GridAnchor`）都只实例化这套协议；二维实例不导入任何 SVS 类型。见 [锚点架构](GENERIC_ARCHITECTURE.md)。

`projectIntent` 从原始 tick 投影，不从上次渲染的帧反推 tick。`SlotPatch.toOutputPin` 恢复原锚和摘要，不继承临时 Warp。允许输出帧窗等距平移不等于允许重采样；容差接受也不是重挂。

### 曲线通道与模型阶段的可扩展边界

`PinChannel`、`OutputChannel`、`PayloadSchema`、`BaseSchema`、`Carrier` 都是字符串标签（`String` 别名），不是闭合枚举：

- **公共曲线与分派**：`Generic/Curve.lean` 提供任意键值类型的 `Curve Key Value`、容差/合并与键校验；`Generic/CurveChannel.lean` 提供按字符串 `id` 解析的 `Spec` 注册表和按通道分桶的 `BucketMap`（`putChannelPin` 不写其他通道的桶，定理见 `CurveChannelLaws`）。引擎不识别任何具体通道名。
- **实例即记录值**：`Instances/PitchCurve.lean` 提供 `pitchSpec`（绝对音高 `Pitch`）与 `pitchOffsetSpec`（偏移 `Coord`），`Instances/DurationCurve.lean` 提供 `durationSpec`（以 `SegmentRef` 为键）。`PinLifecycle` 的 `defaultCurveChannels` 只是把这三个 `SvsCurveSpec` 放进列表；各入口的 `channels` 参数可以换成自定义注册表。
- **统一标量曲线信封**：`Generic.TaggedCurve Key Value` 把通道字符串和曲线放在同一个载荷类型里，`Instances/ScalarCurve.lean` 的 `mkSpec channel minVal maxVal` 一次生成完整实例（内置 `energy`、`breath`、`vibrato` 示例）。注册多个标量曲线实例不需要扩展任何 payload 枚举。
- **模型输出阶段**：`OutputStageSpec` 承载 `projectValues`、`validate`、`applyValues`、可选特征容差与 `upstreamBlockers`。`projectWith`、`validateWith`、`applyValuesWith`、`mergeWith` 按字符串通道查表；`OutputPipeline.runModelStages` 对任意 `List ModelStage` 走 `Generic.runChain`，非首阶段失败保留上游投影并停止后续阶段。默认 `Duration → Pitch` 的 `runPipeline` 和 `defaultModelStages` 只是默认列表的两种视图，并由等价测试对齐。

`readTarget → compose → prepareReplacement → transplant` 是点列和音素时长共用的移植路径。成功合并保留全部目标项，仅补入目标缺少的键；音素对应和 tick 合法性由各自入口验证。`transplant_undo` 的前提是有效历史、位于末端且窗口至少为 2。

## 想改什么，改哪里

| 你的需求 | 该动的文件 |
| --- | --- |
| 加一种坐标/时间单位 | `Coord.lean`（谨慎：会影响全部上层） |
| 加一种编辑操作 | `Op.lean` + `Space.lean` + 对应 Laws/Checks |
| 加一种写命令 | `Command.lean`（记得重放一致性定理） |
| 改分窗规则 | `Windowing.lean`（会破坏既有缓存键语义） |
| 加一种曲线/Pin 通道实例 | 在 `Instances/` 写 `SvsCurveSpec`（或用 `ScalarCurve.mkSpec`）并注册进 `channels` 列表；不改 `PinLifecycle` |
| 加一种模型输出阶段 | 在实例侧提供 `OutputStageSpec`（放进 `stages` 参数）和 `ModelStage`（放进 `runModelStages` 的阶段列表） |
| 加一种点列移植通道 | 在 `PinTransfer` 的 `PointKind.Codec` 列表中注册 `decode`/`encode` |
| 加一种与通道无关的锚点/条件 | `Generic/Anchor.lean` + `AnchorLaws.lean` + 检查；领域策略放 `Instances/` |
| 加一种特征通道盲测实例 | 只在 `Instances/` 实现捕获、容差与迁移，在 `Checks/` 注册；不要给公共 Anchor 加维度或通道特判 |
| 加一种手势 | `Gestures.lean`（必须落单条历史边） |
| 加一种渲染任务状态 | `RuntimeSpec.lean`（纯值状态机，别塞进程） |

## 不该出现的依赖

以下都是设计错误，评审时直接打回：

- 下层 import 上层（例如 `Warp.lean` 里出现 `Pin`）。
- 在 `Coord` 层引入浮点。
- 在 `History` 里塞入进程/时间/随机数。
- 在 `Gestures` 里直接调用某个具体引擎的推理 API。
