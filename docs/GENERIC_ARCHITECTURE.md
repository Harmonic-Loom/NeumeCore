# 公共语义契约与实现精化

本分支开始将公共编辑契约与现有 SVS 策略分开。第一阶段采用增量方式：新增公共层和
适配实例，保留原有模块、API、行为与当时的 425 项检查（第一阶段基线，现行总数见 README）。第二阶段已接入检查、批量重签与输出级联的
通用编排，并保留全输入行为等价证明。领域负载、身份推导和声学语义没有因此自动泛化。

## 1. 三种状态不能混用

- **意图（intent）**：对发声主体或其输出施加的要求，可以不能实现。
- **本体状态**：被建模的发声主体的内部状态或轨迹。可以采用显式器官参数，也可以采用
  有明确解释关系的其他表示；不等同于编辑器的权威工程状态。
- **编辑状态**：用户保存的意图、依赖事实、绑定、命令与历史。

`intent → 本体 state → output` 表示待建模的生成关系；编辑层管理对这段过程的干预。
公共层不要求一定存在音符、音素、帧、单一时间轴或 Duration → Pitch → Result 管线。

## 2. 文件与依赖

```text
Generic/Protocol.lean                 公共关系、实现、观测能力、依赖检查、
Generic/ProtocolLaws.lean             顺序精化、执行/观测组合、非干扰性
Generic/DependencyGraph.lean          固定有限 DAG、失效传播、递归参考求值与单遍拓扑求值
Generic/DependencyGraphLaws.lean      传播健全/完备、单调性、未受影响结果保持、单遍求值等价
Generic/Artifact.lean                 候选产物与已验证产物、验证门禁提升及充要条件
Generic/StageGraph.lean               多阶段链（含独立 Result 节点）与事实投影计算视图
Generic/StageGraphLaws.lean           链式 DAG 与顺序语义等价、前缀事实保持
Generic/CheckEngine.lean              与 Workspace 解耦的两阶段检查引擎
Generic/Curve.lean / CurveLaws         任意键值通用曲线、容差合并与键校验
Generic/CurveChannel.lean / *Laws      字符串 id 的曲线通道注册表、按通道分桶合并与隔离证明
Generic/CascadeChain.lean / *Laws      任意 N 阶段链执行骨架与下游失败停止/上游保留规则
Generic/ContentCache.lean             内容寻址 BlobRef / StepKey / CacheState 与 dehydrate/hydrate/cachedRun
Generic/ContentCacheLaws.lean         缓存新鲜性等价、二次命中、上游复用与缺失吵闹重算
Generic/Anchor.lean                   版本化捕获描述、纯解析、运行时闭包、有序条件与强制门禁
Generic/AnchorLaws.lean               门禁失败不可绕过、有序证据组合
                  ↑
Instances/BodyModel*.lean             无音符的资源约束主体，两种内部表示
Instances/ScoreAdapter*.lean          现有 scoreRegionV1 身份检查适配
Instances/GridAnchor.lean             二维有理数特征通道盲测实例（不依赖 SVS）
                  ↑
Checks/GenericChecks.lean             61 项可执行场景
Checks/AnchorChecks.lean              25 项闭包、解析错误、历史持久化与组合场景
Checks/GridAnchorChecks.lean          24 项二维通道端到端场景
```

公共层不导入现有 SVS 模块。`ScoreAdapter` 同时导入协议和现有 `Pin`，桥接依赖方向是
实例指向两侧，而不是让协议反向依赖 SVS。

## 3. behaviour / impl 在 Lean 中如何落地

`TransitionSpec` 先定义抽象状态上的允许变化关系。`Implementation` 再提供：

1. `abstractState`：具体状态到公共状态的解释；
2. `execute`：可能失败的具体执行；
3. `refines`：每次成功执行都产生公共语义允许的状态变化。

这允许一个公共关系有多个合法结果，并不要求所有引擎输出逐比特一致。
`executeAll_refines` 从局部精化推导任意成功动作序列的精化；
`execute_observe_refines` 将状态转换与独立的输出能力组合。

协议使用方必须固定公共关系后再比较实现。实现自己选一个恒真的关系，不能证明它符合
另一个已经确定的协议。Lean 能检查相对于关系的证明，不能判断该关系是否符合创作者意图或现实生理。

`executeAll` 目前只给出成功路径的整体精化。失败返回错误，不暴露中间状态；
它没有自动提供事务提交、撤销、失败恢复或渲染调度。这些仍由编辑层承担。

## 4. 适用性和计算失效分别建模

`ApplicabilitySpec` 独立规定意图在状态上的适用性。`DependencyView` 提供事实投影、
事实上的布尔判定器，以及判定器与公共适用性等价的证明。

`BoundIntent` 保存意图与绑定时的事实。检查有三种结果：

| 结果 | 含义 |
| --- | --- |
| `accepted` | 事实仍匹配，且意图在当前状态适用 |
| `baseChanged` | 绑定事实改变，需要显式处理；不直接断言意图不可实现 |
| `inapplicable` | 事实匹配，但意图不满足公共适用条件 |

`bind` 只捕获事实，不承诺所绑定的意图可实现。`bind_accepted_iff` 证明，重新绑定并不能
把不适用的意图变为适用。`check_of_same_facts` 与 `applicability_of_same_facts` 分别证明
检查结果和公共适用性在相关事实不变时保持。

当前比较的是精确事实；摘要碰撞、外部 probe 的可靠性以及运行时失效恢复没有被假定为已解决。
此检查协议也不替代原有 Resolve 的错误全量聚合或 PinLifecycle 的三阶段检查。

## 5. DAG 证明的准确范围

图节点是 `Fin size`，父节点编号必须严格小于当前节点编号，因此图有限且无环。
传播以节点编号做良基递归，无需人为 fuel。声明式 `Affected` 与可执行 `affected`
相互独立定义，`affected_iff` 证明二者等价。

这里的“完整”相对于声明的图：所有沿依赖边可达的节点都会被标记。
它是保守的计算失效集合，不意味着每个被标记节点的最终数值必然发生变化，更不意味着
相应用户意图失效。

`evaluate_unaffected` 进一步证明未标记节点的计算结果不变，其前提是：

- 图和各节点计算函数在两次求值之间不变；
- 未直接标记的外部输入相同；
- 节点函数只能读取自己的输入与声明的父节点结果，没有隐藏依赖。

`evaluate` 是便于证明的良基递归参考实现，不保证线性复杂度；共享子图可能被重复访问。
`evaluateAll` 按节点拓扑序单遍求值并写入数组，共享子图只求值一次；
`evaluateAll_eq_evaluate` 证明二者在任意节点上逐点等价，宿主可自由替换执行器而不改变语义。
图的动态修改、条件依赖和并发调度不在本阶段。联合求解器可以作为一个节点，但其内部正确性需要自己的契约和证明。

## 6. 两类实例实际说明了什么

### 现有 SVS 身份适配

`ScoreAdapter` 直接使用 `deriveScoreRegionV1`，公共适用条件是轨道和音符身份匹配。
实例证明歌词、音高和绝对位置修改不改变检查结果；换轨或换音符身份必须报告冲突。

它覆盖的是 **score-region 身份**，不是完整音高负载的可表达性，也不覆盖其他 schema、
phonology probe、repatch、replacePin 或 OutputPipeline。第二阶段对这些入口的编排另行适配，
不把 score 身份适用性推广为所有负载的可表达性。

### 简化的发声主体资源模型

`BodyModel` 用 `capacity` 和 `drive` 表示离散资源约束。请求不能超额，成功后容量保持、
分配量等于请求。一个实现直接保存容量和分配量，另一个保存剩余量和分配量。
两个实现都精化同一个公共关系，而且单步成功与失败在抽象层一致。

一般定理 `successful_result_within_capacity` 适用于任意符合协议的实现，而非只针对这两个样例。
更改当前分配量会改变观测结果，但同容量下意图的适用性可以保持，这是计算变化与意图适用性分离的例子。

这个例子不是呼吸生理模型，不包含真实 latent、连续运动、声学合成或呼麦。
它检验公共接口能否容纳与音符/音素结构无关的状态，并不是验证那些合成范式的完成品。

## 7. 原有规则的归属与后续迁移

| 原有部分 | 当前归属 | 后续动作 |
| --- | --- | --- |
| History 的状态/命令参数化与重放契约 | 可复用的编辑能力 | 接入通用干预提交；不强迫本体状态等于工程状态 |
| Warp、Space、Anchor | 时间线与稳定身份能力 | 保留为可选能力，不要求任意主体状态都能降成区间 |
| Resolve 的两阶段检查与聚合 | 通用检查引擎 `Generic/CheckEngine` + SVS 通道适配 | 已抽离 `Workspace` 依赖，保持原有失败与聚合行为 |
| Syllable、PhonologyRef | 当前 SVS 表示 | 留在领域实例中 |
| 三拍分窗、空白归属 | 当前渲染策略 | 留在策略实例中 |
| scoreRegionV1 | 当前 SVS 身份规则 | 已有公共检查适配；仍需接入完整生命周期 |
| 普通 schema、schema 集留在 SVS | 保留兼容行为，不进入公共主体协议 |
| Duration → Pitch → Result | 公共 DAG 上的当前输出实例 | 已证明与 Cascade 及原入口等价；领域策略在 `SVS/OutputPipeline` |
| 拆分/合并/跨轨拖动 | 统一 `SvsWorkspace` 上的手势规划器 | 已编译为标准 `Command.batch` 并复用通用提交/撤销契约，保留领域特有降级 |

### 第二阶段：已接入真实入口

- `Generic/CheckPipeline` 抽出一项明确的分阶段策略。`checkedProbeStages` 提供 SVS 回调，
  `checkedProbe` 直接复用公共算法，静态否决和降低失败的证明直接引用公共契约。
  `checkedProbe_passed_iff_clean` 直接由公共成功条件推出，替代原来大段逐分支证明。
- 静态失败收集全部静态问题后阻断；解析失败保持原先的单问题返回；降低失败仍补充身份问题；
  降低成功才合并现场与身份问题。不能把这个分阶段策略误写成 Resolve 的全流程不短路契约。
- `Generic/Repatch` 提供逐项尝试、完整报告与删除/挂载计划。现有 `planRepatch` 接入它，
  旧递归实现与迁移等价证明已退役。全降级不产生编辑直接复用公共定理。
  schema、重定向、隔离规则和底料计算仍由 `planRepatchOne` 等领域回调负责。
- `Generic/HistoryLaws` 将原 pin 专用的单边提交/一步撤销证明推广到任意满足重放契约的执行器。
  `runRepatch` 与 `replacePin` 复用它。必须保留 `cursor = seq` 和 `maxEdges ≥ 2` 前提：
  当前 History 的 undo 沿全局序号导航，分叉提交后不能无条件声称一步返回分叉起点。
- `Generic/Cascade` 抽出两阶段级联；`outputCascade` 提供现有 SVS 恢复与合并策略，
  `runPipeline_eq_reference` 证明现有入口的所有成功和失败分支保持。公共保留定理明确要求
  恢复与最终处理保持所观察的成果，不擅自假定任意模型阶段可独立保留。

冻结参考定义位于 `Instances/OutputCompatibility.lean`，只供证明旧行为，执行入口不调用它们。
原有身份/可表达性/历史/输出检查全部继续覆盖新的实际执行路径，另增 11 项无 SVS 数据的编排检查。

### 第三阶段：输出级联接入 DAG

`Generic/CascadeGraph` 将两阶段策略映射成固定的 `0 → 1` 图：节点 0 返回准备后的
`Except Error Packet`，节点 1 消费上游成果并调用接受、恢复与完成策略。
`cascadeGraph_first` 与 `runCascadeGraph_eq_cascade` 证明节点成果及最终结果与 Cascade 一致，
包括上游失败和下游恢复。现有 `runPipeline` 已实际调用 DAG 求值器，旧入口的全输入兼容性
证明继续成立。求值时节点 1 的父结果必为单元素列表，计算函数的其他列表分支不会被该图使用。

SVS 数据与投影位于 `SVS/OutputCore`；时长/音高生产者、通道切换、投影合并与失败恢复策略
位于 `SVS/OutputPipeline`；`SVS/Output` 保留输出编辑及原统一入口。公共图不依赖这些模块。
新增 5 项检查覆盖图执行的成功与两类失败，以及失效沿边传播、不会反向传播。

### 第四阶段：上下文事实投影接入 DAG

`Generic/ComputationView` 只组合两项能力：`project context node` 提取该节点读取的事实，
`compute node facts parents` 消费事实及父节点成果。接口不枚举编辑操作、模型阶段或领域。
`changed` 精确比较前后投影，变化沿既有 DAG 传播；`run_unaffected` 复用
`evaluate_unaffected`，将上下文变化与计算结果保持接起来，不维护编辑影响矩阵。

能读取完整上下文的宿主函数须提供 `Realizes` 证明：对任意上下文和父成果，其结果都等于
经过声明投影的计算。`evaluate_realizes` 将逐节点等价提升为整图等价，`host_unaffected`
进一步给出宿主的未受影响结果保持。依赖声明本身不是证明；Python 读取外部文件、模型版本、
环境或随机状态的行为不会自动满足此契约。比较期间图和计算视图固定；模型版本与随机性
若影响结果，需显式纳入事实或改变视图，并重新满足相应前提。

计算视图与 `DependencyView` 分开：后者证明意图适用性，二者的事实类型、投影和变化条件
没有被强制等同。`Instances/ComputationExamples` 用 score 与无音符 body 检验这个边界：
音高/drive 改变会影响计算而不必使绑定失效；身份改变可使绑定冲突而不影响不读取身份的计算；
注释变化不影响 body 的计算。示例图是 `0 → 1` 加独立节点，仅用于检验公共接口。

标记仍表示保守的复用依据失效，不保证结果数值必变。事实使用精确相等比较；这里没有选择
摘要算法、实现缓存存储、自动分析宿主读取集合或修改 Oi/Python 执行路径。

### 第五阶段：候选/已验证产物与通用多阶段链

- `Generic/Artifact` 将计算刚产生的 `Candidate`（可附带问题列表）与通过验证门禁的 `Verified`
  分开。`verify_ok_iff` / `verify_error_iff` 给出提升的充要条件；带问题的候选绝不会被当作
  已验证产物交给下游或写入已验证缓存。运行数据不内嵌证明字段，与全仓风格一致。
- `Generic/StageGraph` 将任意固定数量的计算阶段与独立 `Result` 节点组成 `0 → 1 → … → stages`
  的 DAG，每个节点独立声明事实投影、候选生成与验证门禁。`StageSpec.view` 直接复用
  `ComputationView`，`view_run_eq_run` / `evaluate_host_eq_run` 证明链式 DAG 与顺序递归语义一致，
  `run_unaffected` / `run_eq_of_project_eq` 保证未受影响前缀的已验证成果可直接复用。
  整个模块不导入任何 SVS 类型，领域阶段与降级策略仍由实例定义。
- `DependencyGraph.evaluateAll` 提供单遍拓扑求值，`evaluateAll_eq_evaluate` 证明其与参考
  递归求值逐点等价，共享子图不再重复计算。

### 第六阶段：通用内容寻址缓存与 SVS 统一状态模型

- `Generic/ContentCache` 参考 Pure-FP Runner 的内容寻址思路，定义 `BlobRef`、`StepKey`
  （阶段 + 事实摘要 + 实现版本）、`CacheState` 与 `CachePolicy`。`cachedStep` 命中时直接返回已验证产物，
  未命中或 blob 被驱逐时吵闹地回退到新鲜计算；`cachedRun_upTo_k` / `cachedRun_spec` 证明前 `k` 阶段缓存结果
  与新鲜运行逐值一致，`unaffected_stage_hit` 保证未受影响阶段复用上游已验证成果。
- `Generic/CheckEngine` 从 `Editing/Resolve` 抽出两阶段检查引擎，`Resolve` 仅实例化通道参数并导出兼容名称。
- `SVS/Workspace` 将原先分散在 `PinLifecycle`（旧 `TrackPatch` / `PinHistory`）与 `Gestures`
  （旧 `ScoreTrack` / `MultiTrackState` / `GestureHistory`）的平行状态统一收敛到 `SvsWorkspace`。
  三类手势编译为标准 `SvsCommand.batch`，合并与跨轨拖动直接利用原生 `Transport` 完成 pin 重定向与判死，
  删除的兼容结构不再保留，历史单边与一步撤销直接复用 `Command.executeReplay` 的通用契约。

### 第七阶段：与通道无关的锚点闭包（第五轮）

- `Generic/Anchor` 只规定五件事：可保存的描述（解释器身份 + 语义版本 + 不可变捕获）、
  版本解析、绑定成闭包、在显式上下文求值，以及有序条件组合。`resolve` 精确匹配
  `(interpreter, version)`；缺解释器、不支持版本、非法捕获是三种可区分的解析错误，
  不产生领域证据，也不被当成特征变化。`bind` 是同一个入口，捕获、上下文与结果类型由
  Lean 类型参数保证匹配。公共模块不导入 SVS 或 Instances。
- `Condition` 的 `AllOf` / `AnyOf` 在构造上非空，按先序保留全部叶子证据，不在第一个成功或失败处
  停止收集。失败摘要优先级固定为歧义 > 缺失 > 拒绝 > 需重绑；多个成功候选指向不同位置时报告
  `.ambiguous`。`Gate` 只允许叶子与合取，可绕过的 `AnyOf` 在类型上不能成为门禁；`Guarded` 把
  强制门禁与可替代条件分开：门禁失败时即使选择枝成功也不执行意图，但两类证据仍完整保留。
  `Generic/PinBinding.inspectScope` 提供联合可实现性检查（先完成单项对齐，再把已运输的位置
  交给联合裁决；逐项通过不替代联合检查）。它是公共层能力，目前由 `PinBindingChecks` 覆盖，
  SVS 生产路径尚未接入。
- SVS 的三个既有底料已接入同一套 Anchor 求值器：`PinLifecycle.inspectSupport` 通过
  `scoreRegionInterpreter` / `phonemeCorrespondenceInterpreter` 处理 `scoreRegionV1` 与
  `phonemeCorrespondenceV1`，`OutputCore.checkPinOutput` 通过 `modelOutputInterpreter` 处理
  `modelOutputBaseV1`。原有摘要精确比较、帧平移证据、容差与可表达性校验保持；替换的是重复的
  裁决编排，不是领域规则。`PinLifecycleChecks`、`OutputChecks`、`GesturesChecks` 仍全部通过，
  并新增 `AnchorChecks`、`GridAnchorChecks`。
- `Instances/GridAnchor` 是二维特征通道盲测：4×4 有理数矩阵、中心 2×2 选区、半径 1 的捕获邻域；
  逐格绝对差不超过非负容差，且只接受宿主显式提供的整格平移候选。唯一成功候选返回映射位置，
  多个等价候选报告歧义；支持集外变化不失效、邻域变化保留前后完整证据；连续观测始终与捕获时的
  原始参考比较。快照恢复后缺解释器是解析失败，缺本次对齐证据是 `alignmentUnavailable`；
  两者都不刷新锚。添加创作引用不改变证据和声明的计算输入。
- 本轮没有做的：动态插件注册、异构容器、工程文件磁盘编码、真实推理、任意跨模型匹配。
  SVS 的 `SvsPatch` 仍沿用既有 `baseDigest` 字段；Anchor 描述在判定时由该字段加固定的解释器身份与
  版本构造，未引入新的 SVS 工程 schema。二维实例把完整描述作为历史状态数据保存，用来验证
  描述可跨快照/恢复/撤销/重做，而不是声称 SVS 已采用同样的持久化格式。

### 后续边界

`DependencyGraph` 统一定义 `stageChain`。两阶段 `CascadeGraph` 复用 `stageChain 1`，
顺序与图执行共用 `Cascade.complete` 的恢复规则。Result 仍是 `finish` 的返回值而非独立节点。
`StageSpec.step` 统一候选生成与验证，顺序执行与缓存未命中通过 `host` 调用它。
这两种策略共享拓扑，但不能将可恢复的下游错误直接等同于验证拒绝；
后续可将 SVS 输出适配迁移到 `StageSpec`（拆出 Duration / Pitch / Result 节点及候选/已验证门禁），
具体运行时的投影与缓存键仍由适配方定义，不作为公共阶段协议。
这里的失效检查验证声明图的传播，不是已经实现了宿主编辑事件到变化集合的自动映射。
不同模型的领域适配、动态图、条件依赖、生产执行器与并发协议仍未完成。

## 8. 验收

```powershell
lake build
lake exe neume_core
```

第一阶段新增 20 条公开定理和 20 项检查；第二阶段公开定理净增 19 条，检查新增 11 项。
第三阶段新增 2 条公开定理和 5 项检查。
第四阶段新增 7 条公开定理和 7 项检查。
第五阶段新增 18 条公开定理和 12 项检查。
第六阶段新增通用内容寻址缓存 6 项检查。
`Generic/PinBinding.lean` 统一对齐候选、支持集比较与联合裁决；具体特征、容差和执行环境由适配器提供。
SVS 的解释器 key 由载荷的底料 schema 唯一确定，`anchorVersion` 随 patch 进入历史。恢复不升级版本；同一 key/version 必须恰好注册一次。宿主仍需保证摘要算法与外部资源身份可重现。

第五轮新增 11 条公开定理（含 `inspectSupport_eq_structural`、`deriveBase_congr` 与 Anchor 组合/门禁
定律）以及 49 项检查（`AnchorChecks` 25 项、`GridAnchorChecks` 24 项）。

第六轮 6A：`Generic.Intervention.onMatch` 只在匹配时把原位置和当前位置交给领域函数，否则原样返回证据。普通 SVS Pin 要求原位，输出检查保留拒绝原因；二维检查验证平移与歧义。此步骤不重挂，也不写历史。

6B：`Generic.Intervention.realize` 只在锚匹配后解释意图，拒绝时保留当前位置和领域原因。SVS 输出锚不读取修改载荷；写入和渲染共用 `admitOutput` 校验载荷，实际写值仍由 SVS 执行。

普通 Pin 通过 `onMatch` 只检查原位匹配，不在身份裁决时解释载荷。`lowerIntent` 根据当前音符、成员关系和用户载荷生成执行数据，不读取 Patch 身份和摘要。`lowerOne` 负责描述符检查和模型输出封装。批量 probe 仍独立收集身份冲突与 lowering 错误，不把临时投影写回历史。

6C：重挂和显式替换共享 `signReplacement`，但仅重挂允许逐项降级。移植的 `Prepared` 保存目标补丁和来源，不提前构造命令；单项移植就是单元素批次。`prepareMany` 在同一快照上检查所有选择，成功后才经 `edit` 提交一条历史边并记录来源。取消或任一项失败均不提交。

6D：二维实例通过 `renderDelta` 在本次生成网格的唯一匹配矩形上叠加增量。尺寸不兼容时 `shapeMismatch` 保留选区和意图各自的高、宽，歧义时保留候选。显式重挂使用现有历史命令，不把渲染结果写回捕获。

6E：`realize_blocked` 保证未匹配时原样返回证据；匹配后由 `realize_success` 和 `realize_rejected` 分别约束成功结果与拒绝位置、原因。自动求值不产生历史命令；显式重挂仍由领域准备并提交。

当前工程为 575 条公开定理，全部检查合计 721 项。
新增定理及实现结构中的证明经过 `#print axioms` 审计，只使用 Lean 标准公理，
不使用 `sorry`、`admit` 或自定义 `axiom`。
