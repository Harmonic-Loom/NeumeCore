# NeumeCore：可执行的数学内核

[Neume范式](https://github.com/GES233/EquinoxEditor) 语言无关语义内核的 Lean 4 参考实现。

目标是让另一个 Agent **只读 Lean 源码**即可复现确定性的编辑语义。

## 从这里开始

| 你是谁 | 去哪 |
| --- | --- |
| 第一次来，想 3 分钟看懂 | 本文件 |
| **AI 编码助手**，要移植或扩展 | [AGENTS.md](AGENTS.md)（阅读拓扑 / 硬不变量 / 移植工作流） |
| 想知道分层依赖与"改哪里" | [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) |
| 要移植到另一种语言 | [docs/PORTING.md](docs/PORTING.md)（顺序 / 验收关卡 / 容器替换 / fixture） |
| 要接宿主回调（digest、provider、probe、缓存…） | [docs/HOST_CONTRACTS.md](docs/HOST_CONTRACTS.md)（HC-01…HC-13） |
| 查术语（patch / pin / melisma / repatch…） | [docs/GLOSSARY.md](docs/GLOSSARY.md) |
| 想知道哪些规则值得保留、曲线究竟跟什么走 | [语义资产盘点与形状锚定](docs/SEMANTIC_AUDIT.md)（评审） |
| 了解创作历史与 Pin 提交接口变更 | [ADR-001：保存创作操作](docs/ADR-001-EDITING.md) |
| 查看锚点闭包协议与实例边界 | [锚点架构](docs/GENERIC_ARCHITECTURE.md) |
| 想知道它从哪来、模块怎么对应 | [docs/PROVENANCE.md](docs/PROVENANCE.md) |
| 想读技术长文 | [docs/ARTICLE.md](docs/ARTICLE.md) |
| 想了解公共协议与不同领域实现 | [docs/GENERIC_ARCHITECTURE.md](docs/GENERIC_ARCHITECTURE.md) |

当前已完成 [Tamale](https://hex.pm/packages/tamale) + [Coconut](https://github.com/GES233/EquinoxEditor/tree/master/apps/coconut) 全层，以及 [Neume](https://github.com/GES233/EquinoxEditor/tree/master/apps/neume) 领域层 D1–D5、轻量纯状态机（`RenderJob` / `MixRouting` / `GlobalsGate`）、D4 Pin 生命周期编排与多轨手势降级联动的纯函数核心与机器检查证明：

1. **Tamale 时间与身份内核**：`Coord / Warp / Op / Space / Anchor / Transport` 及其一般代数、求值、区间覆盖与永久墓碑/日志良构定理；
2. **Coconut WarpProvider**：非 ripple `:tick` / 原生 `:frame` 构造器，以及跨坐标系 `tempoWarp` / `tempoShift` / `frameOverTick`（`W_frame = T_new ∘ W_tick ∘ T_old⁻¹`）与原像覆盖界证明；
3. **Coconut 编辑聚合与分支历史**：泛型分支 `History`（Vim `g-`/`g+` 游标、分叉与周期 checkpoint、年龄窗口 `squash`、`restore`）与 `Track / Workspace / Command`（双命名空间、写时 transport、Tempo Echo、11 种命令重放一致性并端到端接入 `History`）；
4. **Coconut 渲染检查与端口折叠（Resolve）**：引擎无关的两阶段检查 `runCheck`（Transport → 静态 `projection`/`baseDigest` 零容忍比对或 `:probe` 阶段豁免）、无短路全量错误聚合、单条一票否决、端口折叠（`Nodup` + 后写覆盖前写）以及写时/检查时传输幂等性；
5. **Neume D1 Melisma 音节分组代数**：显式续音旗标的单趟纯派生，以及守恒、组头存在、连续编号、删头晋升、出缝断组和拆分并组定理；
6. **Neume D2 分窗与可重放缓存**：`RestSplit3Beats` 的守恒、包络、阈值、死区和固定切分局部性；Pure-FP 抽象重放与健全缓存同新鲜渲染的等价；
7. **Neume D3 Stable Phonology Ref**：稳定 unit/segment ref、四级严格解析、派生-解析往返，以及删头/出缝后的机械重定向与越界失败；
8. **Neume D4 Pin Carrier 与生命周期编排**：carrier/descriptor、三类底料生存矩阵、输出隔离与 probe 门禁、note_tick lowering 与 Resolve probe 闭环（`Pin`），以及通道分派、`phonology_digest` 门禁、全 schema `expressible` / `redirect`、完整 `Lower`（later-write-wins 与 `ambiguousOutputPins`）、三阶段 `checkedProbe`、`repatch` / `replacePin` 单边 History 集成（`PinLifecycle`）。原 `PinLifecycle` 与 `Gestures` 的平行状态已统一收敛到 `SVS/Workspace`（`SvsWorkspace` / `SvsPatch` / `SvsHistory`）；
9. **Neume D5 模型输出干预与级联管线**：`model_output_v1` 局部投影与精确有理数线性插值、同阶段快照隔离与上游一票否决（`Output`）、Duration → Pitch → Result 级联与下游失败保留上游投影（`OutputPipeline`），以及提取/显式写入/重挂与 普通 双向隔离墙（`OutputEditor`）；
10. **轻量纯状态机三件套（`RuntimeSpec`）**：`RenderJob` 五态纯值状态机、`TrackMix` 校验与 `solo`/`mute` 路由矩阵，以及 `GlobalsGate` 无短路门禁与 `TrackGlobals` 合并/无壳清理；
11. **跨层手势降级联动（`Gestures`）**：`SplitNote`（右子自动补 melisma 旗标并接续组）、`MergeNotes`（`into` 留内容、原生 `Transport` 重定向被吸收 pin 并显式报告 `movedPins`、触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`）、`DragNoteAcrossTracks`（内容复制、清除 melisma 旗标、源 pin 守恒进墓地且零迁移）。三类手势编译为标准 `SvsCommand.batch`，复用统一 `SvsHistory` 单边提交/一步 undo。

此外，`Generic/` 提供不依赖 SVS 类型的通用编排与内容寻址缓存：`Artifact`（候选/已验证产物门禁）、`StageGraph`（多阶段链）、`DependencyGraph.evaluateAll`（单遍拓扑求值）、`CheckEngine`（两阶段检查引擎）与 `Anchor`（版本化捕获、运行时闭包与有序证据组合）；`Instances/GridAnchor` 用二维特征通道检验同一公共协议。

整个工程**零外部 Lean 依赖**（无 Mathlib），全部核心定理经 `#print axioms` 核验仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry` / `admit` / 自定义 `axiom`。

## 目录布局

源码按职责收拢，定义与证明放在同一目录，检查集中存放：

| 路径 | 内容 |
| --- | --- |
| `NeumeCore/Temporal/` | 精确坐标、时间映射、身份与运输 |
| `NeumeCore/Editing/` | 宿主时间接口、编辑历史、工作区与检查解析 |
| `NeumeCore/Generic/` | 公共协议、DAG 与通用编排 |
| `NeumeCore/SVS/` | 音节、音素、Pin、输出与 SVS 手势策略 |
| `NeumeCore/Instances/` | 具体协议实现与旧行为兼容性证明 |
| `NeumeCore/Checks/` | 各模块的可执行检查；`Conformance/` 是向量记录器与 JSON 编码 |
| `docs/`、`paper/` | 技术文档与 Typst 文章源稿 |

根目录的 `NeumeCore.lean` 是统一导入入口，`Main.lean` 是检查程序入口（含基础坐标与 Warp 检查）。
目录调整保留声明命名空间和 `import NeumeCore`；直接导入子模块时需要更新路径，
例如 `import NeumeCore.Pin` 改为 `import NeumeCore.SVS.Pin`。

## 运行

需要 Lean 4.36.0 与 Lake（可用 Elan 安装）：

```powershell
lake build
lake exe neume_core
```

导出跨语言 conformance vector（同一轮检查照常执行，全部通过才写文件）：

```powershell
lake exe neume_core --emit-vectors vectors.json
```

可执行程序运行 **675 项检查**（含 5 项 Pin 提交边界回归及 71 项 Pin 移植与标注实验）：
- **46 项** Coord / Warp 检查（`Main.lean`）；
- **95 项** Op / Space / Anchor / Transport 时间运输检查（`TemporalChecks.lean`）；
- **48 项** Coconut WarpProvider 与跨坐标系 Tempo 复合检查（`WarpProviderChecks.lean`）；
- **47 项** 泛型分支 History（含多 frontier `squash`、8 类畸形 `restore` 拦截与 100 步压力回路）检查（`HistoryChecks.lean`）；
- **52 项** Track / Workspace / Command 与 `History Workspace Command` 端到端闭环检查（`WorkspaceChecks.lean`）；
- **22 项** Coconut Render Resolve 两阶段检查、无短路聚合、`:probe` 豁免、fanout/覆盖折叠与传输幂等检查（`ResolveChecks.lean`）；
- **10 项** Neume D1 显式 melisma 分组、删头晋升、出缝断组与拆分并组检查（`SyllableChecks.lean`）；
- **20 项** Neume D2 分窗阈值/死区/回退、内容局部性与重放缓存检查（`WindowingChecks.lean`）；
- **13 项** Neume D3 unit/segment 派生解析、四级失败与机械重定向检查（`PhonologyRefChecks.lean`）；
- **18 项** Neume D4 pin carrier 生存矩阵、输出隔离与 probe（含 `modelOutputV1` 双向隔离）、lowering 与 Resolve 检查（`PinChecks.lean`）；
- **33 项** Neume D4 Pin 生命周期编排（统一 `SvsWorkspace` 上的通道分派、digest 门禁、全 schema `expressible`/`redirect`、完整 `Lower`、三阶段 `checkedProbe`、`repatch`/`replacePin` 历史边）检查（`PinLifecycleChecks.lean`）； `projectPatch` 先检查身份，再将相对点列及音素时长投影到精确帧坐标；时长取两端映射之差，缺少音素起点时拒绝猜测。
- **71 项** Pin 历史寻址、来源与移植实验（`PinTransferChecks.lean`）；
- **17 项** New Pin 核心检查，普通 Pin 的 probe 与点列移植共用 `inspectSupport`（`PinBindingChecks.lean`）：缓存过期不等于意图失效；对齐歧义保留候选；`inspectScope` 按输入顺序保留全部证据，区分单笔阻断与联合冲突。`explain` 保留新旧产物键及绑定证据，`review` 只投影裁决与过期标志。
- **25 项** 公共锚点闭包（`AnchorChecks.lean`）：同一 `bind` 入口的结构引用与局部特征求值、解释器缺失/重复注册/版本不支持/捕获非法、描述数据穿过历史快照/恢复/撤销/重做、`AllOf`/`AnyOf` 全量有序证据与 `Guarded` 强制门禁。
- **24 项** 二维特征通道盲测（`GridAnchorChecks.lean`，只依赖 `Generic/Anchor` 与 `Generic/PinBinding`）：4×4 有理数矩阵中心 2×2 选区、半径 1 邻域、容差 1 对 10→11→12、唯一/歧义整格平移、缺解释器/缺对齐证据、恢复与创作引用；不调用 SVS 音符、音素或 pitch 构造器。
- **36 项** Neume D5 模型输出干预、`OutputPipeline` 级联与 `OutputEditor` 隔离墙检查（`OutputChecks.lean`）； `OutputPin.feature` 可显式携带原始生成投影和逐帧非负容差；合并仍核验原摘要、帧轴、帧率和段形状。未提供时严格比较摘要。 `outputPut` 从原始投影捕获锚，`SlotPatch.toOutputPin` 重放不漂移；显式重挂刷新锚并保留容差。 工程快照与命令重放保留原始锚、解释器版本和容差；不支持的版本不能回退到当前解释器。`RenderContext.frameWarp` 仅用于本次渲染，不随工程保存；恢复后由宿主提供，自动生成不得调用 `outputRepatch` 刷新锚。合并时可显式提供 `frameWarp` 证明整个帧窗等距平移；缺口、重叠或需要重采样的变速均拒绝。
- **22 项** `RenderJob`、`MixRouting` 与 `GlobalsGate`/`TrackGlobals` 检查（`RuntimeSpecChecks.lean`）；
- **15 项** `SplitNote` / `MergeNotes` / `DragNoteAcrossTracks` 手势降级联动与统一 `SvsHistory` 检查（`GesturesChecks.lean`）；
- **61 项** 公共协议、现有 score 身份适配、无音符主体的两种状态表示、候选/已验证产物门禁、
  多阶段链（含独立 Result 节点）、DAG 失效传播/单遍拓扑求值以及通用内容寻址缓存检查（`GenericChecks.lean`）。

任何 fixture 构造或语义比较失败都会以非零退出码报告期望值与实际值。

第一阶段冷启动验收中，新 Agent 只读取 `.lean` 源码，用 Python 标准库独立复现了基础时间内核并运行 113 项自测；主代理另写的 22 个隐藏场景也全部通过。该实验只在一次性工作目录中进行、未入库，不是第二份生产实现，也不构成一般语义等价证明。

## conformance vector 导出

`lake exe neume_core --emit-vectors <path>` 在跑完全部检查后，把每条断言及其经过的内核调用写成 JSON（每条向量一行，整体是合法 JSON）。其它语言的实现可以直接回放：

| `level` | 内容 | 回放方式 |
| --- | --- | --- |
| `op` | `{op, args, expect}`：一次内核调用 | 实现同名操作，参数按 JSON 解码后比较结果 |
| `trace` | `{steps: [{op, args, result}], expect}`：状态演化脚本 | 按顺序重放，逐步比较 `result`（`expect` 是录制时对同一批结果的断言，逐步全等即蕴含它成立） |
| `assert` | `{expect}`：只有期望值 | 兜底级：场景需照对应 `*Checks.lean` 复现；当前导出没有这一级 |

- `op` 是内核声明的全限定名；`args` 只含纯数据。宿主回调（digest、probe、exec、minter、provider 等）不在 `args` 里，而是按名字登记在套件的 `fixtures` 中，定义见对应 `*Checks.lean`。同一套件里有多个同类回调时（Temporal 的多个 provider、PinTransfer 的 digest/probe/reader、Workspace 的 minter 等），`args` 会带上一个字符串选择器，回放时按它选用对应 fixture。
- 当前导出 **675 条：`op` 236、`trace` 439、`assert` 0**——每条向量都带至少一次可回放的内核调用（`op` 单步，`trace` 带 `steps`），不存在只剩期望值的裸断言。`assert` 级仍保留为记录器的兜底（忘了用 `step` 包住内核调用时才出现）；`lake exe neume_core --emit-vectors` 的末行会打印各级别条数。
- 值的编码：`Nat` / `Int` → number，`String` → string，`none` / `some x` → `null` / `x`，`Except.ok` / `Except.error` → `{"ok": …}` / `{"error": …}`，`List` / `Prod` → array（`Prod` 按 Lean 的右结合解释：`[a, b, c]` = `(a, (b, c))`），structure → object，其它构造子 → `{"$tag": 名称, "$args": [...]}`，非整数 `Coord` → `{"num": n, "den": d}`。`$` 前缀的键为保留字。
- 编码由 `Repr` 文本解析得到，只依赖 `lean-toolchain` 锁定的版本；解析失败会让导出直接失败，不会写出残缺向量。
- 套件内重名的 id（如 Resolve 的 `R04`）在导出时自动追加 `b`、`c`……，保证 `(suite, id)` 唯一。
- 回放驱动器见 [tools/conformance/README.md](tools/conformance/README.md)：`python tools/conformance/replay.py vectors.json --backend my_backend.py:call`（零依赖，只做解码/调度/比较，不含内核语义）。

## 模块与定理总览

当前共 **101 个 `.lean` 文件**，包含 **512 条公开定理**（含私有辅助引理共 **700 条**）。
公共架构第一阶段新增 20 条公开定理，第二阶段净增 19 条；原有 SVS 模块仍保留各自的领域前提。
第三阶段新增 2 条定理：输出级联通过固定 DAG 执行，并证明与原 Cascade 等价。
输出数据与投影、SVS 管线策略、输出编辑分别位于 `SVS/OutputCore`、`SVS/OutputPipeline`、`SVS/Output`。
第五阶段新增 18 条公开定理：候选/已验证产物门禁、N 阶段链与独立 Result 节点的计算视图等价及保持、
单遍拓扑求值与参考递归求值的逐点等价。
第六阶段新增通用内容寻址缓存（`Generic/ContentCache`）、将两阶段检查引擎下沉至 `Generic/CheckEngine`、
`PinLifecycle` 与 `Gestures` 共享 `SVS/Workspace`，普通替换与模型输出编辑由 SVS 领域规则隔离。

### 公共协议与实例（新增）

- `Generic/Protocol`：独立的状态变化与观测关系、附带精化证明的实现、意图适用性与事实投影、
  多步执行精化、执行/观测组合、依赖不变性，以及重新绑定不能绕过适用性检查。
- `Generic/DependencyGraph`：固定有限 DAG 的良基递归失效传播、声明式可达性健全/完备证明、
  变化集合单调性及未受影响节点的纯计算结果保持；`evaluateAll` 按拓扑序单遍求值，
  共享子图只求值一次，并由 `evaluateAll_eq_evaluate` 保证与参考求值逐点等价。
- `Generic/Artifact`：`Candidate`（可带问题列表）与 `Verified` 分离；只有通过验证门禁的候选
  才能提升为已验证产物供下游消费或缓存，带问题的候选绝不提升。
- `Generic/StageGraph`：不依赖任何 SVS 类型的多阶段链 `0 → 1 → … → stages`，每个阶段独立投影事实、
  产生候选并执行门禁，最终结果也是显式 DAG 节点；证明与顺序递归语义等价并继承事实变化保持。
- `Generic/ContentCache`：面向 Pure-FP Runner 的通用内容寻址缓存契约；以 `StepKey`（阶段 + 事实摘要 + 实现版本）
  索引 `BlobRef`，提供纯函数 `dehydrate` / `hydrate` / `storeFresh` / `cachedStep` / `cachedRun`，
  证明缓存结果与新鲜运行一致（`cachedRun_spec`）、第二次同键必命中、未受影响阶段复用上游已验证成果。
- `Instances/ScoreAdapter`：直接复用现有 `scoreRegionV1` 身份；未改写完整 Pin 生命周期。
- `Instances/BodyModel`：无音符的离散资源约束主体，两种内部表示精化同一协议；这是抽象检验实例，
  不是生理或声学模型。
- `Generic/CheckPipeline`、`Repatch`、`Cascade`：现有检查、批量重签和两阶段输出的公共编排；
  `Instances/OutputCompatibility` 冻结旧定义并证明新入口行为一致。`Generic/HistoryLaws` 提供
  可复用的单边提交/一步撤销定理，保留末端游标和历史容量前提。
- `Generic/CascadeGraph`：将两阶段策略映射为 DAG，并证明与 Cascade 等价；
  现有输出入口实际使用图求值，时长/音高与恢复规则仍由 SVS 实例提供。
- `Generic/ComputationView`：将上下文投影为节点事实，自动比较事实差异并复用 DAG 保持定理；
  宿主需证明计算经过投影分解，才能继承保持结论。计算依赖与意图适用性独立，
  `Instances/ComputationExamples` 用 score 与 body 两种实例检验，不规定模型阶段。
- `Generic/Anchor`：持久化描述只含解释器身份、语义版本、不可变捕获和策略参数；`resolve` 精确匹配
  `(key, version)`，`bind` 在实例边界校验捕获并产出等待显式上下文的 `Closure`。解释器缺失、版本
  不支持、捕获非法是与领域证据分离的三种解析错误。`Condition` 的 `AllOf`/`AnyOf` 按先序保留全部
  子证据，失败摘要优先级固定为歧义 > 缺失 > 拒绝 > 需重绑；`Gate` 只允许叶子与合取，`Guarded`
  的强制门禁在类型上不能包含 `AnyOf`，也不能被替代条件绕过。
  含私有辅助引理的契约见 [AnchorLaws.lean](NeumeCore/Generic/AnchorLaws.lean)。
- `Instances/GridAnchor`：给定有理数矩阵、2×2 选区与半径 1 上下文，捕获原始邻域并按逐格绝对差容差
  判定；只接受宿主提供的整格平移证据，唯一成功候选返回映射位置，多个不同成功位置报告歧义。
  捕获数据随历史保存，求值不改写锚；创作引用不是计算输入。规格见
  [锚点架构](docs/GENERIC_ARCHITECTURE.md)，它是通用协议的一个领域实例，不是 SVS 的第二条生命周期。

设计边界、证明前提和后续迁移见 [公共架构说明](docs/GENERIC_ARCHITECTURE.md)。

### 1. Tamale 基础内核与定理

- [Coord.lean](<NeumeCore/Temporal/Coord.lean>) & [Types.lean](<NeumeCore/Temporal/Types.lean>)：`Rat` 精确坐标、带零分母错误的分数构造、统一文本形式与 `Version` / `Interval` 别名。
- [Warp.lean](<NeumeCore/Temporal/Warp.lean>)：分段严格线性映射、点传输、偏复合、形式逆、段装配和区间 `Ok / Clip / Undefined`；`Warp.Valid` 提供公开 `Decidable` 实例。
- [Op.lean](<NeumeCore/Temporal/Op.lean>)、`Space.lean`（[Space.lean](<NeumeCore/Temporal/Space.lean>)）、[Anchor.lean](<NeumeCore/Temporal/Anchor.lean>)、[Transport.lean](<NeumeCore/Temporal/Transport.lean>)：六种编辑操作、带永久 `seen` 墓碑的线性版本空间、封闭三类锚代数与日志运输。
- [Theorems.lean](<NeumeCore/Temporal/Theorems.lean>)（50 条公开定理）：`Piece` 仿射双射对偶、`ValidList` 与排序、`fromSegments_valid`，以及一般 `Warp` 代数律——`invert_valid`、`invert_invert`、`compose_valid`、`compose_invert`、`compose_assoc` 与左右单位律。（仅两条早期具体相切算例保留 `native_decide`，全部一般定理不依赖它。）
- [EvalLaws.lean](<NeumeCore/Temporal/EvalLaws.lean>)（12 条公开定理）：`evalAt` 与 `invert`/`compose` 的内点对应定理（`evalAt_interior`、`evalAt_invert_of_interior`、`evalAt_compose_sound`、`evalAt_compose_interior`），以及 `mapInterval` 的覆盖/缺口划分完备定理（`gaps_partition`、`mapInterval_ok_covers_all`、`mapInterval_clip_partition`、`mapInterval_undefined_iff`）。
- [TemporalLaws.lean](<NeumeCore/Temporal/TemporalLaws.lean>)（13 条公开定理）与 [SpaceLaws.lean](<NeumeCore/Temporal/SpaceLaws.lean>)（7 条公开定理）：`Space.Valid` 在 `new`/`applyOp`/`applyBatch`/`truncate` 下的保持、永久墓碑不复活（`deleted_stays_dead`）、以及良构空间上 `Transport` 永不报 `invalidLog`（`Transport.never_invalidLog_of_valid`）。

### 2. Coconut WarpProvider 与跨坐标系 Tempo 复合

- [WarpProvider.lean](<NeumeCore/Editing/WarpProvider.lean>)：非 ripple `:tick` / 原生 `:frame` 构造器（`intent`、`batchIntents`、`domain`、`mergeOverlaps`、`tile`、`enforceMonotone`、`warpFromIntents` + `warpFromIntents_valid`），以及 `tempoWarp`、`tickPreimageBound`、`tempoShift`、`buildFrameOverTick`、`frameOverTick`、`forCoord`。
- [TempoWarpLaws.lean](<NeumeCore/Editing/TempoWarpLaws.lean>)（7 条公开定理）：`ContiguousAbut` 连续贴接链不变量、`tempoWarp_valid`、`tempoWarp_covers_frames`（证明 `tickPreimageBound` 保证所有非负 `:frame` 锚在 `T⁻¹` 下无裁剪覆盖）、`tempoShift_valid`、`buildFrameOverTick_valid`。

### 3. Coconut 泛型分支 History 与 Workspace / Command 聚合

- [History.lean](<NeumeCore/Editing/History.lean>) & [HistoryLaws.lean](<NeumeCore/Editing/HistoryLaws.lean>)（37 条公开定理）：
  - 对 `(S, C, exec)` 参数化的分支历史树，以 `NodeId` 递减的良基递归实现 `materializeAt` 与 `replayStepsAt`（无需 fuel）。
  - 证明 `History.Valid`、`materializeAt_sound` / `stateAt_cursor_eq_present`（§12.6 重放等价）、`replayStepsAt_le_mod` / `replayStepsAt_lt_interval`（§12.3 任意分叉与 `squash` 后重放边数严格 `< checkpointInterval`）、`undo`/`redo`（`g-`/`g+`）逐位往返与全窗口无遗漏清扫 `undoSweep_full_from_tip`（`nodes_length_eq`）、`squash_valid` / `squash_stateAt_kept` / `squash_stateAt_dropped`、`run_valid` / `run_stalePin`，以及持久化往返与健全性 `restore_toSnapshot` / `restore_sound`。
- [Track.lean](<NeumeCore/Editing/Track.lean>)、[Workspace.lean](<NeumeCore/Editing/Workspace.lean>)、[Command.lean](<NeumeCore/Editing/Command.lean>) & [WorkspaceLaws.lean](<NeumeCore/Editing/WorkspaceLaws.lean>)（47 条公开定理）：
  - `TrackKind`（`vocal | tempo | audio`）、六张同步旁表与无条件基线保持截断 `truncateVersioned`（`Track.truncate_spansAt_preserved`、`truncate_editVersionAt_preserved`、`truncate_latestSpans_preserved`、`truncate_space_valid`、`truncate_validateState_preserved`）。
  - Patch ID 的 Track 内作用域、Workspace 单调铸造、永久 `seenPatchIds` / `seenTrackIds` 墓碑与全写入口归属检查；tempo 使用 `tempoStepsByEditVersion` 历史快照（`Track.reservePatches_structure`、`Workspace.recordTempoSnapshot_valid`）。
  - 写时 transport 与 Tempo Echo 的 Patch 守恒律（`Track.transportPatches_conservation`、`Workspace.applyEcho_conservation`、`killFrameAnchors_conservation`）。
  - Tempo Echo 隔离与不双移定理（`echoTempoTransport_noop_without_tempo`、`echoAnchor_preserves_non_frame`、`echoTrack_tempoShift_valid`、`echoTempoTransport_skips_touched`、`echoTempoTransport_skips_frame_domain`）。
  - `Workspace.Valid` 命名空间硬隔离与全部写入口的 `editVersion` 演进律（`empty_valid`、`addTrack_valid`、`removeTrack_valid`、`renameTrack_valid`、`putTrackMetadata_valid`、`putTrackExtras_valid`、`setTimeSigs_valid`、`truncateTrack_valid`、`attachPatches_valid`、`discardPatches_valid`、`takeDeadPatches_valid`、`applyBatches_valid`）。
  - 全部 11 种命令的重放一致性定理（`Command.execute_idempotent` / `Command.executeReplay_replayConsistent` / `Command.execute_preserves_valid`），直接实例化 C1 泛型 `History`（`WorkspaceHistory.run_valid`、`undo_redo_roundtrip`、`restore_toSnapshot`）。

### 4. Coconut 引擎无关渲染检查与端口折叠（Resolve）

- [Resolve.lean](<NeumeCore/Editing/Resolve.lean>) & [ResolveLaws.lean](<NeumeCore/Editing/ResolveLaws.lean>)（33 条公开定理）：
  - 彻底引擎无关的 `ChannelSpec`（`resolveStage : static | probe`、`projection`、`target`）、四类 `CheckEntryKind`（`transport | unknownChannel | conflict | projectionFailed`）与两阶段 `runCheck`。
  - 证明阶段一/阶段二与全流程端到端 patch 守恒律（`transportAll_conservation`、`resolveAll_conservation`、`resolve_total_conservation`）、无短路完备聚合（`resolveAll_mem_error_iff`、`resolveAll_mem_ok_iff`）、`:probe` 阶段免静态裁决（`resolveOne_probe_ok`、`resolveOne_probe_projection_irrelevant`、`resolveAll_all_probe_clean`）、一票否决等价律（`runCheck_passed_iff`、`runCheck_failed_iff`、`runCheck_single_transport_vetoes`、`runCheck_single_resolve_vetoes`）、端口折叠键唯一性与后写覆盖（`foldResolved_keys_nodup`、`foldResolved_append_last_write_wins`），以及串接 `Space.Valid`/`Workspace.Valid` 的写时/检查时传输幂等定理（`transportOne_aligned_eq_self`、`transportTrack_aligned_zero_dead`、`transportAll_aligned_zero_dead`）。

### 5. Neume D1：显式 Melisma 音节分组代数

- [Syllable.lean](<NeumeCore/SVS/Syllable.lean>) & [SyllableLaws.lean](<NeumeCore/SVS/SyllableLaws.lean>)（10 条公开定理）：
  - `SyllableItem` 只保存音符 ID、tick 区间与原始 `flagged`；`Membership` 的 `headId`、`memberIndex` 和实际 `isContinuation` 全部由 `deriveGroups` 单趟纯派生，组本身不是持久对象。
  - 证明长度与 ID 投影守恒、零序号与非续音等价、首项旗标失效、每个 membership 都有真实组头，以及同一组头的成员序号在输入 ID 无重时精确构成 `List.range`。
  - `deriveGroups_delete_head_promotes` 给出删头后的完整列表等式：首个续音在没有可贴接的新前驱时晋升，后续组头迁移且序号整体减一；`deriveGroups_gap_breaks_group` 与 `deriveGroups_split_note_merges` 分别钉死出缝断组和右子并组。

### 6. Neume D2：分窗、Pure-FP 重放与缓存等价

- [Windowing.lean](<NeumeCore/SVS/Windowing.lean>) & [WindowingLaws.lean](<NeumeCore/SVS/WindowingLaws.lean>)（26 条公开定理）：
  - 内部 `ContentBlock` 保留原音符，最终才投影为 ID 窗口；稳定排序、三拍合并、前 1 后 2 拍归属、tick 0 钳位和中点校正均为纯函数。
  - 证明音符/ID 守恒与无重、窗口包络、相邻不交叉、相邻音符同窗/分窗的三拍阈值、严格死区，以及 `mergeSpans_append_of_cut` 和 `ownershipLoop_prefix_local` / `ownershipLoop_suffix_local` 的固定切分局部性。
  - `Replay.RenderKey` 同时包含完整输入与显式噪声；`pureFP_replay`、`cachedRender_hit_of_sound` 与 `cachedRenderAll_eq_fresh` 证明同 key 重放和健全缓存路径等价于新鲜渲染。这里不声称分窗与整轨一次性渲染声学等价。

### 7. Neume D3：Stable Phonology Ref 与机械重定向

- [PhonologyRef.lean](<NeumeCore/SVS/PhonologyRef.lean>) & [PhonologyRefLaws.lean](<NeumeCore/SVS/PhonologyRefLaws.lean>)（9 条公开定理）：
  - `SegmentRef = { unit, member, index }`；`unitsFromGroups` 以无重 unit 键收集成员，并用稳定插入排序按 `memberIndex` 排列。`NotePhonemes` 是抽象 probe oracle，不引入具体 G2P。
  - `resolve` 依次解析 unit、member、音符音素序列和成员内 index；`resolve_unknown_unit` / `resolve_member_oob` / `resolve_missing_phonemes` / `resolve_index_oob` 分别证明四级失败都返回原 ref，不静默选错。
  - `resolve_segmentOf_roundtrip` 复用 D1 连续编号，证明派生 ref 精确回到原音符原音素；`redirect_preserves_phoneme_target` 证明删头/出缝后机械重定 unit/member 仍保义，`redirect_out_of_range` 保证音素缩短后确定性失败供上层降级。

### 8. Neume D4：Pin Carrier、身份门禁与生命周期编排

保留两种引用原语：结构引用和生成特征引用。两者共用证据判定，但底料按载荷选择。见 [Pin 存量审计](docs/PIN_AUDIT.md)。

- [Pin.lean](<NeumeCore/SVS/Pin.lean>) & [PinLaws.lean](<NeumeCore/SVS/PinLaws.lean>)（19 条公开定理）：
  - `Carrier` / `PayloadSchema` / `BaseSchema` / `Descriptor` 覆盖 普通意图与 model output；`modelOutputV1` 不含 seed/backend/Pure-FP 等执行身份。
  - `scoreRegionV1` 只钉轨道、音符身份与 `note_tick` 坐标约定；`phonemeCorrespondenceV1` 另检查分组与语音学事实。这两条不是 模型输出的通用规则。
  - `canReplace` 双向隔离模型输出，纯乐谱批次无需物化音素。
  - `lowerPitchV2` 精确平移 offset 并保持 value；`pinChannelSpec` 接入 C3 `.probe`，合法对齐锚点全量通过，transport 死亡仍一票否决。
- [Workspace.lean](<NeumeCore/SVS/Workspace.lean>)：统一 SVS 工程状态 `SvsWorkspace`（音符存于 `Track.elementsById`，Pin 统一为 `EditPatch PinPayload`，永久 ID 复用 `space.seen`，历史为 `History SvsWorkspace SvsCommand`），替代原 `PinLifecycle` / `Gestures` 的平行状态。
- [PinLifecycle.lean](<NeumeCore/SVS/PinLifecycle.lean>) & [PinLifecycleLaws.lean](<NeumeCore/SVS/PinLifecycleLaws.lean>)：
   - 全部 5 种 payload schema 的 `describePayload` 通道隔离、`ensurePhonologyDigest` 声库缺失门禁、`deriveBase` 拒绝 `modelOutputV1` 与 `mountBase` schema 错配拦截。
  - `expressible` 界内充要条件（`pitchCurveV2` 忽略 handle）、`expressibleOrRedirect` 优先保留可表达负载并在 melisma 漂移后仅重写 `unit`/`member`（复核失败保留原错）。
  - `lower` 统一处理点列、曲线手柄、音素时长和模型输出；不再接受宿主预先检查的替代结果。

### 9. Neume D5：模型输出干预、级联管线与双向隔离墙

- [Output.lean](<NeumeCore/SVS/Output.lean>) & [OutputLaws.lean](<NeumeCore/SVS/OutputLaws.lean>)（37 条公开定理）：
  - `project` 按实际音素边界投影局部底料与帧窗口；`validate` 校验 duration 预算守恒与 pitch 点列递增/界内范围；精确有理数 `interpolate` 命中端点且 `applyValues` 保持音素段边界连续。
  - `merge` 对同阶段同轨多音符严格共享前置快照、互不污染，上游故障一票否决且在 `available = false` 时不伪造投影。
  - `OutputPipeline.runPipeline` 保证 Duration → Pitch → Result 有向级联，且下游 pitch 失败时不抹掉已取得的 duration 投影；`OutputEditor` 阻止上游冲突阻塞下的 pitch 写入，并与 `replace_pin` 共同构成 普通意图 ↔ `modelOutputV1` 双向隔离墙。

### 10. 轻量纯状态机与跨层手势降级联动

- [RuntimeSpec.lean](<NeumeCore/SVS/RuntimeSpec.lean>) & [RuntimeSpecLaws.lean](<NeumeCore/SVS/RuntimeSpecLaws.lean>)（27 条公开定理）：
  - `RenderJob` 五态纯值状态机（钉住 `sourcePin`、终态吸收与 `Valid` 保持）；`MixRouting.audibleTracks` 参数门禁与 `solo`/`mute` 确定性路由（载荷编辑无关性）；`GlobalsGate` 无短路全量报错与 `TrackGlobals` 合并/删键/无壳清理/无变化不落边。
- [Gestures.lean](<NeumeCore/SVS/Gestures.lean>) & [GesturesLaws.lean](<NeumeCore/SVS/GesturesLaws.lean>)：
  - `SplitNote` 右子自动补 `melismaFlag` 接续组、界内 `scorePitchV2` 存活而 `phonemeCorrespondenceV1` 冲突；`MergeNotes` 保留 `into` 内容原样、由原生 `Transport` 重定向被吸收 pin 且显式入 `movedPins`、触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`；`DragNoteAcrossTracks` 清除 `melismaFlag`、源 pin 守恒进墓地且零迁移；三类手势编译为标准 `SvsCommand.batch`，直接复用统一 `SvsHistory` 单边提交与一步 `undo` 精确还原。

### 11. 可执行检验入口

- [Main.lean](<Main.lean>)、[TemporalChecks.lean](<NeumeCore/Checks/TemporalChecks.lean>)、[WarpProviderChecks.lean](<NeumeCore/Checks/WarpProviderChecks.lean>)、[HistoryChecks.lean](<NeumeCore/Checks/HistoryChecks.lean>)、[WorkspaceChecks.lean](<NeumeCore/Checks/WorkspaceChecks.lean>)、[ResolveChecks.lean](<NeumeCore/Checks/ResolveChecks.lean>)、[SyllableChecks.lean](<NeumeCore/Checks/SyllableChecks.lean>)、[WindowingChecks.lean](<NeumeCore/Checks/WindowingChecks.lean>)、[PhonologyRefChecks.lean](<NeumeCore/Checks/PhonologyRefChecks.lean>)、[PinChecks.lean](<NeumeCore/Checks/PinChecks.lean>)、[PinLifecycleChecks.lean](<NeumeCore/Checks/PinLifecycleChecks.lean>)、[OutputChecks.lean](<NeumeCore/Checks/OutputChecks.lean>)、[RuntimeSpecChecks.lean](<NeumeCore/Checks/RuntimeSpecChecks.lean>)、[GesturesChecks.lean](<NeumeCore/Checks/GesturesChecks.lean>)。

## 不可省略的语义

[OperationArchive](NeumeCore/Editing/OperationArchive.lean) 管理按真实父节点重访；[Annotation](NeumeCore/Editing/Annotation.lean) 保存自由标注及可选引用。`fragmentInputs` 和 `operationImpact` 只沿计算依赖查询。参考不写计算边；`transplantMany` 才显式写入一条历史边。见 [操作与移植](docs/PIN_TRANSFER.md)。

SVS 重挂与替换从当前轨道取原件、音符和 extras。重挂必须校验预期游标，禁止直接提交外部计划；提交错误保留底层原因。详见 [ADR-001](docs/ADR-001-EDITING.md)。

1. `compose outer inner` 是 **inner 先执行**。
2. 复合只保留严格非零长度的定义域交集，孤立相切点会消失，因此它不是普通 `Option` 函数复合。
3. 点传输在共享端点由第一段获胜；非点区间在跳跃边界使用实际贡献正长度覆盖的段。
4. `Clip.covered` 使用新坐标，`Clip.lost` 使用旧坐标。
5. `invert` 不填补原像之间的空隙。
6. 空批次不增加版本；非空批次原子生效并追加一个原始 Op 列表日志项；纯内容编辑不递增 `Space.version`，也不覆写 `versionClock`。
7. ID 永不复用；Split 首子继承父 ID，Merge 的 into 必须是首项。
8. Ordinal refs 合取存活；晚生 Insert/Split child 和 head 查无引用是 error，不是正常的 undefined。
9. adjacency 只看 fold 后的 head；普通 Merge 可以去重存活，相邻边界被合并则消失。
10. Relative 只运输宿主身份，偏移不重投影、不缩放；倒置偏移到 `project` 才报错。
11. Metric 的 Warp 按日志从旧到新折叠；provider error 中止整个运输。
12. `ambiguous` 是策略层预留结果，当前确定性 Transport 不产生它。
13. `History` 导航按全局 `seq` 序（Vim `g-`/`g+`），跨分叉点传送；`squash` 后窗口内可能出现多个 frontier 根，每个根（不只是 `rootSeq`）都必须持有 checkpoint 且满足 `parent < k` 无环约束。
14. Tempo 变更后，同批已触及轨由写时 `frameOverTick` 一次性迁移，禁止被 `echoTempoTransport` 二次移动；`:frame` 域音频轨与非 `:frame` 锚原样不动。
15. `Track.truncate` 截断 `spansByVersion` 与 `versionClock` 时必须各保留 `≤ cut` 的最新基线，确保存活日志的快照与时钟查询不变。
16. `Resolve.runCheck` 严守无短路聚合与单条一票否决（`passed ↔ transportEntries = [] ∧ resolveEntries = []`）；`:probe` 阶段仅豁免静态 digest 比对、不豁免 Transport 锚点死亡；通过后按遍历序将 payload 折叠到端口（同端口后写覆盖前写）。
17. Melisma 续音旗标仅在与直接前驱贴接时生效；删头、出缝和拆分后必须重新派生组头与序号，不能把旧 `Membership` 当作持久事实。
18. Segment ref 的四级查找任一失败都必须返回原 ref；redirect 只按锚定音符当前 membership 重写 unit/member、保留 index，越界时不得猜测替代音素。
19. 普通 Pin 按载荷选择身份底料；V2 的乐谱身份不受语音学连坐，音素对应覆盖全组事实与词典摘要。模型输出依赖生产者投影，不走普通输入身份裁决。
20. 分窗必须守恒并包络音符；固定三拍切分是前后缀局部性的前提，不是“任意 tick 编辑只影响一窗”的无条件承诺。Pure-FP 抽象只保证完整输入与显式噪声下的可重放性，缓存命中正确性还必须满足 `CacheSound`。
21. 公共实现成功执行必须精化调用方选定的语义关系；重新绑定事实不能绕过意图适用性检查。
22. DAG 传播标记的是计算失效，不是意图失效。未标记结果复用要求图/计算函数不变、未标记输入相同且无隐藏依赖。
23. Patch ID 以 Track 为作用域且永不复用；Patch 必须归属实际容器，repatch 使用新身份，Track ID 删除后不得同名重建。
24. tempo 历史按 `editVersion` 读取完整快照；纯内容修改与删除 tempo 不得把旧 span 和当前元素表拼成伪历史。

`Piece`、`Warp`、`Space`、`History`、`Workspace` 均不把证明字段揉进运行时数据；原始数据可独立构造/解析，合法性谓词（`Valid`）与定理在外部分离表达。

## 重新生成与特征接受

`Generation` 给宿主声明的 DAG 标注输入、Seed、干预地址和通道输出。`inputs` 与 `impact` 按节点查询，均包含自身。对干预地址调用 `lineage` 可以继续追溯创作来源，但不会把来源自动当作当前计算依赖。

PT28–33 使用连续移植后归档的点列，以纯函数模拟 Seed 改变导致的数值漂移。`matchesFeature` 要求通道和相对 tick 序列相同；`.exact` 要求值相等，`.within` 逐点比较绝对差，包含边界。该判定不改写数据，不绕过 `slice` 的摘要检查，也不替用户选择合并方式。

## 边界与未覆盖范围

- Lean 类型层只接受规范化数学值；浮点、动态 struct、异常和 JSON 解码不是本内核语义。
- ID 生成在 `Workspace`/`Command` 层抽象为纯函数 `PatchIdMinter`，默认唯一性仅限所属 Workspace 的 Track 内；跨 Workspace 引用须由宿主增加 Workspace 身份。底料摘要在 `Resolve` 层抽象为纯函数 `digest : Base → String`；具体编码策略由宿主实现决定。
- D2 证明既定分窗语义下的重放/缓存等价，不证明分窗与整轨一次性渲染声学等价，也不证明实际 wall-clock 加速。
- 不包含具体声库 G2P 词典、Pure-FP / ONNX 运行时、Neumu 并发调度与任务取消排队、Oi 图执行、音频 DSP/WAV 编码或持久化字节格式。
- 检查是 Lean 场景及上游实现的抽样对照，不直接读取外部包中未发布的 conformance 向量文件。

## 下一阶段

0. 将现有 SVS 输出兼容实例迁移到通用多阶段链 `Generic/StageGraph` 的 `StageSpec`（拆出 Duration / Pitch / Result 节点并应用候选/已验证门禁）；通用产物门禁、N 阶段链、单遍拓扑求值及检查/重签/两阶段级联的公共编排已就绪，详见 [迁移边界](docs/GENERIC_ARCHITECTURE.md)。
1. ~~零依赖 JSON conformance vector 导出~~（已完成：`lake exe neume_core --emit-vectors <path>`，格式见 [conformance vector 导出](#conformance-vector-导出)）。
2. Neumu 并发与任务取消协议另用 TLA+ 描述，不混入这个纯函数包。

文章式论述见 [docs/ARTICLE.md](<docs/ARTICLE.md>)；分层架构、术语正名与起源对照见
[docs/](docs/)（[ARCHITECTURE](docs/ARCHITECTURE.md) / [GLOSSARY](docs/GLOSSARY.md) /
[PROVENANCE](docs/PROVENANCE.md)）；给 Agent 的冷启动协议见 [AGENTS.md](<AGENTS.md>)。
