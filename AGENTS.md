# AGENTS.md — 面向 Coding Agent 的冷启动协议

> 本文件写给 AI 编码助手。人类读者请先看 [README.md](README.md)，架构视图见
> [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md)，术语正名见 [docs/GLOSSARY.md](docs/GLOSSARY.md)。

## 0. 这个仓库能替你回答什么

NeumeCore 是歌声合成（SVS）编辑器编辑语义的**可执行规格**。它不实现合成、不处理音频、
不做 UI；它只规定一件事：**一次编辑应该产生什么、在什么条件下必须失效、失败时如何降级**。

你会接到三类任务，对应三套读法：

| 任务 | 目标 | 建议入口 |
| --- | --- | --- |
| **移植** | 用 Rust / TypeScript / Python / C++ 复现同一套语义 | §2 阅读拓扑 → §3 硬不变量 → §6 移植工作流 |
| **扩展** | 在本仓库新增语义域、补定理或补检查 | §2 → 对应的 `定义 / *Laws / *Checks` 三件套 |
| **评审** | 判断某个实现是否违背了内核规定 | §3 硬不变量 → §7 陷阱清单 |

## 1. 30 秒建立信任

```bash
lake build            # 359 jobs，0 warning
lake exe neume_core   # All 721 NeumeCore checks passed
```

- **零外部依赖**：不使用 Mathlib，不需要 `lake update` 之外的任何网络动作。
- **工具链锁定**：`lean-toolchain` 固定 `leanprover/lean4:v4.36.0`，Elan 会自动解析。
- **纯度**：无 `sorry` / `admit` / 自定义 `axiom`，全部定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。
- **conformance vector**：`lake exe neume_core --emit-vectors <path>` 导出 JSON 向量（`op` / `trace` 两级，`assert` 仅为兜底级、当前导出 0 条），供跨语言实现回放；格式见 [README](README.md#conformance-vector-导出)。

这两条命令是唯一的验收口径。如果你改完代码跑不绿这两条，改动就是不成立的。

## 2. 阅读拓扑（**不要**按字母序通读 2 万行）

模块按依赖分层。每层只需精读**定义文件**；`*Laws.lean` 是定理证明，`*Checks.lean` 是可执行算例。
移植时先读定义 → 再扫算例 → 定理只在你想知道"为什么这条规则不能被删"时展开。

| 层 | 定义文件 | 读完必须能回答 |
| --- | --- | --- |
| **L0 精确时间** | `Coord.lean`、`Types.lean` | 坐标怎么表示？为什么禁止浮点进入这一层？ |
| **L1 时间映射** | `Warp.lean`、`Op.lean`、`Space.lean`、`Anchor.lean`、`Transport.lean` | 区间如何映射 / 求逆 / 复合？墓碑为什么永久？ |
| **L2 宿主接口** | `WarpProvider.lean` | `tick` 与 `frame` 两套坐标系如何互相穿越而不漂移？ |
| **L3 编辑历史** | `History.lean`、`Track.lean`、`Workspace.lean`、`Command.lean`、`Resolve.lean`、`OperationArchive.lean`、`Annotation.lean` | 撤销树如何分叉与压缩？检查为什么分两阶段？归档与标注如何重访历史？ |
| **L4 语音学** | `Syllable.lean`、`Windowing.lean`、`PhonologyRef.lean` | melisma 组如何派生？窗口如何切？音素引用为何能跨编辑存活？ |
| **L5 干预与输出** | `SVS/Workspace.lean`、`Pin.lean`、`PinTypes.lean`、`PinLifecycle.lean`、`PinTransfer.lean`、`OutputCore.lean`、`OutputPipeline.lean`、`Output.lean` | 统一 `SvsWorkspace` 如何组织音符与 pin？曲线通道如何通过 `SvsCurveSpec` 注册表扩展？模型阶段如何通过 `OutputStageSpec` 与 `ModelStage` 列表组合？ |
| **L6 运行时与手势** | `RuntimeSpec.lean`、`Gestures.lean` | 渲染任务有哪些状态？手势如何编译为标准命令且保持可撤销？ |

依赖是**单向**的：L0 → L1 → L2 → … → L6。逆序引用（例如在 `Coord.lean` 里 import `Pin.lean`）视为设计错误。

公共架构扩展位于 `Generic/`（含 `Protocol`、`DependencyGraph`、`Artifact`、`StageGraph`、`ContentCache`、`CheckEngine`、`PinBinding`、`Anchor`、`CheckPipeline`、`Repatch`、`Cascade` 等），不依赖这套 SVS 分层；`Instances/` 中的实例依赖公共协议，
不能反向引用。设计与未完成的迁移范围见 [docs/GENERIC_ARCHITECTURE.md](docs/GENERIC_ARCHITECTURE.md)。
`Generic/Anchor` 现在承载版本化捕获描述、运行时闭包、有序证据组合与强制门禁；SVS 的
`scoreRegionV1`/`phonemeCorrespondenceV1`/`modelOutputBaseV1` 是它的首批实例，二维盲测实例见
`Instances/GridAnchor`，协议与实例边界见 [锚点架构](docs/GENERIC_ARCHITECTURE.md)。
`PinChannel`、`OutputChannel`、`PayloadSchema`、`BaseSchema` 都是字符串别名而非闭合枚举：
曲线/Pin 通道规则以 `Instances/PitchCurve.lean`（绝对音高 `pitchSpec` 与偏移 `pitchOffsetSpec`）、
`Instances/DurationCurve.lean`（`durationSpec`）的 `SvsCurveSpec` 形式注册进 `defaultCurveChannels`，
调用方可向 `PinLifecycle` 各入口的 `channels` 参数传自定义注册表；`Instances/ScalarCurve.lean`
提供基于 `TaggedCurve Int Coord` 统一信封的标量曲线实例工厂（`energy`/`breath`/`vibrato` 示例）。
模型输出阶段由 `OutputStageSpec`（投影/校验/写回/特征容差/上游阻断回调）和 `ModelStage` 列表驱动，
`runModelStages` 走 `Generic.runChain`（非首阶段失败保留上游投影并停止后续阶段），默认
`Duration → Pitch` 的 `runPipeline` 与默认两阶段 `runModelStages` 等价（`OutputStageChainLaws`）。

本体状态指被建模的发声主体内部状态，不等同于编辑工程状态。当前主体示例仅为离散资源模型。

源码位置：L0–L1 在 `NeumeCore/Temporal/`，L2–L3 在 `NeumeCore/Editing/`，
L4–L6 在 `NeumeCore/SVS/`；定义与证明同目录，模块检查集中在 `NeumeCore/Checks/`。
基础坐标与 Warp 检查仍在根目录 `Main.lean`。公共契约与编排见 `NeumeCore/Generic/`，
适配实例与兼容性证明见 `NeumeCore/Instances/`。声明命名空间不变，子模块 import 使用新目录路径；
顶层 `import NeumeCore` 不变。

跨语言移植的推荐顺序、逐层 suite 关卡、容器替换表与 fixture 约定见
[docs/PORTING.md](docs/PORTING.md)；内核交给宿主的回调契约（digest、minter、provider、
probe、缓存、`Realizes` 等，HC-01…HC-13）见 [docs/HOST_CONTRACTS.md](docs/HOST_CONTRACTS.md)。

## 3. 硬不变量（移植时必须逐条通过，不允许"工程上更简单"而放弃）

### H1 精确坐标，绝不漂移
坐标是有理数规范形式（正分母、最简）。零分母必须返回**带标签的错误**，不是异常、不是 0、不是 NaN。
浮点数只能在离开本层之后（喂给模型或 UI）出现。

### H2 墓碑永久
`Space` 中已删除的版本号进入永久 `seen` 集合，任何操作都不得让它复活（`deleted_stays_dead`）。
"重新创建"得到的是**新版本号**，不是旧版本的复活。

### H3 历史无 fuel、可无限分叉
`materializeAt` / `replayStepsAt` 以节点 id 递减做良基递归，不需要 fuel 参数。
任意分叉与 `squash` 之后，重放到任一点的边数严格小于 checkpoint 间隔。

### H4 检查不得短路
`Resolve` 的错误聚合必须**跑完全部输入**再返回，不能发现第一个错误就返回（`resolveAll_mem_error_iff`）。
单条 `transport` 失败或单条 `resolve` 失败即一票否决整次检查，但**否决不改变聚合完整性**。

### H5 阶段语义硬隔离
静态阶段比对 digest，失败即冲突；`:probe` 阶段**豁免**静态裁决，交给宿主实现现场判定。
不要把 probe 的判定结果写回静态阶段，也不要让 probe 阶段重新执行静态比对。

### H6 命令重放一致性
11 种写命令重放同一条历史边必须得到同一状态（`Command.execute_idempotent`）。
`repatch` / `replacePin` 这类"批量手势"必须落**恰好一条**历史边，一步 `undo` 完整还原。

### H7 melisma 组是派生值，不是持久对象
组只由"显式续音旗标 + 与前音符贴接"单趟派生。删头必须晋升下一个成员，出缝必须断组。
任何把组存下来当状态的做法都会破坏 `deriveGroups_delete_head_promotes` / `deriveGroups_gap_breaks_group`。

### H8 音素引用失败要吵闹
`PhonologyRef.resolve` 四级失败（未知 unit / member 越界 / 音素缺失 / 下标越界）必须**返回原 ref**
并让上层显式降级，不允许"就近选一个"式的静默纠错（`resolve_*` 系列定理）。

### H9 普通 Pin 按载荷决定身份，模型输出另行取证
`scoreRegionV1` 只含轨道、音符身份与 `note_tick` 约定；不把歌词、声库、音高或位置塞入该底料。
`phonemeCorrespondenceV1` 另钉分组与词典事实。`modelOutputV1` 从原始输出投影签名，容差不替代摘要校验。详见 [存量审计](docs/PIN_AUDIT.md)。

### H10 普通意图与模型输出双向隔离
`Pin.canReplace` 仅允许普通意图之间替换；涉及模型输出的一律拒绝，输出写入必须经专门编辑器。

### H11 输出级联保留上游
`OutputPipeline` 下游失败时，上游已成功的投影必须保留（不是整体回滚），否则用户会失去已完成的工作。

### H12 全局门禁不短路
`GlobalsGate` 必须收集**全部**越界旋钮再一次性返回，不能只报第一个。

### H13 Patch / Track 身份不得复活
Patch ID 以 Track 为作用域；同轨必须唯一且永不复用，坟场排空也不例外。Patch 自报 `trackId`
必须等于实际容器。Track ID 删除后不得同名重建，repatch 得到新身份，不能制造 ABA。

### H14 tempo 历史必须读快照
`tempoStepsAt` 以 `editVersion` 查询完整快照，禁止把历史 span 与当前 `elementsById` 混用。
纯内容修改和删除 tempo 也必须让旧/新版本分别得到各自阶梯。

## 4. 允许的实现自由（这些**不是**不变量，别为了对齐而自找麻烦）

| 内核里的写法 | 你可以在目标语言里换成 |
| --- | --- |
| `Rat` 精确有理数 | 定长 `i64`/`u64` 分数对 + 溢出回退大整数；或直接上 GMP |
| `History` 不可变列表树 | `Arc`/`Rc` 持久化树、im 风格 HAMT、数据库行 |
| 内容摘要比较 | BLAKE3 / SHA-256 / xxh3，只要**同一底料得到同一摘要**且碰撞概率可接受 |
| `Except` 标签错误 | Rust `Result<T, E>`、TS 判别联合、Python 异常或返回值——形态随意，**可区分性**必须保留 |
| 稳定插入排序 | 任何稳定排序；不稳定的排序会破坏 `PhonologyRef` 的成员序 |
| 模块切分 | 可以合并小模块，但**依赖方向**不能反转 |

判据只有一条：**`*Checks.lean` 里的 721 个场景，在你的实现上必须全部给出同样结果**（用 `--emit-vectors` 导出后回放）。

## 5. 非目标（不要塞进内核）

- G2P / 分词 / 罗马音化（属于声库与引擎适配层）
- ONNX 推理、模型拓扑、显卡后端
- 音频解码、混音、限幅、播放线程
- UI 布局、交互手势识别、撤销按钮的视觉反馈
- 具体的工程文件格式、数据库 schema

内核只描述**语义**。任何"为了跑起来"而引入的运行时细节，都应该留在内核之外。

## 6. 移植工作流（推荐顺序）

1. **先跑通验收**：`lake exe neume_core --emit-vectors vectors.json`，用向量驱动目标语言的测试（`op` 级直接回放，`trace` 级按顺序重放；当前导出没有 `assert` 级）。不要先写实现再补测试。
2. **按层推进**：L0 → L1 → … → L6。每层跑完该层对应的 `*Checks` 再进下一层。
3. **定义照抄，证明跳过**：`*Laws.lean` 是"这条规则为什么不能被删"的说明，移植时读它，但不移植它。
4. **遇到定理看不懂**：去看对应的 `*Checks` 算例，算例比证明好读，且同样是权威的。
5. **不要发明 API**：内核的函数签名就是最小心智模型。目标语言可以包一层 ergonomic API，但底层语义必须能对上。
6. **冲突时以定理为准**：文档、注释、你的直觉与定理冲突时，定理赢。

## 7. 陷阱清单（真实踩过的坑）

- **用浮点存 tick**：会在跨 `tempoWarp` 复合后累积漂移，最终让"看起来没变"的编辑产生假冲突。
- **把 melisma 组当状态存**：删头后组不会自动晋升，UI 会出现"孤儿续音"。
- **检查提前返回**：用户修完第一个错误才发现还有五个，交互体验崩塌。
- **pin 底料钉太多**：把 probe 物化的音素序列钉进身份，会让"同音字改词"这种无害编辑炸掉全部 pin。
- **输出级联整体回滚**：下游 pitch 失败把已算好的 duration 一起丢掉，用户白等一次渲染。
- **在静态阶段裁决 probe 的事**：静态阶段拿不到运行时事实，裁决必然误判。

## 8. 提交前自检

- [ ] `lake build` 无新增 warning
- [ ] `lake exe neume_core` 全绿
- [ ] `--emit-vectors` 仍能导出，且条数与 `lake exe neume_core` 打印的一致
- [ ] 没有引入 `sorry` / `admit` / 自定义 `axiom`
- [ ] 若改了语义：`README.md` 的检查条数与不变量清单已同步
- [ ] 若加了定理：`#print axioms` 只出现 `propext`、`Classical.choice`、`Quot.sound`
