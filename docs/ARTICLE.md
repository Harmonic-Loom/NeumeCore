# 从编辑器语义到可执行数学：Neume 内核形式化笔记

> 状态：已完成 Tamale 与 Coconut 全层，以及 Neume D1 显式 melisma 分组、D2 分窗与可重放缓存、D3 stable phonology ref、D4 pin carrier 与生命周期编排、D5 模型输出干预、轻量纯状态机（`RenderJob` / `MixRouting` / `GlobalsGate`）、跨层手势降级联动，以及 `Generic` 公共编排（候选/已验证产物门禁、多阶段链、单遍拓扑求值、内容寻址缓存、与通道无关的锚点闭包）的可执行实现与机器检查证明（119 个 `.lean` 文件、575 条公开定理 / 含私有引理 778 条、721 项可执行检查，0 `sorry`，零外部依赖）。

## 摘要

Neume 的可移植性不应建立在“另一种语言也能读懂这些模块”上，而应建立在一组语言无关、可执行、可测试、可证明的语义定义上。本文记录如何从 Elixir 实现中逐层抽离出这套零依赖 Lean 4 内核——从最底层的分段坐标 `Warp` 出发，经由身份空间 `Space`、跨坐标系 `WarpProvider`，一路搭到多轨聚合 `Workspace / Command`、分支历史 `History`、引擎无关渲染检查 `Resolve`、Neume D1 音节分组代数、D2 分窗与缓存等价、D3 稳定音素引用、D4 pin carrier 与生命周期编排、D5 模型输出干预与级联管线、轻量纯状态机以及跨层手势降级联动，并展示形式化证明如何反过来暴露实现与直觉之间的真实边界。

## 1. 为什么从 Warp 开始

编辑会删除、拉伸或移动坐标区域。一个锚要跟随编辑，不能只问“元素 ID 还在吗”，还要问旧坐标中的支撑集在新坐标中是否有像。Tamale 把这个问题收敛为精确有理数上的分段单调偏映射。

Warp 足够小，却包含编辑器内核的典型困难：部分性、复合、边界、显式丢失，以及实现约定与通常数学记号并不完全相同。因此它比直接从 History 或 pin 开始更适合验证形式化路线。

## 2. 值与运算

坐标定义为 Lean `Rat`，其表示自动满足约分和正分母。一个 `Piece` 包含旧区间和新区间的四个端点；合法性 `Valid` 要求两个区间都严格递增。

基础可执行定义包括：

- `Piece.eval` / `evalInverse`：段内插值与反解；
- `Warp.evalAt`：点传输；
- `Warp.compose`：带定义域交集的偏复合；
- `Warp.invert`：交换新旧坐标；
- `Warp.mapInterval`：完整、部分和完全未覆盖的三值结果；
- `Warp.fromSegments`：合法段装配与布局检查。

这些定义不调用外部服务，不读取时钟、文件或随机数。

## 3. 普通函数复合为什么不够

设内层把 `[0,1]` 恒等映到 `[0,1]`，外层把 `[1,2]` 映到 `[10,20]`。普通点式复合仍在 `1` 处有定义，值为 `10`；Tamale 的 `compose` 却返回空 Warp。

原因是实现只保留严格 `lo < hi` 的交集，孤立相切点不形成区间段。这不是可以忽略的实现细节，而是 transport 语义的一部分。本工程同时给出：

- 可执行对照检查 K04/K05；
- 机器检查定理 `compose_drops_zero_length_tangent` 与 `tangent_point_is_undefined`。

因此，在一般合法 Warp 上建立代数律时，必须以这种严格正测度交集语义为准。

## 4. 点与区间在共享端点处并不一致

对含跳跃的 Warp，`evalAt` 在共享端点选择第一段；非点 `mapInterval` 则选择实际贡献正长度覆盖的段。点区间又沿用第一段规则。

这说明“把区间看成两个端点分别映射”并不成立。区间算法必须保留覆盖片段、缺口和端点来源；实现据此显式构造 `Fragment` 与 `lost`。

## 5. 对照测试不是附属品

第一版 Lean 复合曾错误地对内层交集端点做正向插值，得到旧定义域 `[4,8]`；Tamale 的正确结果是反解后的 `[1,2]`。K01 立即报告了这一差异。

另一处测试也反过来校正了书写测试的人：一组两段 Warp 的复合定义域是 `[1,2]`，像为 `[10,14]`，最初把内点 `3/2` 的像 `12` 误写成区间起点像，运行后即刻暴露。

这个偏差说明：把代码写成数学记号并不会自动得到正确语义。随着模块向上生长，可执行场景矩阵从最初 39 项扩展到 141 项、260 项、282 项、292 项、305 项、344 项，再到目前的 **721 项**（Coord/Warp 46 + Temporal 95 + WarpProvider 48 + History 47 + Workspace/Command 52 + Resolve 22 + Syllable 10 + PhonologyRef 13 + Pitch 14 + Pin 18 + PinLifecycle 33 + PinTransfer 71 + CurveChannel 26 + PinBinding 17 + Anchor 25 + GridAnchor 24 + Output 36 + Windowing 20 + RuntimeSpec 22 + Gestures 15 + Generic 61 + GenerationGraph 6）。它们作为 Lean 规范的一部分，与 Elixir 语义逐段对照，并已支持通过 `lake exe neume_core --emit-vectors <path>` 导出 JSON conformance vectors 供跨语言回放。

## 6. Warp 代数律、求值与区间完备刻画

在第一阶段验证了“无 Mathlib 的 Lean 工程可同时计算与证明”之后，第二阶段正式补齐了早期列出的一批一般命题（见 [Theorems.lean](<../NeumeCore/Temporal/Theorems.lean>) 与 [EvalLaws.lean](<../NeumeCore/Temporal/EvalLaws.lean>)）：

- **一般 `Warp` 代数律**：通过 `Piece.swap` 对偶（`swap_eval`、`subPiece_eval`、`subPiece_evalInverse`）与等价列表谓词 `ValidList`，证明了任意合法 `Warp` 上的 `invert_valid`、`invert_invert`、`compose_valid`、`compose_invert`（反序分布律）与 `compose_assoc`（严格正交集复合的结合律）。
- **`evalAt` 对应定理**：明确区分共享端点与开区间内点，证明了 `evalAt_interior`、`evalAt_invert_of_interior`、`evalAt_compose_sound` 与 `evalAt_compose_interior`。
- **`mapInterval` 覆盖与缺口划分**：通过 `fragments_invariants` 与 `gaps_partition`，证明了 `mapInterval_ok_covers_all`、`mapInterval_clip_partition` 与 `mapInterval_undefined_iff`——即任何非点输入区间都被精确划分为无重叠覆盖片段与缺失旧区间，既无遗漏也不重算。

## 7. 从坐标传输到身份传输与永久墓碑

仅有 Warp 还不能复现编辑语义。内核因此补上了六种 Op、带永久墓碑的线性 Space、三种 Anchor 和日志 Transport。身份引用正常消失是 `undefined`，晚生引用、未来版本、日志截断和 provider 失败则是 `error`；二者不再共享含混的动态 tuple。

三个细节尤其容易被“更合理”的实现悄悄改变：adjacency 只看 head，所以中间断裂后恢复不会留下痕迹；Relative 的偏移在 transport 时不检查顺序，也不随宿主伸缩；Metric 的 covered 已是新坐标，而 lost 仍是旧坐标。

在 [SpaceLaws.lean](<../NeumeCore/Temporal/SpaceLaws.lean>) 中，上述运行时约束被进一步收敛为完整状态与日志不变量 `Space.Valid`（活动 ID 与 `seen` 无重、`ids ⊆ seen`、日志版本号严格递增且落于 `(baseVersion, version]`、每条日志非空且满足 `Op.WellFormed`），并证明了：

- `new_valid`、`applyOp_valid`、`applyBatch_valid`、`truncate_valid`；
- 永久墓碑不复活定理 `deleted_stays_dead`；
- 良构空间永不触发内部畸形日志错误 `Transport.never_invalidLog_of_valid`。

## 8. Lean-only 冷启动复现

第一阶段还做了一次信息隔离实验：新 Agent 只能读取本目录的 `.lean` 源码，不能读取 README、本文、Elixir 或 Coconut。它用 Python 标准库 `Fraction` 和不可变 dataclass 独立实现了 Warp、Op/Space、三类 Anchor 与 Transport，并运行 113 项自测。主代理随后用未提供给它的 22 个场景验收，全部通过，覆盖错误优先级、原子性、相切点、jump 端点、head adjacency、Relative 投影时机以及 Metric fold/clip。

这不是形式化证明提取，也不证明 Python 与 Lean 在所有输入上相等；它证明的是更具体的工程命题：Lean 源码已经包含另一个 Agent 写出可运行实现所需的核心语义。Python 实验只在一次性工作目录中进行、未入库，不是第二份生产实现。

## 9. Coconut WarpProvider 与跨坐标系 Tempo 复合

Transport 规定如何折叠 Warp，却不规定音符编辑和曲速变更如何构造 Warp。[WarpProvider.lean](<../NeumeCore/Editing/WarpProvider.lean>) 与 [TempoWarpLaws.lean](<../NeumeCore/Editing/TempoWarpLaws.lean>) 落地了 Coconut 的整套非 ripple Warp 构造器：

- **同域非 ripple 构造**：把单批 `retime`/`delete` 转为局部 `WarpIntent`，经重叠折叠（`mergeOverlaps`）、域铺砌（`tile`）与水线单调裁剪（`enforceMonotone`）装配出分段映射，并证明 `warpFromIntents_valid`（凡构造成功必满足 `Warp.Valid`）。
- **跨坐标系 Tempo 复合**：以精确整数 `milliBpm`、有理 `frameRate` 与 `tpqn` 构造 `tick → frame` 阶梯映射 `tempoWarp`；通过连续贴接链不变量 `ContiguousAbut` 证明 `tempoWarp_valid`，并证明 `tempoWarp_covers_frames`——只要按最坏速率上界 `tickPreimageBound` 展开 tick 域，所有非负 `:frame` 锚在 `T⁻¹` 下都获得完整覆盖、绝不因定义域截断误判 `clip`。由此进一步证明了 `tempoShift_valid`（`T_new ∘ T_old⁻¹`）与 `buildFrameOverTick_valid`（`T_new ∘ W_tick ∘ T_old⁻¹`）。

## 10. 泛型分支 History：两层解耦与意料之外的边界发现

在进入 Coconut 上层编辑历史时，一个关键架构决策是**不要把 `History` 和 `Workspace` 搅在一起证明**。[History.lean](<../NeumeCore/Editing/History.lean>) 将分支历史抽为对 `(S, C, exec)` 参数化的纯引擎，仅要求执行函数满足一条重放一致性契约 `ReplayConsistent`。

[HistoryLaws.lean](<../NeumeCore/Editing/HistoryLaws.lean>) 证明了整套 §12 语义：

- **无 fuel 良基物化**：因为所有非根边满足 `parent < k`，`materializeAt` 与 `replayStepsAt` 按 `k : Nat` 良基递归天然终止，同时显式拒绝畸形环路。
- **§12.3 复杂度承诺的精确证明**：设计文档承诺“任意节点向上至多回溯 `checkpoint_interval` 条边即可命中 checkpoint”，但树允许任意分叉与 `squash`。证明过程揭示了一个极其干净的全局归纳不变量：因为非根边要么连续递增（`k = p + 1`），要么父节点在分叉瞬间已被补上 checkpoint，且每 `checkpointInterval` 号必落 checkpoint，所以任意节点 `k` 的重放边数精确满足 **`d ≤ k % checkpointInterval < checkpointInterval`**（`replayStepsAt_le_mod` / `replayStepsAt_lt_interval`），跨越任意分叉与压缩恒成立。
- **Vim `g-`/`g+` 与多 frontier `squash`**：证明了 `undo`/`redo` 逐位互逆、从末端清扫精确遍历窗口内全部 `nodes.length` 个状态（含跨分叉传送），以及 `squash` 把所有父节点跌出窗口的 frontier 节点同步物化为新根且对全部幸存节点严格保义（`squash_stateAt_kept`）。
- **形式化反哺实现的真实发现**：证明 `restore` 健全性时发现，窗口经过 `squash` 后可能同时存在**多个 frontier 根**（`k > rootSeq` 且 `parent = none`）。只检查 `rootSeq` 的 checkpoint 不足以保证全窗口可物化；`restore` 的充要守卫必须同时检验键唯一性、窗口稠密性、全部 `parent = none` 根（含所有 frontier 根）均持有 checkpoint 且无多余 record、以及全部非根节点满足 `rootSeq ≤ parent < k` 无环约束。

## 11. Track / Workspace / Command 与端到端闭环

在 [Track.lean](<../NeumeCore/Editing/Track.lean>)、[Workspace.lean](<../NeumeCore/Editing/Workspace.lean>)、[Command.lean](<../NeumeCore/Editing/Command.lean>) 与 [WorkspaceLaws.lean](<../NeumeCore/Editing/WorkspaceLaws.lean>) 中，底层 `Space`/`WarpProvider` 与上层 `History` 最终接通为完整的 Coconut 编辑状态机：

- **稀疏截断的基线保持**：将 `Track.truncate` 对 `spansByVersion` 和 `versionClock` 的裁剪统一抽象为 `truncateVersioned`，无条件证明了 `latestAt_truncateVersioned_ge`（对任意版本表与 `cut ≤ v`，截断前后查询恒等）与 `latestEntry_truncateVersioned`（`latestSpans` 恒等），从而同时保住存活日志的 `spansAt`/`editVersionAt` 与三表对齐校验。
- **写时 Transport 与 Tempo Echo 的守恒与隔离**：证明了写时 `transportPatches` 与回声 `applyEcho`/`killFrameAnchors` 的 patch 数量严格守恒（绝不静默蒸发）；并形式化钉死了 Tempo Echo 的三条禁令——未触及 `"global:tempo"` 为空操作、**同批已触及轨绝对跳过 echo**（避免在 `frameOverTick` 之后二次迁移）、`:frame` 域音频轨与非 `:frame` 锚原样不动。
- **Patch 身份与 tempo 历史**：Workspace 以单调 `nextPatchSeq` 铸造 ID，Track 以 `seenPatchIds` 永久禁止复用；`patchesAdd` 与 `addTrack` 也执行归属、ID 和锚点检查，删轨后的同名重建由 `seenTrackIds` 拒绝。tempo 按 `editVersion` 保存完整快照，避免历史 span 错配当前元素值。
- **11 种命令的重放一致性桥梁**：将写时 ID 生成参数化为纯函数 `PatchIdMinter`（缺 ID 时铸造，resolved ID 原样透传），对全部 11 种命令证明了 `Command.execute_idempotent`：无论 live 执行时是否校验外部乐观锁或铸造新 patch ID，重放其返回的 `resolved` 命令必精确回到同一 `(ws', resolved)`。

这条定理直接满足 C1 的 `History.ReplayConsistent` 契约——不需要为 `Workspace` 重写任何一条历史树证明，[WorkspaceLaws.lean](<../NeumeCore/Editing/WorkspaceLaws.lean>) 末尾直接实例化出 `WorkspaceHistory.run_valid`、`undo_redo_roundtrip` 与 `restore_toSnapshot`，实现从底层有理数 `Coord` 到顶层多轨分支 `History` 的全链路机器证明闭环。

## 12. 引擎无关的 Resolve 与 Coconut 全层封顶

Coconut 层的最后一块拼图是渲染前检查与端口折叠（[Resolve.lean](<../NeumeCore/Editing/Resolve.lean>)、[ResolveLaws.lean](<../NeumeCore/Editing/ResolveLaws.lean>)）。这一层刻意保持对上层领域完全盲视——不知道音素、声库、ONNX 或 Pure-FP，仅以多态 `ChannelSpec`（`resolveStage : static | probe`、`projection`、`target`）和抽象摘要函数 `digest : Base → String` 建模整条两阶段流水线：

- **两阶段总守恒与无短路聚合**：证明 `transportAll_conservation`、`resolveAll_conservation` 与端到端总守恒 `resolve_total_conservation`——工作区全部轨道（含 globals）上的每一条存活 patch，要么顺利通过两阶段进入 `resolved`，要么化为四类可见 `CheckEntry`（`transport | unknownChannel | conflict | projectionFailed`）之一，绝不静默丢弃或提前短路；
- **一票否决与 `:probe` 阶段豁免**：证明 `runCheck_passed_iff`（`passed ↔ transportEntries = [] ∧ resolveEntries = []`）、任意单条失败即整体否决（`runCheck_single_transport_vetoes` / `runCheck_single_resolve_vetoes`），以及 `:probe` 阶段对 `projection` 与 `digest` 完全不敏感（`resolveOne_probe_ok` / `resolveOne_probe_projection_irrelevant`），但锚点死亡仍由阶段一静态捕获；
- **端口折叠与写时/检查时传输幂等性**：证明 `foldResolved` 产出的干预表端口键严格无重（`foldResolved_keys_nodup`）且同端口后写覆盖前写（`foldResolved_append_last_write_wins`）；并串接 `Space.Valid` 与 `Workspace.Valid` 证明了 `transportAll_aligned_zero_dead`——经写时 transport 对齐到轨道当前版本的合法锚点，在检查期再跑 `Resolve.transportAll` 必然零死亡且锚点原样不变。

至此，Tamale + Coconut 的纯函数编辑与检查内核已全部闭合。

## 13. Neume D1：组是派生关系，不是持久对象

D1 把 `Neume.Syllable` 的显式 melisma 语义抽成 [Syllable.lean](<../NeumeCore/SVS/Syllable.lean>) 与 [SyllableLaws.lean](<../NeumeCore/SVS/SyllableLaws.lean>)：持久事实只有音符 ID、tick 区间和原始续音旗标；`headId`、`memberIndex` 与实际生效的 `isContinuation` 全部按输入顺序重新计算。续音只在存在直接前驱且 `previous.endTick = item.startTick` 时成立，否则旗标静默失效。

这组看似直观的规则由 10 条一般定理钉死：长度和 ID 投影守恒、首项必为头、每个 membership 都能找到真实组头、同组序号连续，以及三条编辑手势定理——删头后首个续音晋升并把后续序号整体减一、出缝后旗标失效、拆分后的右子继承左子所在组并恰好递增一个序号。删头定理还明确保留“没有可贴接的新外部前驱”条件；若中间删头后与前组贴接，续音应当并入前组，而不是无条件晋升。

形式化也迫使我们补上一个直觉表述容易漏掉的前置条件：全局按 `headId` 过滤并断言序号等于 `List.range`，必须要求输入音符 ID `Nodup`。否则两个不同时间的组若复用同一 ID，过滤结果会把两段 `0, 1, ...` 拼接起来，原命题事实上不成立。Lean 证明没有放宽这条语义，而是把 ID 唯一性显式写进定理。

## 14. Neume D2：分窗优化必须保住既定语义

D2 把 `RestSplit3Beats` 抽成 [Windowing.lean](<../NeumeCore/SVS/Windowing.lean>) 与 [WindowingLaws.lean](<../NeumeCore/SVS/WindowingLaws.lean>)。三拍阈值和前 1 后 2 拍归属仍是启发式，但启发式参数不妨碍分窗投影具有严格不变量。内部 `ContentBlock` 保留原音符，只有最终 `Window` 投影为 ID 列表，因此守恒和包络证明不需要从 digest 反推音符来源。

26 条一般定理覆盖稳定排序置换、音符/ID 守恒与无重、窗口完整包络、相邻不交叉、相邻音符同窗/分窗的精确三拍阈值和死区长度。局部性没有被写成过强的“编辑第 k 窗，其余必不变”：`mergeSpans_append_of_cut` 明确要求大空隙切分仍然存在，`ownershipLoop_prefix_local` 给出后缀变化下的前缀逐位不变，`ownershipLoop_suffix_local` 则以完整 `AdjacentCut` 和正 beat 为前提证明右块及后缀与左前缀无关。

Pure-FP 在这里不是 ONNX 工艺，而是 `RenderKey = { inputs, noise }` 上的普通全函数：完整输入和显式噪声相同，渲染结果就相同。分窗局部性提供复用机会，可重放性提供内容寻址的前提，`CacheSound` 再把每个命中约束为同 key 的新鲜结果；`cachedRenderAll_eq_fresh` 因而证明任意命中/未命中组合都等于全部新鲜渲染。这条等价只针对既定分窗语义，不推出整轨一次性渲染的声学等价，也不替代实际性能 benchmark。

## 15. Neume D3：位置性引用也必须确定解析

D3 把 stable phonology ref 抽成 [PhonologyRef.lean](<../NeumeCore/SVS/PhonologyRef.lean>) 与 [PhonologyRefLaws.lean](<../NeumeCore/SVS/PhonologyRefLaws.lean>)。unit 是 D1 的组头 ID，segment 是组内成员序号与成员内音素序号；具体音素序列只通过 `NotePhonemes` oracle 注入，因此这层证明不涉及任何词典、G2P 或 worker。

`unitsFromGroups` 对任意 membership 列表执行去重、过滤和稳定插入排序。往返证明则利用 D1 的 `List.range` 连续编号：派生组的成员列表已经有序，排序保持不变，且 `memberIndex` 位置精确取回原 membership。由此，`resolve_segmentOf_roundtrip` 不需要逐个音符算例就证明了任意合法 ref 都回到原音符的原音素。

另外四条失败定理分别隔离 unit 不存在、member 越界、音素序列缺失和 index 越界，所有失败都返回原始 ref，绝不退化为“选一个近似音素”。`redirect_preserves_phoneme_target` 与 `redirect_out_of_range` 则钉住 repatch 的机械边界：锚定音符仍存活时只重写 unit/member、保留 index；界内解析保义，序列缩短后确定性失败。是否报告 `:degraded`、是否落历史边属于编辑器历史状态机，不在纯引用层复制。

## 16. Neume D4：carrier 决定身份爆炸半径

D4 把 pin 的持久化身份抽成 [Pin.lean](<../NeumeCore/SVS/Pin.lean>) 与 [PinLaws.lean](<../NeumeCore/SVS/PinLaws.lean>)。descriptor 由 payload schema 分派 carrier/base，而不是由最终 runtime 端口反推；seed、backend、Pure-FP manifest 和 worker 路径没有进入任何底料字段。

19 条定理把 survival matrix 变成可机检契约：`Pin<S>` 只钉 track/note origin 与 `note_tick`，所以改词、换声库、改音高和拖动不炸，merge 吸收或跨轨 origin 变化必炸；`Pin<Co<S,Ph>>` 另外钉 unit、全组 lyric/phonemes 和字典级 phonology digest，所以组外编辑不炸，组内输入事实、dictionary 或组头迁移必炸。legacy 载荷已退役，不再有独立语义。

位置性 ref 的安全边界因此清晰：D3 负责确定性解析和机械重定，D4 的 base 负责先让语义漂移显式冲突，repatch 才允许重签。纯 score 载荷不触发音素 probe；涉及模型输出的替换被隔离墙拒绝，不存在 legacy 回退路径。最后，`pinChannelSpec` 直接复用 C3：静态 projection/digest 对 probe payload 放行，但 transport 死亡仍在 Neume 裁决之前一票否决。

## 17. 从 D4 生命周期编排到 D5 输出干预、状态机与手势联动

在 D4 静态底料之后，内核继续补齐了四层核心编排语义：

1. **D4 Pin 生命周期编排**（[PinLifecycle.lean](<../NeumeCore/SVS/PinLifecycle.lean>)、[PinLifecycleLaws.lean](<../NeumeCore/SVS/PinLifecycleLaws.lean>)，35 条公开定理）：把 `describePayload` 通道隔离、`ensurePhonologyDigest` 声库缺失门禁、`expressible` / `redirect`、完整 `Lower.lower`（非输出 later-write-wins 与输出 `ambiguousOutputPins` 拒绝）、`adjudicate` 跳过 `modelOutputV1`、三阶段 `checkedProbe`（静态短路、lowering 失败仍聚合身份冲突），以及 `repatch`（全降级零边、混合单边）与 `replacePin` 接入统一 `SvsHistory` 一步 undo 精确还原。
2. **D5 模型输出干预与级联管线**（[Output.lean](<../NeumeCore/SVS/Output.lean>)、[OutputLaws.lean](<../NeumeCore/SVS/OutputLaws.lean>)，37 条公开定理）：建模 `model_output_v1` 局部投影、精确有理数线性插值、`merge` 同阶段快照隔离与上游否决、`OutputPipeline`（Duration → Pitch → Result 级联且 pitch 失败保留 duration 投影）以及 `OutputEditor` 与 `replace_pin` 共同构成的 普通 ↔ `modelOutputV1` 双向隔离墙。
3. **轻量纯状态机三件套**（[RuntimeSpec.lean](<../NeumeCore/SVS/RuntimeSpec.lean>)、[RuntimeSpecLaws.lean](<../NeumeCore/SVS/RuntimeSpecLaws.lean>)，27 条公开定理）：`RenderJob` 五态纯值状态机、`TrackMix` 校验与 `solo`/`mute` 路由矩阵（载荷无关性）、以及 `GlobalsGate` 无短路门禁与 `TrackGlobals` 合并/无壳清理/无变化不落边。
4. **跨层手势降级联动**（[Gestures.lean](<../NeumeCore/SVS/Gestures.lean>)、[GesturesLaws.lean](<../NeumeCore/SVS/GesturesLaws.lean>)，11 条公开定理）：把 `SplitNote`（右子自动补 melisma 旗标并接续组）、`MergeNotes`（`into` 留内容、被吸收 pin 由原生 `Transport` 重定签并显式报告 `movedPins`、触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`）与 `DragNoteAcrossTracks`（清除 melisma 旗标、源 pin 被判死进墓地且零迁移）编译为标准 `SvsCommand.batch`，接回 D1/D4/D5 与单边 `SvsHistory` undo。

与这几层并行，`SVS/Workspace` 把原先分散在 `PinLifecycle` 与 `Gestures` 的平行状态收敛为唯一的 `SvsWorkspace` / `SvsHistory`：Patch 的锚点对齐不再存布尔字段，而是按 `Space` 与写时 `Transport` 现场推导，手势因此只剩「规划命令」一件事。`Generic/` 侧补上不依赖 SVS 类型的公共编排：[`Artifact`](<../NeumeCore/Generic/Artifact.lean>)（候选/已验证产物门禁）、[`StageGraph`](<../NeumeCore/Generic/StageGraph.lean>)（含独立 Result 节点的 N 阶段链）、`DependencyGraph.evaluateAll`（单遍拓扑求值，与参考递归求值逐点等价）与 [`ContentCache`](<../NeumeCore/Generic/ContentCache.lean>)（`StepKey` / `BlobRef` / `cachedRun`，命中前校验引用仍存活）。

## 18. 接下来往哪里走

Neume D1–D5、轻量纯状态机、手势降级联动与跨语言 JSON conformance vector 导出（`--emit-vectors`）均已闭合；并发与任务取消协议仍保持边界清晰，留给 TLA+ 单独建模。

最终目标始终如一：不是写一篇装饰公式的文章，而是沉淀一套能独立替换宿主语言的语义资产——Elixir 是当前原型，Lean 是可执行参考与机器证明基座，未来的跨语言生产实现则受同一组定理与场景矩阵的硬约束。
