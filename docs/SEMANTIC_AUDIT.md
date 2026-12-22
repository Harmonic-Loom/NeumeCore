# 语义资产盘点：我改的那段滑音还在吗？

> **历史评审快照（非现行验收规则）**。本文记录当时对 Lean 模块的语义盘点与候选设计；此后仓库已陆续补齐 `OutputPin.feature` 逐帧容差/`frameWarp` 等距平移证明以及二维特征通道实例 `Instances/GridAnchor`，现行行为请以 [ARCHITECTURE.md](ARCHITECTURE.md)、[GENERIC_ARCHITECTURE.md](GENERIC_ARCHITECTURE.md) 与 [PIN_AUDIT.md](PIN_AUDIT.md) 为准。

## 1. 同一笔，三种意图

机器唱出一段滑音，你在峰顶画了一笔。每拍 480 tick，原速 120 BPM，每秒 100 帧，从零点算起，240 tick、250 ms、帧坐标 25 恰好重合。现在改成 60 BPM，重新生成后峰顶出现在 430 ms：

| 当初想改什么 | 不变的量 | 现在落在哪里 |
| --- | --- | --- |
| 半拍处要有这个控制点 | 240 tick | 500 ms，帧 50 |
| 时间线上 250 ms 的位置 | 250 ms | 120 tick，帧 25 |
| 把机器唱出的这个峰压低 | 可辨认的那个峰 | 若唯一匹配，430 ms，帧 43；找不到就不能自动落笔 |

430 ms 是假设观测值，不能从 BPM 推出。帧号也只有给出原点和帧率后才能换算。时间线锚还需说明剪接时是固定还是随素材移动。**画在 tick 网格上，不代表目标就是某个 tick。** 全换成 frame 也没有回答“是哪一个峰”。

形状锚定可以不认识谱表或速度：它只需要通道的原始机器输出、局部范围与匹配规则。乐谱和速度可以帮助预测去哪里找，也可能让机器重算，但不直接裁决目标是否还在。反过来，明确写在拍点上的控制曲线不需要靠机器唱出同一个峰才能成立。

## 2. 今天的代码保护什么

| 路径 | 查找与比较 | 写入坐标 | 没有保证什么 |
| --- | --- | --- | --- |
| `scorePitchV2`、`pitchCurveV2` | `SVS/Pin.lean` 选择 `scoreRegionV1`，看轨道、音符和 `note_tick` 坐标约定 | `SVS/PinLifecycle.lean` 将音符起点加局部 tick 偏移，另查可表达性 | 不比较机器输出；同音符不代表同一滑音，缩短后偏移也可能越界 |
| `phonemeDurationV2` | `phonemeCorrespondenceV1` 加入组与音系事实 | 结构化音素引用 | 对应关系不是声学特征匹配 |
| `modelOutputV1` | `SVS/OutputCore.lean` 的 `project` 按 noteId 找段，取局部值、相对段形状、绝对帧边界和帧率；`mergeLoop` 比较摘要 | pitch 是投影内相对帧点，duration 是分段帧数 | 局部快照校验，不会在新输出中寻找相似特征；没有二维谱图匹配 |

`SegmentShape` 描述音素分段，不是曲线峰谷。`pitchSlice` 取所选段最早起点到最晚终点的整段，未必只是画笔覆盖的几帧。`merge` 保留修改前投影，这有助于避免拿自己的笔迹当机器特征。

- `SVS/OutputLaws.lean` 的 `project_detects_frame_shift` 证明只改 `frameOffset`，两次投影都成功时底料必不同。它不证明所有摘要函数都能区分，也不证明目标消失。删除绝对帧字段会改变旧契约。
- `project_detects_value_change` 和 `project_detects_segment_shape_change` 分别关注值与分段。`project_deterministic` 只是 `x = x`，不能代替这两类性质。
- `Editing/WorkspaceLaws.lean` 的 `Command.execute_idempotent` 从**同一前态**重放已解析命令。建议称重放一致性；不能推出在提交后的状态重复提交也成功。

## 3. 模块账本

路径相对 `NeumeCore/`，省略 `.lean`。同名 Laws 和 Checks 随定义归类。基本规则需要产品选择，派生值可从已有事实计算，策略在满足契约时可替换，参照实现用于检验其他实现。一个文件可能混合几种职责。

| 模块 | 资产 | 处置建议 |
| --- | --- | --- |
| Temporal/Coord、Types | 基本：精确坐标、区间和标签错误 | 保留；数值精确不代表坐标域正确 |
| Temporal/Warp、Theorems、EvalLaws、TemporalLaws | 基本：映射、复合、逆与未定义条件 | 保留代数性质，分段列表可换 |
| Temporal/Op、Space、SpaceLaws | 基本：编辑作用、版本与永久墓碑 | 历史回看不能变成复用删除身份 |
| Temporal/Anchor、Transport | 基本：序位、度量、相对引用如何越过编辑 | 复用位置运输，不把成功运输当内容匹配 |
| Editing/WarpProvider、TempoWarpLaws | 基本：按版本跨域；策略：排序、合并和铺片 | 保留跨域一致性，不由几何 Warp 推断生成结果 |
| Editing/History、HistoryLaws | 基本：分叉、重放、撤销；策略：检查点与压缩 | 保留可观察结果与重放界限 |
| Editing/Track、Workspace | 基本：身份作用域、原子修改、tempo 快照 | 作为工程事实来源，避免上层再传独立副本 |
| Editing/Command、WorkspaceLaws | 基本：写命令解析、提交与重放 | 保留单边事务，区分提交和重放 |
| Editing/Resolve、Generic/CheckEngine | 基本：阶段隔离、同阶段完整收集 | 共用引擎，保留领域适配 |
| SVS/Workspace、Syllable | 派生：轨道音符、贴接与续音组 | 不持久化第二份组或音符真相 |
| SVS/Windowing | 策略：内容块、阈值、切点归属 | 保留覆盖与归属，不让切窗自然成为 pin 身份 |
| SVS/PhonologyRef | 基本：结构化引用与明确失败 | 保留原引用，不拿最近特征替代丢失的音素 |
| SVS/Pin | 基本：各 schema 的输入投影与代际限制 | 保留旧格式解释，不推广为所有通道必须依赖音符 |
| SVS/PinLifecycle | 混合：检查、降为引擎输入、重挂、替换与提交 | 先收紧提交边界，保留纯规划供预览和证明 |
| SVS/OutputCore、OutputPipeline、Output | 基本：修改前快照、上游保留、输出分流；策略：插值和编排 | 保留严格快照，另验特征跟随 |
| SVS/Gestures | 派生：拆、并、跨轨手势编译；基本：身份变化与一步撤销 | 用作组合验收入口 |
| SVS/RuntimeSpec | 产品策略：任务、可听轨、全局门禁 | 与编辑身份分开，保留全量错误 |
| Generic/Protocol、ProtocolLaws、HistoryLaws | 公共表达：转换、观察、适用性、世代 | 事实相等不自动等于声学相似 |
| Generic/CheckPipeline、Repatch | 派生：阶段顺序、逐项报告与批量计划 | 计划不证明目标来自当前快照 |
| Generic/DependencyGraph、ComputationView | 基本：计算读取哪些事实、变化沿哪些边传播 | 上游重算不等于笔迹作废 |
| Generic/Artifact、StageGraph | 基本：候选需过门禁；策略：阶段组织 | 保留验证边界，缓存命中不是身份匹配 |
| Generic/Cascade、CascadeGraph | 参照与两阶段适配：上游成功可保留 | 输出仍用图适配；先证明替代实现保留失败结果再退役 |
| Generic/ContentCache | 策略：键、稳定化、脱水与恢复 | 按 `cachedRun_eq_fresh` 的前提评估替换 |
| Instances/ScoreAdapter、BodyModel、ComputationExamples | 实例：乐谱身份、离散资源和计算传播 | 交叉验证公共接口，不把资源模型当生理定律 |
| Instances/OutputCompatibility | 参照：输出编排与旧实现等价 | 保留独立输出规格；Pin 编排参照已退役 |
| Checks/、根目录 Main | 场景验收，不是对所有输入的证明 | 合并重复的 `DecidableEq Except` 测试设施，保留场景名 |

## 4. 第一轮修复前的组合缺口

以下为历史基线。现行接口和回归项见 [ADR-001](ADR-001-EDITING.md) 第 3 节；`runRepatch` 已不接受外部计划。

以下为借用 `Checks/PinLifecycleChecks.lean` 夹具的额外探测，不在当时的 505 项检查中（现行总数见 README）。它们描述公开函数接收这些参数时的行为，不代表 UI 一定会构造这些输入。

| 最小输入 | 当前结果 | 建议验收条件 |
| --- | --- | --- |
| `vocal` 有 `lp1`，`other` 为空。对 `vocal` 规划重挂，候选同 ID 却自报 `other`，随后在 `vocal` 执行 | `vocal` 清空，`other` 得到 `new`，测试摘要为 `sr:vocal:n1` | 从同一快照按轨道和 ID 取原件；伪造或过期计划不得写入 |
| `mkHistory` 只有轨道和 patch，没有 n1；外传 `notes` 含 n1 | `replacePin` 用新 ID 升级成功 | 工程入口从 `h.present` 取音符；宿主音系等额外事实注明快照 |
| 存活 `lp1` 替换为 `lp1`，对照组用全新 ID | 前者报 `patchNotAlive`，后者成功 | 保留底层 ID 冲突，失败不写历史 |

仅在 `planRepatchOne` 比较轨道仍不够：`runRepatch` 接受独立构造的计划和另传的轨道。应另测直接提交、计划后切换分支、两轨同名 patch 和成功后一步撤销。

## 5. 最小实验：先解释形状，再考虑新 schema

先用一维离散曲线。保存**修改前**的局部片段、中心点、搜索范围和修改动作。只允许平移，暂不允许拉伸或纵向移调。用精确相等枚举候选；这只是可证伪的实验，不是对所有声音的承诺。

模板 `[60, 62, 60]`，动作是“中心降低 1”，搜索范围限定在同一通道的局部窗口：

| 新机器输出 | 候选中心（从 0 计） | 期望 |
| --- | --- | --- |
| `[59, 60, 62, 60]` | 2 | 写成 `[59, 60, 61, 60]`，其余不变 |
| `[60, 62, 60, 62, 60]` | 1、3 | 报歧义，保留笔迹但不自动写入 |
| `[60, 63, 60]` | 无 | 未匹配，不吸附到最近峰 |
| `[60, 62, 62, 60]` | 无 | 拉伸超出实验允许的变换，不能宣称目标已消失 |

另测：只改显示网格不改机器数据，结果不变；候选移出窗口，不越界搜索；从同一原始输出重放，不叠加两次修改。旧 `modelOutputV1` 同时作对照，绝对位置变化仍遵守原契约。

二维谱图可以复用“局部证据 → 候选集合 → 唯一才写”，但证据需明确时间和频率两轴、局部掩码及允许的变换。时间平移不自动授权频率平移；两个相似谐波不能凭距离任选一个。特征提取可由宿主提供，内核能检查候选、范围与失败处理，不能仅凭候选列表证明提取器没有漏报。

首先请创作者裁决 `[60, 63, 60]`：若仍认作原峰，想压低 1 得到 62，还是固定为原先画出的 61？前者是相对修正，后者是绝对目标。**认出同一处，与认出后怎样改，是两个独立选择。** 在这个问题有答案前，不宜把所有旧曲线迁移成一种新 pin。
