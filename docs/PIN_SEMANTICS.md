# Pin 语义重整：支持集、坐标运输与计算失效

> **设计沿革（非现行契约）**。本文记录从“编辑影响矩阵 / 上游摘要”转向“支持集投影 / 坐标运输 / 计算失效分离”的提案讨论；现行行为以 [ARCHITECTURE.md](ARCHITECTURE.md) 和 [PIN_AUDIT.md](PIN_AUDIT.md) 为准。
> - **已落地**：统一证据判定、tick 投影、输出特征锚、二维特征通道盲测实例（`Instances/GridAnchor`）与三类压力算例；legacy 载荷已彻底退役。
> - **调整与未实现**：帧映射由宿主逐次提供，参考不建立计算依赖；非等距帧重采样尚未实现。

## 1. 背景与核心判断

Neume 的 pin 语义最初受到严格 DAG 的启发：pitch 等频道上的区间干预只依赖原上游的局部
span 或 feature 摘要。后续实现逐步引入生存矩阵、兼容规则、schema 世代和降级策略，并用 Lean
固定了当时的行为。

这段演化留下了一个概念问题：引用身份、适用性、计算依赖和格式 lineage 被压缩到
`base / digest / repatch / degrade` 附近。它们相关，但不是同一个问题。

本文的核心判断是：

> pin 对上游的语义支持集负责，对坐标边的可运输性负责；计算 DAG 对产物是否过期负责。

形式化可以验证规则的一致性和实现符合性，但不能单独证明规则符合创作者意图、声学结果良好或
产品具有市场价值。

## 2. 规则需要按来源和职责分类

“已经被证明”不等于“领域必然”，“当前实现中的硬不变量”也不等于“任何合理编辑器都必须如此”。

| 类别 | 回答的问题 | 示例 |
| --- | --- | --- |
| 结构不变量 | 系统是否仍然良构、可计算 | ID 无重、History 无环、重放一致、缓存健全 |
| 确定性约定 | 多种合理选择中选了哪一种 | Warp 端点优先级、Split 首子继承、Merge `into` 为首项 |
| 用户语义 | 一次编辑对用户意图意味着什么 | 跨轨是否携带 pin、Merge 后如何重定向、删除后如何降级 |
| 领域模型与启发式 | 领域对象如何表示或生成 | 显式 melisma、三拍分窗、线性插值、总帧预算 |
| 兼容与迁移 | 旧数据如何解释和升级 | legacy 输入底料、世代单调、schema 隔离、错误优先级 |
| 执行与优化 | 如何高效执行并保持参考语义 | checkpoint、DAG、分窗、内容缓存、静态/probe 编排 |

后续整理应为每条规则记录来源、职责、证明范围、用户可观察行为、替代语义和兼容成本，而不是
继续把所有规则放在同一个“硬”层级中。

## 3. Pin 附近的四种关系

### 3.1 引用身份

用户这段干预指向什么，例如某条音符的局部音高、某个音节的第三个音素。

它回答：编辑之后，是否仍是同一个用户意图？

### 3.2 适用性

当前对象和输入事实下，payload 是否仍可表达，例如音素下标是否存在、offset 是否越界、duration
数量是否匹配。

它回答：意图仍在，但还能不能执行？

### 3.3 计算依赖

哪些事实影响生成结果，例如歌词、音高、tempo、声库、模型版本、显式噪声和父阶段产物。

它回答：旧产物是否需要重算，缓存能否复用？

### 3.4 格式 lineage

payload 由什么 schema 产生，允许怎样升级、降级或迁移。

它回答：数据如何解释，旧工程如何保持兼容？

`Generic/Protocol` 已区分适用性，`Generic/ComputationView` 已区分计算投影。后续需要把同样的
边界明确带到 SVS pin 生命周期，而不是让计算 stale 成为 pin 身份冲突。

## 4. 从影响矩阵到支持集投影

DAG 的价值不只是把“编辑 × 频道”的二维表换成图，而是让节点声明实际读取的事实。

pin 不应默认依赖整个上游节点或全部祖先摘要，而应依赖解释 payload 所需的最小上游投影：

```text
support(pin, context) =
  context
  |> projectTo(pin.target)
  |> selectFacts(pin.requiredFacts)
```

“只依赖一个上游”本身并不保证局部性：一个上游可能是整个工程。多个上游也不必然过宽，关键是
投影是否精确。

支持集之外的变化应保持 pin 裁决不变；支持集之内的变化再进入运输、重签或适用性判断。

## 5. Base 是 payload 语义的函数，不是频道名的固定属性

同样是 pitch 区间干预，至少有三种语义：

| Payload 语义 | 上游 feature 改变时的合理结果 |
| --- | --- |
| 绝对覆盖：最终结果完全由用户曲线给出 | pin 通常保持；不依赖被覆盖的原 feature |
| 相对修正：始终在当前上游结果上附加 offset | pin 可继续保持，输出需要重算 |
| 冻结快照上的编辑：修改的是当时的上游结果 | 原 feature 支持集变化需要重签或显式处理 |

因此不能仅由 `pitch` 频道决定是否钉住原始 feature digest。必须先说清 payload 表示的是绝对值、
实时算子还是冻结快照。

当前 `scoreRegionV1` 只保存 track/note 与 `note_tick`，接近最小引用支持集；legacy `PinInputV1`
包含更多输入事实，其中包含明确的兼容语义，不应直接推广为所有新 schema 的模板。

## 6. Tempo 是坐标重参数化，不是普通内容变化

一条以 `note_tick` 存储的 pitch 曲线由相对 tick offset 和精确 pitch value 组成（绝对音高为
`Pitch`，相对偏移为 `Coord`）。tempo 改变时，音乐的
相对位置和 value 可以都不变，变化的是它们对应的绝对 frame。

```text
PitchIntent[note_tick]
        │
        │ lowering：加上 note.startTick
        ▼
Pitch[tick]
        │
        │ T(tempo)：tick → frame
        ▼
Pitch[frame]
```

现有实现已经包含这条路径的雏形：

- `deriveScoreRegionV1` 不读取绝对 tick 或音高；
- `lowerPitchV2` 只平移 tick offset，保持 value；
- `tempoShift` 构造 `T_new ∘ T_old⁻¹`；
- `frameOverTick` 组合 tempo 与 tick 域编辑。

因此 tempo 不应使 `note_tick` 中的用户意图失效，但可能使 frame 域产物 stale，或要求 frame 域 pin
运输和重签。

不同 payload 的坐标协变性不同：MIDI 点列可以移动位置并保持 value；冻结模型输出可能需要重新
提取；音频不能通过普通 Warp 就声称声学等价。坐标运输策略必须由 payload/schema 明确声明。

## 7. 变化传播需要携带证据，而不只是 Bool

计算 DAG 使用布尔 `changed` 足以表示保守失效，但 pin 适配还需要知道变化类型：

```text
FactsChanged          内容事实改变
CoordinateChanged W   坐标改变，携带 Warp W
TargetChanged         引用对象或结构改变
SchemaChanged         数据解释方式改变
```

建议的适配结果概念模型为：

```text
accepted              无需变化
transported W         可机械运输，并按规则重签
needsRebind           意图可能仍在，但需要显式承认新底料
inapplicable          当前负载确实无法表达
probeUnavailable      暂时无法判断，不等于不适用
stale                 仅计算产物过期，不是 pin 冲突
```

digest 相等是 `accepted` 的快速路径，不是唯一合法路径。纯坐标变化需要判断“是否在运输下保持”，
而不是只判断新旧摘要是否逐字相等。

## 8. Transport、rebind、degrade、 migrate 与 recompute

这些动作需要保持独立：

- **Transport**：结构或坐标编辑下，引用能否机械且唯一地保持。
- **Redirect**：派生位置变化后，能否机械重建地址。
- **Rebind / repatch**：是否承认同一意图绑定到一组新事实。
- **Degrade**：意图仍在但当前无法表达时，如何保留和呈现。
- **Migrate**：payload 如何跨 schema 转换。
- **Recompute**：输入变化后重新生成产物，不改变用户意图身份。

原则是：

> 机械迁移可以自动发生；语义承认必须显式发生；计算失效不应该冒充意图失效。

## 9. 值得形式化的核心命题

优先证明能够直接支撑可预测编辑体验的命题：

1. **局部性**：支持集之外的变化不改变 pin 裁决。
2. **运输一致性**：先运输 pin 再投影，与先投影再运输保持相同语义。
3. **坐标保持**：纯 tempo 变化不改变 `note_tick` 中的用户意图。
4. **失效隔离**：计算 stale 不推出 pin 不适用或身份冲突。
5. **重签可撤销**：显式 repatch 落在一条历史边，一步 undo 完整恢复。
6. **优化保持**：DAG、缓存和分窗只保持各自声明的参考语义，不额外声称声学等价。

形式化防止“说一套、做一套”；用户研究验证“说的是否是用户想要的那一套”。

## 10. 用户心智成本与发布风险

DAG、projection、digest 和 schema 是开发者的推理工具，不应成为用户必须学习的操作模型。
用户需要的是四条外部承诺：

1. 无关修改不会打扰我。
2. 移动、拉伸、变速时，能保留的干预会自动跟随。
3. 渲染过期不等于编辑失效。
4. 无法保留时，系统解释原因、保留数据并允许恢复。

这套机制主要降低时间漂移、错误复用、撤销不一致、静默错用和优化路径分歧等工程事故概率。
它不能直接保证音质、性能、表达力、生态兼容或市场价值。若把已证明的策略当作不可挑战的用户
真理，形式化反而可能延缓必要的产品修正。

## 11. 增量落地策略

语义目标是减量：减少连坐失效、重复特殊分支和用户必须理解的概念。

代码上采用先小增量、后减量的方式，不做全量大爆炸重写：

1. 补充支持集投影、变化证据和适配结果的最小契约。
2. 只接入 `scorePitchV2 × tempo` 纵向切片。
3. 复用现有 `ComputationView`、`ScoreRegionV1`、`lowerPitchV2` 和 `tempoShift`。
4. 验证支持集外编辑、tempo 保持和 stale 隔离。
5. 保持 legacy 与现有兼容检查不变。
6. 新路径验证后，再删除重复影响矩阵、整节点摘要依赖和 tempo 特判。

第一笔改动不应要求重写 Warp、Space、History、全部 schema 或整个 Generic DAG。

## 12. 关于形式化规模的判断

“小产品”不自动等于“小形式化代码量”。规模主要由语义分支数、schema 数量、坐标种类、兼容
组合和证明辅助成本决定，而不是由 UI 看起来是否复杂决定。

控制规模的目标应是：

```text
小型语义核心
+ 数据驱动或薄实例化的领域策略
+ 隔离的 legacy profile
+ 可复用的优化与历史定理
```

合理的验收标准不是立即减少总行数，而是：新增一种频道或 payload 时，只新增实例投影、运输策略
和必要检查，不修改核心 DAG、历史与坐标定理。如果每个新频道都要求修改通用核心，说明抽象边界
仍然不正确。

## 13. 待讨论问题

- 每类 payload 是绝对覆盖、实时相对算子，还是冻结快照编辑？
- 支持集投影与适用性投影可以共享多少定义，又必须在哪些地方保持不同？
- 坐标运输成功后，哪些 schema 自动重签，哪些必须显式 repatch？
- tempo 改变时，冻结模型输出应该运输、重新提取还是保留为历史快照？
- 如何把 `probeUnavailable` 与真正不适用清晰呈现给宿主和用户？
- 第一版最小契约能否只服务 `scorePitchV2`，同时不阻碍 phoneme duration 与 model output 后续接入？

## 14. 三类管线的压力测试

早期计划用呼麦和 Frame/Content 或直接声道建模的引擎作为极端案例。这个压力测试应当逼出
接口边界，而不是要求公共内核实现呼麦生理、神经网络或声道声学。

这里不预设具体引擎算法：Frame/Content 指内容表示与帧级声学或潜变量表示分离的引擎；直接声道
建模指可连续控制的发声主体/声道参数。若“声道”指多通道音频，target 还需包含 channel 轴，
下述密集区域与跨通道依赖问题仍然成立。

### 14.1 一般 SVS：结构化引用与机械坐标运输

典型链路为：

```text
Score → Phonology → Duration → Pitch → Acoustic → Audio
```

target 可以是音符、melisma unit、phoneme segment 和局部输出区间；support 是各 payload 实际读取的
score/phonology/feature 投影；note_tick、tick、frame 之间多有明确的机械运输关系。

这个实例主要验证：

- 支持集外编辑不连坐；
- tempo 只影响相应坐标投影，不破坏 note_tick 意图；
- 音素引用越界是适用性问题，不是计算 stale；
- Duration → Pitch → Audio 的计算失效与用户意图失效保持分离。

它是最适合首先落地的纵向切片，但不足以独自决定公共接口。

### 14.2 呼麦：同一主体上的耦合意图与涌现观测量

呼麦不能被公共语义简化为两条互不相干的音符轨。一个最小抽象也需要区分持续基频、泛音选择、
共鸣/声道形状与发声激励；泛音旋律是这些主体状态共同产生的观测，而不一定是可以独立写入的
普通 pitch 通道。

这带来四个压力：

1. **target 不一定是 note/phoneme**：可能是某个时间区域内的 drone、harmonic index、共鸣轨迹或
   articulation。
2. **绝对频率与谐波序号是不同 payload**：基频改变时，“保持第 n 泛音”的意图可以继续适用但输出
   stale；“钉住绝对 Hz”的意图可能需要重签或变为不适用。二者不得静默互换。
3. **单独适用的意图未必联合可实现**：基频、泛音目标和声道约束可能需要一个联合求解器裁决，
   逐 pin `applicable` 不足。
4. **物理耦合不强制展开成 DAG**：有反馈或联合约束的求解过程可以封装为一个节点；其内部正确性
   由领域实例自己的契约保证。

现有 `Generic/ObservationSpec` 能表达“主体状态允许什么观测”，`ApplicabilitySpec` 能表达能力约束，
但公共 pin 适配还需把 applicability 提升到某个 scope 内的一组意图，而不是只检查孤立 pin。

### 14.3 Frame/Content 与直接声道建模：密集引用、感受野和非唯一对齐

这类引擎不一定以音符和音素为自然编辑单位。target 可能是：

```text
content token/segment
frame/sample 区间
latent feature 或声道参数轨迹
(time range × feature/channel)
```

它暴露出一般 SVS 不明显的三个问题：

- **target region 不等于 support region**：卷积感受野、自回归历史、注意力、全局归一化和联合声道
  约束都可能让实际支持集大于用户选区。局部编辑的 stale 范围必须按真实依赖闭包扩展。
- **坐标变换不一定是可逆 Warp**：content token 到 frame 可能是一对多、多对一、缺失或非唯一对齐。
  单调分段 Warp 是重要特例，不应成为所有跨表示运输的唯一形式。
- **feature/channel 的含义有 lineage**：模型版本改变后，相同 channel index 未必还有相同语义，
  需要 schema/capability 判定，不能只靠坐标和 digest 判断兼容。

现有 `Transport.Result.ambiguous` 正好说明非唯一运输早就有位置。公共模型应允许显式
`ambiguous(candidates)`，并继续遵守不静默猜测；具体对齐是否可靠可由 probe/适配器判断。

### 14.4 压力测试对最小模型的修正

`Target / Support / Coordinate / Adapt / Stale` 不需要膨胀成大量领域概念，但至少要做两处推广，
并补回一个关系：

1. **Coordinate 推广为 Alignment**：Warp 是精确、单调、可机械运输的特例；一般 Alignment 允许部分、
   一对多和歧义结果。
2. **Support 包含真实依赖闭包**：支持集不是目标区间的同义反复，必须能表达感受野、上下文和
   联合求解输入。
3. **Applicability 按 scope 联合判定**：单个 pin 可表达，不等于整组意图可同时实现。求解器、
   probe 和观测能力留在实例边界，核心只规定调用与裁决语义。

因此，更完整但仍紧凑的概念模型是：

```text
Binding       = Target + Support + Payload + Coordinate
Alignment     = 坐标/表示之间的运输关系，Warp 为特例
Adapt         = accepted / transported / ambiguous / needsRebind / inapplicable / stale
ScopeCheck    = applicable(context, intentSet)
Observation   = 主体状态可产生的输出，由实例声明
```

### 14.5 下一步顺序的相应调整

仍然先实现 `scorePitchV2 × tempo`，不先实现三个真实引擎。但在冻结公共类型之前，先用三个很小的
语义算例验收接口：

- **ScorePitch**：tempo 改变保持 note_tick 意图，frame 产物 stale 或运输。
- **ToyOvertone**：观测值为 `f0 × harmonicIndex`；区分谐波序号 pin 与绝对频率 pin，并加入一个
  联合约束，验证逐 pin 检查不会误判联合可实现。
- **ToyFrameContent**：token 到可变长 frame span 的对齐与一个感受野半径；验证支持集大于选区、
  非唯一对齐返回 ambiguous、无关区域不 stale。

这些算例只验证接口表达能力，不声称模拟真实呼麦、声道或神经引擎。若三个玩具实例都必须往公共
核心塞领域特判，说明抽象仍不合格；若它们能作为薄实例接入，才有理由继续相信“小核心”的规模判断。
