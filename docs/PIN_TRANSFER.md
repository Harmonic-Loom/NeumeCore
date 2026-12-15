# 操作历史、创作引用与选择性移植

## 一、操作历史与重访

`record_revisit`：在节点号新鲜且递增、已有父快照与提交前一致、提交检查点或已解析命令重放正确的前提下，新节点重访得到提交后的 `present`，旧归档里可物化的节点保持原值。中途接入后，未归档但仍在历史窗口内的兄弟分支由 `squash` 的边界快照保障；未归档且已离开窗口的祖先不在承诺范围内。

`RenderContext.frameWarp` 是单次渲染的对齐证据，不随工程保存。恢复后由宿主传给 `runPipeline` 或 `merge`；未传时按恒等映射检查。自动再生成不刷新锚，只有用户显式 `outputRepatch` 才重新签名并保留容差。连续主动重挂允许相对最初投影累计漂移，不能用作自动接受策略。

`OperationArchiveLaws` 约束已归档节点的物化、重访独立性、记录父节点和同值来源。仅经 `edit`、`transplant`、`transplantMany` 推进的操作保证归档接线；直接 `History.run`、替换历史或接入已压缩工程不能补回缺失记录。归档与原历史必须属于同一工程和节点编号空间。

- 归档：`NeumeCore/Editing/OperationArchive.lean` 的 `parentOf` 和 `origin` 按实际父链追溯。检查压缩、分叉和连续同值；宿主缺失的 Seed 证据不能推测。见 PT38–42、PT49–55。
- 影响与引用：`NeumeCore/SVS/PinTransfer.lean` 的 `fragmentInputs`、`operationImpact` 按生成节点计算。`citeFragment_independent` 证明追加片段引用不改变历史、移植来源或这两项查询。见 PT56–60、PT65–66。
- 对比：PT61–64 区分父子状态差异与宿主观测差异。现有观测适配仅支持同类且 tick 对齐的点列，不能从差异推出因果。
- 移植：`prepareMany` 只规划，`transplantMany` 只提交一次。`NeumeCore/SVS/PinTransferLaws.lean` 的 `transplantMany_undo` 在有效历史、游标位于末端、窗口至少为 2 的条件下证明成功只增加一条边，撤销恢复原工作区。失败路径见 PT69–70；撤销不删除已归档的创作记录。
- 复核命令：`lake build`、`lake exe neume_core`。关注宿主提供的输入摘要、Seed 与对齐证据是否可信；这里不定义磁盘格式，也不保证外部模型仍可运行。

PT34–37：`prepare` 和 `transplant` 对 `phonemeDurationV2` 分别在来源标签快照和当前目标调用 `Probe`。两侧必须提供相同的音素序列，仅长度相同不够。以各自词典校验已有摘要，按目标组重建引用并签名；时长保留 tick，按音素下标合并，容差内保留目标值。与点列共用一条历史边、来源记录和撤销路径。

下列点列示例对应 ADR-001。源码见 [PinTransfer](../NeumeCore/SVS/PinTransfer.lean)，可执行场景见 [PinTransferChecks](../NeumeCore/Checks/PinTransferChecks.lean)。

1. `remember` 通过 `History.stateAt` 读取指定节点，按轨道与 patch ID 检查原件。唯一名称、注释和不可变 Workspace 快照保存在 Session 中，不写编辑边。`locate` 可在原节点被 squash 后取回快照。已归档的操作在压缩后仍能补标签；从未进入归档且已丢失的节点不能恢复。
2. `slice` 提取一整条有序、非空、单音符的 `scorePitchV2` 或 `pitchOffsetV2`。拒绝未知语义、未对齐锚和失效摘要。移植保留音符内相对 tick 和原有数值语义，不做 tempo 重采样、裁剪、音高移调或特征搜索。
3. `prepare` 读取当前目标。存在多个同通道候选时不猜测。`replace` 显式替换，`merge` 合并不同偏移；同偏移若绝对差值不超过指定非负有理数则保留目标值，否则报告冲突。默认零容差。源快照不会被合并结果改写。旧 Pin 身份与模型输出规则不变。
4. `transplant` 从请求重新规划，按目标轨道、音符和空间版本创建新 patch，通过 `repatchPatches` 提交。仅允许预期游标等于当前末端且历史窗口至少为 2。因为现有 undo 按全局序号后退，直接从旧节点分叉不能一般性保证一步回到目标前态。这个限制只适用于实验入口。
5. `trace` 与 `uses` 按事件地址查询直接来源和使用记录。地址中的节点是观察该 patch 的快照，不必是首次创建它的节点。记录留在会话中，撤销不抹掉曾发生的移植。`previous` 表示被覆盖或合并的目标前件，并不表示它一定影响了最终数值。
6. `lineage` 从已知有效的观察地址出发，按从新到旧的顺序返回移植链。它只沿 `source` 继续，不把 `previous` 当作来源，也不验证该地址上的 patch 当前是否存活。相同轨道与 patch ID 还必须满足创建节点是观察节点本身或其祖先。
7. `edit` 和 `transplant` 复用编辑层的 `Editing.OperationArchive`，共同归档操作、实际父节点、标签与历史检查点。`operationsNamed` 按标签从新到旧返回所有匹配节点，`revisit` 复用 `History.stateAt` 只读重放，不移动游标、不扩大撤销窗口。接入既有历史时从当前快照起算，不承诺恢复此前已丢失的操作。归档属于 Session；直接替换历史不能代替记录操作。

例如从历史分支取出 `[(0,60),(10,62)]`，目标为 `[(5,63),(10,63)]`。默认在偏移 10 冲突；容差 1 得到 `[(0,60),(5,63),(10,63)]`；显式替换则只保留源点。三种策略都不改变源标签。

`pitch` 表示绝对音高，`pitch_offset` 表示有符号偏移。两者可在同一音符上共存，移植、替换和合并只处理源通道。偏移量不与绝对值相加，参考曲线和单位由宿主约定。这里的 `merge` 仍是同坐标容差比较，不是叠加两次修正。

### 重新生成与特征接受

## 二、观察差异与创作引用

`compareStates` 在两份历史快照上运行同一个只读投影，`compareOperation` 取操作的真实父节点。`compareObservations` 接收宿主提供的片段观测，只对相同通道、相同严格递增 tick 序列计算后值减前值。缺少观测和不可比较分别报错；差异不代表因果。

`citeFragment` 只要求被标注片段可重访，来源可省略或失联。`citationsAt` 返回原文和来源可用性；不建立计算边，也不自动复制数据。

## 三、选择性移植

`transplantMany` 是另外的显式操作：对同一快照逐笔规划，拒绝空选择或重复目标槽位，统一提交一次 `repatchPatches`。每项独立指定来源标签、目标、替换或合并策略。整组一次撤销，任一项失败都不提交。

`Fragment` 以轨道、音符集合和可选通道选择输出。`fragmentInputs` 合并其上游闭包，按图节点去重并保留来源状态；`operationImpact` 只从确认仍生效的操作出发，返回包含起点的下游潜在影响，不保证数值发生变化。空结果不证明未知输入无影响，须结合来源状态判断。标注、浏览和移植谱系都不增加计算边。

`Generation.inputOrigins` 在当前游标沿真实父链追溯每个上游事实。`changedAt` 是当前值最近一次发生变化的节点，连续同值不抢占来源；`baseline` 表示只能追溯到可见基线，不声称它是创建操作。当前值不符返回 `mismatch`，证据中断返回 `unavailable`，输出节点标记 `derived`。`FactReader` 由宿主按快照提供输入摘要、按节点和阶段提供 Seed，不能拿当前值填补未知历史。干预必须来自本分支的存活 patch；创作标注与移植来源不增加计算依赖。PT49–55 覆盖覆盖写入、历史游标、兄弟分支、延后观察和证据缺口。

`Generation` 给宿主声明的 DAG 标注输入、Seed、干预地址和通道输出。`inputs` 与 `impact` 按节点查询，均包含自身。对干预地址调用 `lineage` 可以继续追溯创作来源，但不会把来源自动当作当前计算依赖。

PT28–33 使用连续移植后归档的点列，以纯函数模拟 Seed 改变导致的数值漂移。`matchesFeature` 要求通道和相对 tick 序列相同；`.exact` 要求值相等，`.within` 逐点比较绝对差，包含边界。该判定不改写数据，不绕过 `slice` 的摘要检查，也不替用户选择合并方式。

### 边界

`Generic.upstream` 和 `Generic.downstream` 在已声明的生成 DAG 上查询包含自身的传递依赖，按拓扑顺序返回。它们与会话中的移植来源查询不同，不会自动从音符推断模型感受野、seed 或声学影响。图的提供和历史快照的实际渲染仍属于宿主。

Session 限同一工程及其历史使用。保存整份快照是参考语义，不是存储格式；只保存 `History.toSnapshot` 不会保存标签和来源。没有归档旧模型、跨工程导入、跨模型转换或通用历史持久化承诺。
