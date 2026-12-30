# 操作历史、创作引用与选择性移植

如果只是想照着旧版本重做一段，先重访和比较，再按需标注来源。只有希望把修改直接写入目标工程时，才需要移植。三条路径都使用 [PinTransfer](../NeumeCore/SVS/PinTransfer.lean)；[载荷清单](PIN_AUDIT.md) 说明哪些意图可直接移植。

## 1. 找回操作，查看影响

`operationsNamed` 按标签从新到旧列出操作；`revisit` 按节点只读重建工程，不移动游标。`remember` 为指定节点的存活 patch 保存唯一名称、注释和快照，`locate` 用名称查找；已归档的修改可以事后补标签。

`edit`、`transplant`、`transplantMany` 通过 [OperationArchive](../NeumeCore/Editing/OperationArchive.lean) 记录真实父节点和命令。归档不是磁盘格式。直接调用 `History.run`、替换 `session.history` 或接入已有工程，不能补回从未归档且已被压缩的操作。未归档但仍在窗口内的节点由 `History` 负责物化。

| 想知道什么 | 查询 | 如何解释 |
| --- | --- | --- |
| 这个片段读取了哪些事实？ | `fragmentInputs` | 用 `Fragment` 选择轨道、音符和可选通道，按图节点合并上游闭包。 |
| 哪次编辑形成了当前值？ | `Generation.inputOrigins` | 沿实际父链追溯；同值操作不抢占来源。 |
| 改动可能波及哪里？ | `operationImpact` | 从仍生效且证据充分的事实向下追踪，包含起点，不保证数值一定改变。 |

`FactReader` 按快照提供输入摘要，按节点和阶段提供 Seed。`changedAt` 表示最近变化；`baseline` 只表示可见基线；`mismatch` 表示当前值不符；`unavailable` 表示缺少证据；`derived` 表示派生产物。不能用现在的 Seed 填补历史，也不能把未知来源解释为无影响。

## 2. 比较和标注，不写计算依赖

`compareStates` 对两份快照应用同一个只读投影。`compareOperation` 比较操作与真实父节点，而非前一个序号。`compareObservations` 计算后值减前值，只接受相同类型且相对 tick 严格递增、逐点对应的点列。缺少观测与无法对齐分别报错；对比不证明因果。

浏览记录只提供 `referenceCandidates`。可以用 `annotate` 在操作上写“源自某次实验，忘了是哪版”，也可以用 `citeFragment` 引用旧片段。被标注对象必须可定位，来源则可以省略或失联；`citationsAt` 保留原文和引用地址。引用不会把旧片段变成新片段的计算输入。

## 3. 选择性移植，显式写入

1. 从来源标签准备 `Request`，指定目标轨道、音符、新 patch ID、预期游标和策略。源与目标的 TPQN 必须相同。`prepare` 复核来源和目标身份，拒绝过期摘要、未对齐锚和多个同槽候选。
2. `replace` 使用来源值；`merge` 合并不同键。同键差值在非负容差内时保留目标值，超出即冲突，默认容差为零。例如来源为 62、目标为 63，容差 1 时保留 63；显式替换才写入 62。
3. `transplant` 提交单项。`prepareMany` 在同一快照规划多项，拒绝空选择和重复目标槽位；`transplantMany` 合成一条 `repatchPatches`，任一项失败均不提交。为保证一次撤销回到目标前态，要求历史窗口至少为 2 且游标位于末端。

`PointKind` 现在就是通道字符串（`PinChannel`）的别名；`extract` / `prepare` 通过 `codecs : List PointKind.Codec` 查表解码和编码载荷，默认 `defaultCodecs` 注册绝对音高与相对偏移两个 codec。注册新 codec 并传入自定义生命周期 `channels` 后，移植点列无需改动 `PinTransfer` 引擎代码。

`scorePitchV2` 和 `pitchOffsetV2` 按相对 tick 合并；绝对音高与有符号偏移的标量域不同，传输层用 `PitchValue.absolute` / `.offset` 保留这个区别，合法输入不会被转换成同一种数值。`phonemeDurationV2` 按音素下标合并，保留 tick 时长；`Probe` 必须分别读取来源快照和当前目标，两侧音素序列必须一致，不能仅凭长度猜测。按目标分组重建引用并重新签名。

`trace` 和 `uses` 查询直接移植关系；`lineage` 只沿真实祖先上的来源追溯。地址表示观察节点，不一定是创建节点。`previous` 是目标前件，不表示它一定贡献了最终值。撤销不删除来源记录。

## 4. 特征接受与验证

`matchesFeature` 比较点列，不放宽移植摘要。模型输出的 `RenderContext.frameWarp` 仅供本次渲染，不随工程保存；恢复后由宿主传给 `runPipeline` 或 `merge`，缺省为恒等映射。自动生成不刷新参考投影。用户主动 `outputRepatch` 会建立新锚并保留容差，反复主动重挂可能相对最初投影累计漂移。

- [归档证明](../NeumeCore/Editing/OperationArchiveLaws.lean)：`record_revisit` 在节点号新鲜递增、父快照一致、提交检查点或命令重放正确时保证新状态可重访、旧状态不变。
- [移植证明](../NeumeCore/SVS/PinTransferLaws.lean)：`citeFragment_independent` 验证引用不影响依赖查询；`transplantMany_undo` 验证有效历史上的单边提交与撤销。
- [可执行场景](../NeumeCore/Checks/PinTransferChecks.lean)：PT01–37 覆盖移植及特征接受，PT38–60 覆盖归档、标注与影响，PT61–71 覆盖比较、引用和组合移植。
