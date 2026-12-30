# 起源与命名溯源

## 这个仓库从哪来

NeumeCore 最初是一个更大工程内部的验证物：那是一个真实的歌声合成编辑器，用 Elixir 实现，
编辑内核叫 **Neume**，通用编辑引擎叫 **Coconut**，时间轴引擎叫 **Tamale**。

为了回答一个问题——**"编辑语义到底能不能被机器证明"**——我们把其中与运行时无关的部分
抽出来，用 Lean 4 重写成一份自洽的规格，并对它做了形式化验证。结果是本仓库。

**现在的关系是单向的**：本仓库是语义的**真值源**，上游实现是它的一个消费方，而不是反过来。
上游实现若要改变语义，应先在 `dev/*` 分支上让这里的定理与检查变绿，再同步回实现。

## 为什么保留 Tamale / Coconut / Neume 这三个词

它们不是历史包袱，而是三层职责的**专名**：

| 名字 | 职责 | 对应本仓库 |
| --- | --- | --- |
| **Tamale** | 精确时间与版本空间。不知道音乐，只知道区间与映射。 | L0–L1 |
| **Coconut** | 通用编辑引擎：历史、轨道、命令、检查。不知道"歌声"。 | L2–L3 |
| **Neume** | 歌声合成领域层：音节、分窗、音素引用、干预、输出。 | L4–L6 |

保留这三个词的好处是：当有人说"这是 Coconut 的问题还是 Neume 的问题"，
分层立刻清晰。**它们是层名，不是外部依赖。**

## 上游模块 → 本仓库模块

下表供从旧代码迁移过来的人对照。左列是上游实现中的模块名，右列是本仓库对应的语义域。

| 上游（Elixir） | 本仓库 | 说明 |
| --- | --- | --- |
| `Tamale.Coord` / `Tamale.Warp` / `Tamale.Space` | `NeumeCore/Temporal/Coord.lean`、`Warp.lean`、`Space.lean` | 精确时间与版本空间 |
| `Tamale.Anchor` / `Tamale.Transport` | `Anchor.lean`、`Transport.lean` | 锚代数与日志运输 |
| `Coconut.Edit.WarpProvider` | `WarpProvider.lean` | `tick ↔ frame` 宿主接口 |
| `Coconut.Edit.History`、`Coconut.Pickle.History` | `History.lean` | 分支历史树与持久化快照 |
| `Coconut.Edit.Track`、`Coconut.Edit.Patch`、`Coconut.Edit.Operation` | `Track.lean` | 轨道聚合、干预载体、旁表变更 |
| `Coconut.Edit.Workspace` | `Workspace.lean` | 多轨编辑根 |
| `Coconut.Edit.Command` | `Command.lean` | 11 种写命令与重放幂等 |
| `Coconut.Render.Resolve`、`Coconut.Render.Channel` | `Resolve.lean` | 两阶段检查与端口折叠 |
| `Coconut.Render.Engine`（能力声明部分） | `RuntimeSpec.lean` | 全局旋钮规格与门禁 |
| `Neume.Syllable` | `Syllable.lean` | melisma 组派生 |
| `Neume.Windowing` | `Windowing.lean` | `RestSplit3Beats` 分窗与缓存等价 |
| `Neume.Phonology.Ref` | `PhonologyRef.lean` | 稳定音素引用 |
| `Neume.Pin.*`（carrier / descriptor / schema） | `Pin.lean` | 干预身份与底料 |
| `Neume.Channels`、`Neume.Identity`、`Neume.Pin.Lower` | `PinTypes.lean`、`PinLifecycle.lean`、`Instances/PitchCurve.lean`、`Instances/DurationCurve.lean` | 挂载、裁决、重挂、降级；通道实例以 `SvsCurveSpec` 注册 |
| `Neume.Output`、`Neume.OutputPipeline`、`Neume.OutputEditor` | `OutputCore.lean`、`OutputPipeline.lean`、`Output.lean` | 模型输出干预与级联；阶段由 `OutputStageSpec` 与 `ModelStage` 列表配置 |
| `Neume.RenderJob`、`Neume.MixPipeline`、`Neume.Editor.update_globals/2` | `RuntimeSpec.lean` | 渲染任务、混音路由、全局旋钮 |
| `Neume.Editor.split_note/4`、`merge_notes/2`、`drag_note_across_tracks/7` | `Gestures.lean` | 复合手势与降级联动 |

上游 `Neume` 实现把 `:pitch`、`:duration` 两通道和 `Duration → Pitch` 两阶段级联作为内置分派。本仓库早期导入时沿用了闭合枚举；现在生命周期与输出引擎已改为字符串注册表分派，上游这两组固定通道只作为默认实例列表存在，不再是内核类型限制。

## 有意没有搬过来的东西

本仓库**不**包含，也**不打算**包含：

- 具体声库的扫描、模型拓扑、ONNX 推理与 Python worker
- G2P（分词、拼音、罗马音化）——它依赖声库字典，属于适配层事实
- 音频解码、混音、限幅、WAV 导出、播放设备
- 进程监督树、任务调度、缓存存储、事件总线
- 工程文件格式、数据库 schema、UI 布局与交互

这些在上游实现里都有，但它们的正确性由别的手段保证（测试、压测、真机验证），
而不是由这里的定理保证。把它们塞进内核只会让内核无法证明。

## 与上游实现在术语上的唯一差别

上游代码里大量出现 `apps/...`、`Coconut.xxx` 这样的模块路径。本仓库的源码注释
不使用这些路径——它们只在上表里出现一次，方便对照。**注释里描述的是概念，不是文件位置。**
这样做是因为：路径会变，语义不会。

## 关于"冷启动复现"实验

第一阶段验收时，一个只读了本仓库 `.lean` 源码、没有任何自然语言说明的 Agent，
用 Python 标准库独立复现了基础时间内核，并通过了 113 项自测与 22 个另行设计的隐藏场景。

这个实验**不**构成一般意义上的语义等价证明，但它验证了本仓库的核心赌注：
**规格写得足够精确时，Agent 不需要 PRD。**
