# 跨语言移植指南（PORTING）

这份文档写给「要拿另一种语言重新实现 NeumeCore」的人。
它不是另一份架构文档；它回答的是：**从哪里开始、每步读什么、怎么算过、哪里容易翻车。**

移植的自然验收粒度是一层一层的 suite：

```text
实现 → 用 tools/conformance/replay.py 接上 vectors.json → 某个 suite 全绿 → 下一层
```

最终目标是 **721 条向量全过**；不需要把 `*Laws.lean` 的证明翻过去。

## 1. 移植是什么、不是什么

**是**：

- 按 `NeumeCore/Temporal/`、`Editing/`、`SVS/`、`Generic/`、`Instances/` 的定义，
  在目标语言实现同样的数据类型与纯函数；
- 留出宿主边界（摘要函数、provider、minter、模型、缓存……），接口见
  [HOST_CONTRACTS.md](HOST_CONTRACTS.md)；
- 提供一个测试用 backend（`call(op, args, ctx) → 值`），把 `vectors.json` 跑绿。

**不是**：

- 不是翻译 Lean 语法，也不是逐行重写证明；
- 不是实现 SVS 引擎：内核不推理模型、不解码音频、不做 UI、不做磁盘格式
  （见 README 的「非目标」）；
- 不是「照测试硬编码」：向量只是采样场景，定理说明的规则才是语义。

目标语言的模块可以合并，但**依赖方向不能反转**：L0 → L1 → … → L6；
`Generic/` 不依赖 SVS 也不依赖 `Instances/`；`Instances/` 中的实例可以依赖公共协议和
具体领域（`ScoreAdapter` 桥接 SVS 的 `Pin`，`GridAnchor` 只依赖 Generic）（详见
[ARCHITECTURE.md](ARCHITECTURE.md) 与 [GENERIC_ARCHITECTURE.md](GENERIC_ARCHITECTURE.md)）。

## 2. 推荐顺序与验收关卡

下表每行是一个可独立验收的 suite；**条数与名字由 `vectors.json` 固定**
（当前 22 个 suite，共 721 条）。

| suite | 条数 | 层 / 读什么 |
| --- | --- | --- |
| CoordWarp | 46 | L0–L1：`Temporal/Coord.lean`、`Temporal/Warp.lean`、根目录 `Main.lean` 的检查 |
| Temporal | 95 | L1：`Temporal/Op.lean`、`Space.lean`、`Anchor.lean`、`Transport.lean` |
| WarpProvider | 48 | L2：`Editing/WarpProvider.lean` + `Temporal/Transport.lean`（tick/frame 复合） |
| History | 47 | L3：`Editing/History.lean`、`HistoryLaws.lean`（泛型历史树、checkpoint、squash） |
| Workspace | 52 | L3：`Editing/Workspace.lean`、`Track.lean`、`Command.lean`、`WorkspaceLaws.lean` |
| Resolve | 22 | L3：`Editing/Resolve.lean`、`Generic/CheckEngine.lean` |
| Syllable | 10 | L4：`SVS/Syllable.lean`（显式 melisma 分组派生） |
| PhonologyRef | 13 | L4：`SVS/PhonologyRef.lean`（unit/segment 引用解析） |
| Pitch | 14 | L4：`SVS/Pitch.lean`（抽象音高、精确投影与构造校验） |
| Windowing | 20 | L4：`SVS/Windowing.lean`（分窗、缓存渲染） |
| Pin | 18 | L5：`SVS/Pin.lean`（pin 身份、载荷 schema、替换规则） |
| PinBinding | 17 | L5 / Generic：`Generic/PinBinding.lean`（Evidence、绑定、scope） |
| PinLifecycle | 33 | L5：`SVS/PinLifecycle.lean`（expressible、lower、checkedProbe、repatch） |
| PinTransfer | 71 | L5：`SVS/PinTransfer.lean`（历史寻址、Generation、移植） |
| CurveChannel | 26 | 公共曲线与输出扩展性：`Generic/Curve.lean`、`Generic/CurveChannel.lean`、`Generic/CascadeChain.lean`、`Instances/ScalarCurve.lean`、`SVS/OutputPipeline.lean` |
| Output | 36 | L5：`SVS/OutputCore.lean`、`OutputPipeline.lean`、`Output.lean` |
| RuntimeSpec | 22 | L6：`SVS/RuntimeSpec.lean`（RenderJob、混音、GlobalsGate） |
| Gestures | 15 | L6：`SVS/Gestures.lean`（手势→命令、单历史边、一步 undo） |
| Generic | 61 | 公共层：`Generic/Protocol.lean`、`DependencyGraph.lean`、`CheckPipeline.lean`、`Repatch.lean`、`Cascade*.lean`、`StageGraph.lean`、`ContentCache.lean` 等 |
| Anchor | 25 | 公共锚点：`Generic/Anchor.lean`、`Generic/PinBinding.lean` |
| GridAnchor | 24 | 实例：`Instances/GridAnchor.lean`（只依赖 Generic，是二次盲测） |
| GenerationGraph | 6 | L5：`SVS/GenerationGraph.lean`（生成引用与分支恢复） |

**建议节奏**：

1. `CoordWarp` → `Temporal` → `WarpProvider`：先把精确有理数、Warp、坐标运输做对。
   这一段的向量基本是纯 `op`，不依赖宿主回调，最适合起步。
2. `History` → `Workspace` → `Resolve`：这是编辑层。`History` 是泛型设备，
   用测试里的小类型（`ToyCmd` 等）驱动；`Workspace` 才引入真正的 SVS 数据结构。
3. L4–L6 按表推进；`Pin*` 与 `Output` 的宿主边界最多，边做边翻 HC-03/05/06/07/08/11。
4. `Generic` / `Anchor` / `GridAnchor` 可以与上面并行——它们只依赖公共层。

逐层跑：

```powershell
python tools/conformance/replay.py vectors.json --suite CoordWarp --backend my_backend.py:call
python tools/conformance/replay.py vectors.json --suite Temporal  --backend my_backend.py:call
```

## 3. 「定义 / Laws / Checks」三件套怎么读

- **定义文件**（`*.lean` 里无 `Laws` 后缀的那些）：类型、函数、注释。**必须照抄语义**。
- **`*Laws.lean`**：定理与证明。**不要搬证明**。遇到「这条规则为什么不能简化」时去读它；
  每条定理名（如 `deleted_stays_dead`、`deriveGroups_gap_breaks_group`）就是一句规则。
- **`*Checks.lean`**：可执行算例，也是 `vectors.json` 的来源。算例比证明好读，
  同样是权威的——先读算例能快速知道某个函数在边界上期望什么。
- 发生冲突时：**定理 > 检查 > 文档 > 直觉**（AGENTS §6）。

注意 `*Checks.lean` 里有一部分**测试专用类型**（`ToyCmd`、`ToyState`、`ToyErr`、
`PipeContext`、`PipeFacts` 等，`$tag` 里带 `_private...`）。这些不是内核 API：
它们只是在驱动泛型设备（`History`、`StageGraph` 等）时充当示例的宿主数据。
移植时不需要在生产代码里为它们建类；但**回放向量时测试 backend 要能处理它们**。

## 4. 六类主要容器：替换表

目标语言会有自己的列表、map、持久化树、数据库。下面按语义性质把内核里的容器分成六类，
给出可以替换的方向和**不能丢的性质**。判据仍是同一批向量；但下面这些不变量比
「看起来像 List」重要。

| 类 | Lean 容器 | 在哪里 | 可换成 | 必须保留 |
| --- | --- | --- | --- | --- |
| **A 精确数 / 区间片段** | `Coord`（=`Rat` 规范形式）、`List Piece`（`Warp`） | `Temporal/Coord.lean`、`Warp.lean` | 定长 `i64`/`u64` 分数对 + 溢出回退大整数；大整数；片段数组 / 不可变 ROPE | 有理数规范形式（正分母、最简）；**内核内无浮点**；零分母返回标签错误；Warp 组合/求逆/求值精确；`Piece` 的顺序与端点不能丢 |
| **B 版本空间** | `Space.ids : List Id`、`seen : List Id`、`log : List (Version × List Op)` | `Temporal/Space.lean` | 持久化向量、可逆 ROPE、数据库行（保留版本列） | `ids` 的顺序有语义（adjacency、insert/move）；`seen` 是**永久墓碑**，不能换成可清除的 Set；`log` 按版本、`truncate` 只丢旧日志；`version`/`baseVersion` 单调 |
| **C 历史树 / 节点表** | `NodeMap S C = List (NodeId × TreeNode S C)`，`History` | `Editing/History.lean` | 持久化 `Map`/树、DB 行；分叉用共享父链 | `NodeId` 严格单调、`parent < node`、窗口 `[rootSeq, seq]` 稠密；checkpoint 该有的地方必须有；`snapshot` 往返与 `squash` 后的物化结果一致；`toSnapshot`/`restore` 能编码回原来的顺序 |
| **D 轨道 / 工作区关联表** | `Workspace.tracks`/`globals`、`Track.elementsById`、`spansByVersion`、`patches`、`deadPatches`、`seenPatchIds`、`tempoStepsByEditVersion` | `Editing/Workspace.lean`、`Track.lean` | 有序 map / 数组 / 数据库表（保留插入序或显式 sort key） | 轨道列表 `globals ++ tracks` 的顺序决定遍历序；`patches` 顺序决定 fold 的覆盖顺序；`seenPatchIds` 永久；`elementsById` 的键集必须与 `space.ids` 一致；`tempoStepsByEditVersion` 必须读快照（H14）；任何「顺序变了但集合相同」的替换都可能让序列化结果不等 |
| **E 缓存存储** | `KVStore Key Value`、`CacheState`（`metaStore`/`blobs`）、`StepKey`、`BlobRef` | `Generic/ContentCache.lean` | ETS / 数据库 / 对象存储 / 内存 HAMT | `KVStore.put` 的「新值在前、同键旧值移除」语义；`storeId` 作用域；`BlobRef` 的引用-存活校验；`StepKey` 的全部摘要字段；`CacheSound`（命中=新鲜） |
| **F 输出 packet / 投影表** | `OutputPacket`、`ProjectionTable = List (ElemId × Except ...)`、`projections : List (OutputChannel × ProjectionTable)` | `SVS/OutputCore.lean`、`Output.lean` | record + 有序 map + 不可变数组 | 段列表 `segments` 的顺序与端点；`entries` 的追加顺序；`projections` 表的 `putAssoc` 语义（同键替换原位置、否则追加）；`lookupAssoc` 取首条匹配；`values` 的逐帧精度；字段缺省值也要与参考一致 |

说明：向量的 `result` 会比较**完整结构**，包含列表顺序与对象字段。内部可以用哈希 map，
但如果它改变了你返回/序列化出来的顺序，先看看参考的 `List` 语义：多数情况下顺序是
可观察的（`tracks`、`patches`、`entries`、`ids`…）。最省事的做法是内部用什么随意，
但对外的数据形状按参考序列化（或保证同一规范序）。

## 5. 回放向量时：fixture 怎么接

`vectors.json` 里每条的 `fixtures` 列的是该场景用到的**测试替身**名字。例如：

- `testDigest` / `digestFn`：把底料拼成 `"sha:…"` 或 `repr` 文本；
- `defaultPatchIdMinter`：`fun seq idx => s!"Patch_{seq}_{idx}"`；
- 各种 `provider`（`identityProvider`、`pairProvider`…）、`minter`、`reader`、
  `toSpan`、`demoRender`、`demoCache`、`joint` 等。

**关键**：这些名字的**行为**在对应 `*Checks.lean` 的 `fixtures` 注释附近有定义，
向量里的 `result` 也是在那些行为下录的。正式实现里你可以换摘要算法、换 ID 方案、
换 provider 的实现；但**回放向量时要按名字注入同一份测试夹具**，否则必然对不上。

在 Python 回放器里的接口是：

```python
# my_backend.py
FIXTURES = {"testDigest": ..., "defaultPatchIdMinter": ...}

def call(op, args, ctx):
    # 按 ctx.fixtures["testDigest"] 的选择器取夹具；见各 *Checks.lean 的 fixture 定义
    ...
```

`args` 里常见的字符串选择器（如 `"score"`、`"translated"`、`"pipeline"`、`"v2"`）
就是用来在同一套件的多个 fixture 之间选的；它们的定义同样在对应 `*Checks.lean` 里。
不要发明名字：以向量 `fixtures` 字段和 `*Checks.lean` 为准。

回放器的调用契约：

- `op` 级的 `args` 是 kernel 函数的纯数据参数（按 JSON 解码后传给 `call`）；
- `trace` 级逐步比较 `step.result`；`expect` 是录制时对同一批结果的断言，
  逐步全等即蕴含成立（详见 [tools/conformance/README.md](../tools/conformance/README.md)）；
- 布尔有两种编码写法（JSON bool 与 `{"$tag": "true"}`），驱动器会归一化；
- 类型严格：`true` ≠ `1`。

当前驱动器不含任何语义——它不会帮你填 fixture，也不会替你实现 op。

## 6. 常见翻车点（都对应具体不变量）

| 坑 | 后果 | 看哪里 |
| --- | --- | --- |
| 用浮点/tick 近似做坐标 | 跨 `tempoWarp` 复合后漂移，假冲突 | H1；`Coord` 规范形式 |
| 把 melisma 组存成状态 | 删头不晋升、出缝不断组 | H7；`Syllable` checks |
| `Resolve` 遇到第一个错误就返回 | 用户修完一个又冒五个 | H4；`Resolve` checks 的无短路聚合 |
| 把 probe 结论写回静态阶段 | 静态裁决用不到运行时事实却「猜」了 | H5；`checkedProbe` / `Resolve` |
| pin 底料钉进歌词/声库/音高/位置 | 无害编辑让 pin 全失效 | H9；`Pin` / `PinAudit` |
| 输出级联失败整体回滚 | duration 的算白算了 | H11；`OutputPipeline` |
| 删除后复用 Patch/Track ID | ABA、引用指到错误对象 | H13；`Track` / `Workspace` checks |
| tempo 历史读当前元素表 | 旧版本的 tempo 梯错乱 | H14；`Workspace.tempoStepsAt` |
| 摘要比较用「容差」代替 | 特征漂移被当成通过 | HC-03、`acceptsFrames` |
| 把缓存当语义正确性证明 | 脏缓存被当命中 | HC-11/13；`CacheSound` |
| 改一条定义但不改版本号 | 旧 `Description` 被新解释器错误解释 | HC-06；Anchor/Output anchor |

不变量 H1–H14 的完整表述见 [AGENTS.md](../AGENTS.md) §3，与本文是同一组规则的不同视角。

## 7. 怎么判断「移植完成」

1. `lake build`（参考实现）仍全绿——它不是你的实现的一部分，但可用来重新生成向量；
2. 目标语言实现自己的单元测试；建议至少含 `ReplayConsistent`（HC-04）与
   `CacheSound`（HC-13）的对应性质；
3. 用 `tools/conformance/replay.py` 接上你的 backend，**721/721 通过**；
4. 逐条对照 [HOST_CONTRACTS.md](HOST_CONTRACTS.md) 列出你使用的宿主回调以及它们的
   失败语义；向量没过 100% 之前不要宣称等价；
5. 如果你更换了摘要算法 / ID 方案 / provider：还要在「你的生产 fixture」下重跑你自己
   的端到端测试——向量用参考 fixture 证明内核部分一致，不证明你生产回调的输出正确。

参考实现这边的复现命令：

```powershell
lake build
lake exe neume_core --emit-vectors vectors.json
python tools/conformance/replay.py vectors.json --backend my_backend.py:call
python -m unittest discover -s tools/conformance -p "test_*.py"
```
