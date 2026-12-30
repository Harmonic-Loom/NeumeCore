# NeumeCore

歌声合成（SVS）编辑器编辑语义的 **Lean 4 可执行规格与数学证明**（[Neume 范式](https://github.com/GES233/EquinoxEditor) 语言无关语义内核参考实现）。

它**不实现**语音合成、音频处理、模型推理或 UI；它只用纯函数和机器核验定理回答一件事：
**当用户在编辑器里做了一次操作，工程状态应该变成什么、哪些绑定必须失效、失败时如何确定性降级。**

- **119 个 `.lean` 文件**，**575 条公开定理**（含私有辅助引理共 778 条），**721 项可执行检查**
- **零外部 Lean 依赖**（无 Mathlib），全部定理经 `#print axioms` 核验仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry` / `admit` / 自定义 `axiom`
- **跨语言验收**：可导出 721 条零依赖 JSON conformance vector，供 Rust / TypeScript / Python / Elixir 等任意语言实现直接回放对齐

## 它解决什么问题？

- **精确时间与变速映射**：用规范化有理数（而非浮点数）表达时间坐标，保证改 BPM、拉伸或裁剪片段后，跨 `tick`/`frame` 坐标系的曲线与标注映射不累积漂移。
- **可分叉的编辑历史**：支持任意分叉、周期 checkpoint、年龄窗口压缩（`squash`）与一步撤销，保证任意历史节点重放结果确定。
- **音符编辑与干预联动**：拆分、合并、跨轨拖拽音符时，精确规定连音（melisma）分组、音素引用、手工曲线（Pin）与模型输出覆盖的存活、重定向或冲突规则。
- **引擎无关的渲染检查与缓存**：两阶段检查无短路聚合全部错误、区分静态比对与运行时 probe；通过 DAG 失效传播与内容寻址缓存保证未受影响的渲染结果可安全复用。

## 不包含什么（边界）

- 不含浮点运算、动态数据结构、异常机制或具体文件/数据库格式；
- 不含具体声库 G2P 词典、ONNX/推理运行时、音频 DSP/WAV 编码或 UI 交互；
- 不含并发调度与任务取消协议（另用 TLA+ 描述，不混入此纯函数内核）。

## 分层与目录结构

依赖严格单向（`Temporal → Editing → SVS`），`Generic/` 提供不依赖 SVS 类型的通用协议与编排：

| 路径 | 职责 |
| --- | --- |
| `NeumeCore/Temporal/` | 精确有理数坐标、分段线性时间映射（Warp）、永久墓碑版本空间、锚点与运输 |
| `NeumeCore/Editing/` | 宿主时间接口（`tick`/`frame` 跨坐标系）、分支编辑历史、工作区命令、两阶段检查与端口折叠 |
| `NeumeCore/SVS/` | SVS 领域语义：melisma 音节分组、分窗与缓存、音素引用、字符串注册表驱动的 Pin 生命周期与模型输出阶段链、手势联动、轻量状态机与生成图版本引用 |
| `NeumeCore/Generic/` | 领域无关的公共协议、通用曲线 `Curve` 与曲线通道注册表 `CurveChannel`、任意 N 阶段链 `CascadeChain`、DAG 失效传播与拓扑求值、产物门禁、内容寻址缓存与公共锚点闭包 |
| `NeumeCore/Instances/` | 公共协议的领域实例：曲线通道 `PitchCurve`（绝对音高与偏移）、`DurationCurve`、`ScalarCurve`（energy/breath/vibrato 工厂）、二维矩阵盲测 `GridAnchor` 与旧行为兼容性/阶段链等价证明 |
| `NeumeCore/Checks/` | 721 项可执行检查与 `Conformance/` 向量记录器 |
| `docs/`、`paper/` | 架构说明、移植指南、宿主契约与 Typst 文章源稿 |

根目录的 [NeumeCore.lean](NeumeCore.lean) 是统一导入入口，[Main.lean](Main.lean) 是检查程序入口。各模块的详细定理、检查明细与 24 条不可省略的语义见 [docs/REFERENCE.md](docs/REFERENCE.md)。

## 快速运行

需要 Lean 4.36.0 与 Lake（可用 Elan 自动解析 `lean-toolchain`）：

```powershell
lake build
lake exe neume_core
```

导出跨语言 conformance vector（同一轮检查照常执行，全部通过才写文件）：

```powershell
lake exe neume_core --emit-vectors vectors.json
```

## conformance vector 导出

`lake exe neume_core --emit-vectors <path>` 在跑完全部 721 项检查后，将每条断言及其内核调用写成 JSON（每条向量一行，整体合法），供其它语言实现直接回放：

| `level` | 当前条数 | 内容与回放方式 |
| --- | --- | --- |
| `op` | 250 | `{op, args, expect}`：单次内核调用，解码参数后比较结果 |
| `trace` | 445 | `{steps: [{op, args, result}], expect}`：状态演化脚本，按顺序重放并逐步比较 `result` |
| `assert` | 0 | `{expect}`：仅作记录器兜底，当前导出不含裸断言 |

- `op` 为内核全限定名，`args` 只含纯数据；宿主回调（digest、probe、minter、provider 等）按名字登记在套件的 `fixtures` 中，定义见对应 `*Checks.lean`。
- 值编码：`Nat`/`Int` → number，`String` → string，`none`/`some x` → `null`/`x`，`Except.ok`/`error` → `{"ok": …}`/`{"error": …}`，`List`/`Prod` → array（`Prod` 右结合），structure → object，其它构造子 → `{"$tag": 名称, "$args": [...]}`，非整数 `Coord` → `{"num": n, "den": d}`。
- 零依赖回放驱动器见 [tools/conformance/README.md](tools/conformance/README.md)：
  `python tools/conformance/replay.py vectors.json --backend my_backend.py:call`

## 文档导航

| 你想做什么 | 去哪 |
| --- | --- |
| **AI 编码助手**，要移植、扩展或评审 | [AGENTS.md](AGENTS.md)（阅读拓扑 / 14 条硬不变量 / 移植工作流） |
| 查完整模块清单、检查明细与 24 条核心语义 | [docs/REFERENCE.md](docs/REFERENCE.md) |
| 看分层依赖与“改哪里” | [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) |
| 移植到其它语言 / 对接宿主回调 | [docs/PORTING.md](docs/PORTING.md) · [docs/HOST_CONTRACTS.md](docs/HOST_CONTRACTS.md) |
| 查领域术语（patch / pin / melisma / repatch…） | [docs/GLOSSARY.md](docs/GLOSSARY.md) |
| 看通用协议与锚点架构 | [docs/GENERIC_ARCHITECTURE.md](docs/GENERIC_ARCHITECTURE.md) |
| 看设计背景、起源对照与技术长文 | [docs/PROVENANCE.md](docs/PROVENANCE.md) · [docs/ARTICLE.md](docs/ARTICLE.md) · [docs/ADR-001-EDITING.md](docs/ADR-001-EDITING.md) |
