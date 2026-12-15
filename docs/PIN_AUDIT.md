# Pin 存量与退役条件

**已直接退役三种旧载荷，不设迁移器。** 普通意图与模型输出互相隔离，底料名称中的 V1 不代表旧载荷。

## 当前支持范围

| 持久载荷 | 身份依据 | 当前用途与处理结论 |
| --- | --- | --- |
| `pitchPointsV1`、`pitchCurveV1`、`phonemeDurationV1` | 已移除 `pinInputV1` | 已删除定义、分派、专属证明和执行回退，不支持旧格式恢复。 |
| `scorePitchV2`、`pitchOffsetV2` | `scoreRegionV1` | **保留**。绝对值和偏移量分别表达乐谱意图，身份不依赖机器曲线；点列可在明确的目标上合并或替换。 |
| `pitchCurveV2` | `scoreRegionV1` | 保留。Bézier 手柄不能无损替换成点列，`LoweredCurvePoint` 表示转换后的绝对坐标。 |
| `phonemeDurationV2` | `phonemeCorrespondenceV1` | **保留**。跨片段移植要求两端音素证据，缺少对应关系就拒绝。 |
| `modelOutputV1` | `modelOutputBaseV1` | **保留**。这是模型输出编辑，不是 legacy。无特征锚时严格比摘要；当前可选逐帧容差仅适用于 pitch，不覆盖 duration。 |

普通 Pin 的身份成立不保证仍能应用：缩短音符可以保留音符身份，却使原有 tick 越界。反过来，模型输出形状相近也不能让失效的原签名通过。`RenderContext` 只提供本次投影证据，重挂才更新锚。

## 审计入口

- [Pin](../NeumeCore/SVS/Pin.lean)：`describe` 选择底料，`canReplace` 只允许普通意图之间替换。
- [PinLifecycle](../NeumeCore/SVS/PinLifecycle.lean)：检查 `describePayload`、`deriveBase`、`inspectSupport`、`adjudicateOne`、`lower`、`replacePin`。`inspectSupport` 已经由 `Generic.Anchor` 的 `scoreRegionInterpreter` / `phonemeCorrespondenceInterpreter` 求值；模型输出跳过普通裁决，不是跳过全部检查。
- [OutputCore](../NeumeCore/SVS/OutputCore.lean) 与 [Output](../NeumeCore/SVS/Output.lean)：`checkPinOutput`（已经由 `modelOutputInterpreter` 求值）、`outputPut`、`outputRepatch` 分别负责现场判定、写入和主动重挂。
- [PinTransfer](../NeumeCore/SVS/PinTransfer.lean)：`prepare` 只为受支持的载荷规划移植。能重访不代表能移植；也不意味着需要转换原件。
- [Generic/Anchor](../NeumeCore/Generic/Anchor.lean)：版本化捕获描述、纯解析、运行时闭包与有序证据组合；[锚点架构](GENERIC_ARCHITECTURE.md) 说明 SVS 如何持久化 `baseDigest` 和 `anchorVersion`，恢复时按原版本解析。

## 退役边界

没有旧格式导入路径；现有格式仍支持历史重放。`canReplace` 只表达领域隔离，不代替通道、身份与可表达性校验。
