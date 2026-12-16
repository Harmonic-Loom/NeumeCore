# conformance 回放驱动器

`replay.py` 是一个零依赖（Python 3.10+，只用标准库）的驱动器：读 `vectors.json`，
把每条向量里的内核调用交给**你的实现**，比较返回值，报告差异。

它**不含任何内核语义**。所有“正确答案”都来自 `vectors.json` 本身；驱动器只做
「解码形状 → 调 `call` → 按同一套编码比较」。可信的是这份小和透明：
它没有可以偷偷替你做语义决定的地方。

## 快速开始

```powershell
# 只校验向量文件结构（不运行任何实现）
python tools/conformance/replay.py vectors.json

# 接上你的后端（文件:函数，或 模块:函数）
python tools/conformance/replay.py vectors.json --backend my_backend.py:call

# 只跑某些套件 / 遇到第一条失败就停 / 打印更多失败
python tools/conformance/replay.py vectors.json --suite CoordWarp --backend my_backend.py:call
python tools/conformance/replay.py vectors.json --backend my_backend.py:call --fail-fast
python tools/conformance/replay.py vectors.json --backend my_backend.py:call --max-failures 50
```

退出码：`0` 全部通过，`1` 有向量失败，`2` 向量文件结构不合法。

驱动器自身的测试（不需要任何实现）：

```powershell
python -m unittest discover -s tools/conformance -p "test_*.py"
```

## 后端接口

后端是一个可调用对象，通常写成模块里的 `call`：

```python
def call(op: str, args, ctx):
    """返回与向量同一种 JSON 形状的值。"""
    if op == "你的.某个.op":
        return ...
    raise NotImplementedError(op)
```

* `op`：向量的 `op` 字段（全限定名，如 `NeumeCore.Space.applyOp`）。
* `args`：已经用 `json.loads` 解码好的值。`Nat`/`Int` 是 Python `int`，结构是
  `dict`，`List`/`Prod` 是 `list`，`Except` 是 `{"ok": ...}` 或
  `{"error": ...}`，其它构造子是 `{"$tag": ..., "$args": [...]}`，有理数坐标是
  `{"num": n, "den": d}`。
* 返回值：**同一种形状**的值。驱动器把它与向量里的 `expect`（op 级）或
  `step.result`（trace 级）比较。
* `ctx`：`ReplayContext`，字段有 `suite`、`id`、`name`、`level`、
  `step_index`、`step_op`、`fixtures`；后端可以选择忽略它。

### fixtures（宿主回调/夹具）

向量里的 `fixtures` 是这条向量用到的宿主回调名字（`digestFn`、`provider`、`minter`……）。
后端模块可以导出映射：

```python
FIXTURES = {"digestFn": my_digest, "provider": my_provider}
```

只要后端导出了 `FIXTURES`（哪怕空 dict），驱动器就会检查每条向量声明的
fixture 名字是否都已登记；没登记就报 `missing fixture(s)`，不会悄悄跳过。
`ctx.fixtures` 就是这份映射，供 `call` 按 `args` 里的字符串选择器取用。
不导出 `FIXTURES` 时不做这项检查。

## 回放语义（与导出格式一一对应）

| `level` | 驱动器做什么 |
| --- | --- |
| `op` | 调一次 `call(op, args, ctx)`，返回值与 `expect` 比较 |
| `trace` | 按顺序对每个 `step` 调 `call(step.op, step.args, ctx)`，逐步与 `step.result` 比较；有一步不等即失败 |

关于 trace 的 `expect`：录制器落盘 trace 时，`expect` 是原检查**对同一批 step
结果**做的断言（一个投影、一个布尔谓词）。既然每一步的完整 `result` 都已经
逐字节比较过，`expect` 在构造上必然成立。所以驱动器**不**重新计算投影，也不
为 439 条 trace 手写 439 个断言函数——那才是会把脚本变成第二份（未经证明的）
规格的危险做法。想看某条 trace 断言了什么，读它的 `name`/`expect` 和对应
`*Checks.lean` 即可；它们不参与判定。

`ctx.step_index` 从 0 开始；op 级和 trace 的 `step_index` 是 `None`。
向量按文件顺序回放，同一套件的向量必须连续出现（加载时校验）。

## 比较规则

* 值先归一化再比较：`$tag` 为 `true`/`false` 的无参构造子等价于 JSON 布尔
  （导出里两种写法都存在），嵌套在结构里也一样；
* 类型严格：`true` ≠ `1`，`1` ≠ `"1"`；
* 字典字段顺序无关（按规范 JSON 文本比较）；
* 禁止 NaN / Infinity。

## 它证明了什么、没证明什么

**证明**：在你的后端上，675 条向量记录的每一次内核调用（op 236 条，trace
439 条共 1636 个 step）返回值都与 Lean 参考实现一致。后端抛异常、返回不可编码
的值、缺 fixture 都算失败并带 `[suite id]` 定位。

**没证明**：

* 向量本身是否正确（那是 Lean 检查与定理的职责）；
* 你的实现在这 675 个场景之外还正确（尤其是宿主回调在别的输入上的行为）；
* fixture 名字的语义——名字怎么映射到回调、回调做什么，要对照对应
  `*Checks.lean` 自己实现。`fixtures` 检查只保证“这个场景需要的名字你登记了”。

`test_replay.py` 里的 `test_recorded_backend_replays_every_vector` 把录制的
结果原样当后端，跑通全部 675 条：它验证的是驱动器能处理每种真实向量形状
（包括 18 条同时带 `op` 字段的 trace），**不是**语义验证。

## 文件

| 文件 | 内容 |
| --- | --- |
| `replay.py` | 驱动器本体：加载校验、归一化比较、回放、报告、CLI |
| `test_replay.py` | 驱动器自测（21 个 unittest） |
| `test_docs.py` | 文档守卫：`HOST_CONTRACTS` 的 HC 编号连续、`PORTING` 的 suite 表与 `vectors.json` 一致、文档内相对链接存在 |
