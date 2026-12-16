#!/usr/bin/env python3
"""NeumeCore conformance vector 回放驱动器。

这个脚本**不含任何内核语义**：它只做四件事——

1. 读入并校验 `vectors.json` 的结构；
2. 把每条向量里的 `op`/`args`（或 trace 的每个 step）交给调用方提供的后端；
3. 把后端返回值与向量里记录的 `result`/`expect` 按同一套 JSON 编码比较；
4. 报告差异，退出码非零即未通过。

后端就是「你要移植的那份实现」的适配层，约定是一个可调用对象

    call(op: str, args: Any, ctx: ReplayContext) -> Any

它接收向量里已经解码好的纯数据 `args`，返回**同一种 JSON 形状**的值
（`Nat`/`Int` → int，`String` → str，`List`/`Prod` → list，structure → dict，
`Except` → {"ok": ...} / {"error": ...}，其它构造子 → {"$tag": ..., "$args": [...]}）。
后端不需要知道向量文件的存在，也不需要解码 JSON 文本。

回放语义（以 `vectors.json` 的 `level` 为准）：

* `op`：调用一次 `op(args)`，返回值与 `expect` 比较。
* `trace`：按顺序调用每个 `step.op(step.args)`，**逐步**与 `step.result` 比较。
  录制器产生 trace 时，`expect` 是原始检查对同一批 step 结果做出的断言
  （一个投影或布尔谓词），因此只要每一步的完整 result 都相等，`expect`
  在构造上必然成立——驱动器不重新计算投影，也不引入投影逻辑。
  这样每个字节都由向量自己给出，脚本无需理解业务。

布尔编码有历史遗留：同一份导出里 `Bool` 既是 JSON `true`/`false`，
也可能是 Repr 解析出来的 `{"$tag": "true"}` / `{"$tag": "false"}`。
比较前两边都会把后者归一化为布尔，其余值按严格类型比较（`true` != `1`）。

向量按文件顺序回放；同一套件的向量必须连续出现。
`ctx.fixtures` 是调用方在 `FIXTURES` 里提供的宿主回调/夹具表，按名字索引；
给出 `fixtures` 时还会检查每条向量声明的 `fixtures` 名字是否都已登记。
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field, replace
import importlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any, Callable, Mapping, Sequence


FORMAT = "neumecore-conformance/1"
LEVELS = ("op", "trace")


class VectorFileError(ValueError):
    """`vectors.json` 结构不符合 neumecore-conformance/1。"""


def _kind(value: Any) -> str:
    return type(value).__name__


def normalize(value: Any) -> Any:
    """把 Repr 线路里的布尔写法规整为 Python bool；其余结构不变。"""
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, (int, float, str)):
        return value
    if isinstance(value, list):
        return [normalize(item) for item in value]
    if isinstance(value, tuple):
        return [normalize(item) for item in value]
    if isinstance(value, dict):
        if set(value) <= {"$tag", "$args"} and value.get("$tag") in ("true", "false") \
                and not value.get("$args"):
            return value["$tag"] == "true"
        return {key: normalize(item) for key, item in value.items()}
    raise TypeError(f"not a JSON-shaped value: {_kind(value)} ({value!r:.80})")


def canonical(value: Any) -> str:
    """归一化后的规范 JSON 文本；字典顺序无关，严禁 NaN/Infinity。"""
    return json.dumps(
        normalize(value),
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    )


def same(left: Any, right: Any) -> bool:
    """按向量编码判断两个值是否相同。

    与 Python 的 `==` 不同：`True` 和 `1` 不相等（类型必须一致），
    字段顺序无关，且 `{"$tag": "true"}` 与 `true` 视为同一个布尔值。
    """
    return canonical(left) == canonical(right)


def _brief(value: Any, limit: int = 320) -> str:
    try:
        text = canonical(value)
    except Exception:
        text = repr(value)
    return text if len(text) <= limit else text[:limit] + "…"


def parse_vectors(document: Any) -> list[dict[str, Any]]:
    """校验一个已解析的 JSON 文档，返回其向量列表。"""
    if not isinstance(document, dict):
        raise VectorFileError("top-level JSON value must be an object")
    if document.get("format") != FORMAT:
        raise VectorFileError(f"format must be {FORMAT!r}, got {document.get('format')!r}")
    vectors = document.get("vectors")
    if not isinstance(vectors, list):
        raise VectorFileError("'vectors' must be an array")
    if document.get("count") != len(vectors):
        raise VectorFileError(
            f"'count' is {document.get('count')!r} but 'vectors' has {len(vectors)} entries")

    seen_ids: set[tuple[str, str]] = set()
    used_suites: set[str] = set()
    current_suite: str | None = None
    for index, vector in enumerate(vectors):
        where = f"vectors[{index}]"
        if not isinstance(vector, dict):
            raise VectorFileError(f"{where}: must be an object")
        for key in ("suite", "id", "name", "level", "expect"):
            if key not in vector:
                raise VectorFileError(f"{where}: missing required field {key!r}")
        for key in ("suite", "id", "name", "level"):
            if not isinstance(vector[key], str):
                raise VectorFileError(f"{where}.{key}: must be a string")
        suite = vector["suite"]
        if current_suite != suite:
            if suite in used_suites:
                raise VectorFileError(
                    f"{where}: suite {suite!r} appears again after another suite; "
                    "vectors of one suite must be contiguous")
            used_suites.add(suite)
            current_suite = suite
        key = (suite, vector["id"])
        if key in seen_ids:
            raise VectorFileError(f"{where}: duplicate (suite, id) = {key!r}")
        seen_ids.add(key)

        if "fixtures" in vector:
            fixtures = vector["fixtures"]
            if not isinstance(fixtures, list) or not all(isinstance(f, str) for f in fixtures):
                raise VectorFileError(f"{where}.fixtures: must be a list of strings")

        level = vector["level"]
        if level == "op":
            if not isinstance(vector.get("op"), str):
                raise VectorFileError(f"{where}: op-level vector must carry string 'op'")
            if "args" not in vector:
                raise VectorFileError(f"{where}: op-level vector must carry 'args'")
            if vector.get("steps"):
                raise VectorFileError(f"{where}: op-level vector must not carry non-empty 'steps'")
        elif level == "trace":
            steps = vector.get("steps")
            if not isinstance(steps, list) or not steps:
                raise VectorFileError(f"{where}: trace-level vector must carry non-empty 'steps'")
            for j, step in enumerate(steps):
                spot = f"{where}.steps[{j}]"
                if not isinstance(step, dict):
                    raise VectorFileError(f"{spot}: must be an object")
                if not isinstance(step.get("op"), str):
                    raise VectorFileError(f"{spot}: missing string 'op'")
                if "args" not in step:
                    raise VectorFileError(f"{spot}: missing 'args'")
                if "result" not in step:
                    raise VectorFileError(f"{spot}: missing 'result'")
        else:
            raise VectorFileError(
                f"{where}.level: {level!r} is not automatically replayable "
                "(only 'op' and 'trace' are)")
    return vectors


def load_vectors(path: str | Path) -> list[dict[str, Any]]:
    with open(path, "r", encoding="utf-8") as handle:
        return parse_vectors(json.load(handle))


@dataclass(frozen=True)
class ReplayContext:
    """单次调用的上下文；后端可以选择只用前两个参数。"""

    suite: str
    id: str
    name: str
    level: str
    step_index: int | None
    step_op: str | None
    fixtures: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class Failure:
    suite: str
    id: str
    name: str
    where: str
    message: str
    expected: Any = None
    actual: Any = None

    def format(self, max_length: int = 320) -> str:
        head = f"[{self.suite} {self.id}] {self.name}: {self.where}: {self.message}"
        if self.message == "result mismatch":
            head += (
                f"\n    expected: {_brief(self.expected, max_length)}"
                f"\n    actual:   {_brief(self.actual, max_length)}"
            )
        return head


@dataclass
class SuiteStat:
    passed: int = 0
    failed: int = 0


@dataclass
class Report:
    total: int = 0
    passed: int = 0
    failed: int = 0
    calls: int = 0
    suites: dict[str, SuiteStat] = field(default_factory=dict)
    failures: list[Failure] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return self.failed == 0


Call = Callable[[str, Any, ReplayContext], Any]


def _context(vector: Mapping[str, Any], fixtures: Mapping[str, Any],
             step_index: int | None = None, step_op: str | None = None) -> ReplayContext:
    return ReplayContext(
        suite=vector["suite"],
        id=vector["id"],
        name=vector["name"],
        level=vector["level"],
        step_index=step_index,
        step_op=step_op,
        fixtures=fixtures,
    )


def replay(
    vectors: Sequence[Mapping[str, Any]],
    call: Call,
    *,
    fixtures: Mapping[str, Any] | None = None,
    suites: Sequence[str] | None = None,
    fail_fast: bool = False,
) -> Report:
    """按文件顺序回放给定向量；`call` 是被测实现（或测试替身）。

    `fixtures=None` 表示不做夹具名字校验；给出映射（哪怕为空 dict）时，
    每条向量声明的 `fixtures` 名字都必须能在映射里找到。
    """
    wanted = set(suites) if suites else None
    report = Report()
    fixture_map: Mapping[str, Any] = fixtures if fixtures is not None else {}

    for vector in vectors:
        if wanted is not None and vector["suite"] not in wanted:
            continue
        report.total += 1
        stat = report.suites.setdefault(vector["suite"], SuiteStat())
        failure, calls = _replay_vector(vector, call, fixtures, fixture_map)
        report.calls += calls
        if failure is None:
            report.passed += 1
            stat.passed += 1
        else:
            report.failed += 1
            stat.failed += 1
            report.failures.append(failure)
            if fail_fast:
                break
    return report


def _replay_vector(
    vector: Mapping[str, Any],
    call: Call,
    fixtures: Mapping[str, Any] | None,
    fixture_map: Mapping[str, Any],
) -> tuple[Failure | None, int]:
    """回放一条向量，返回 (失败或 None, 实际调用次数)。"""
    suite, vid, name = vector["suite"], vector["id"], vector["name"]
    if fixtures is not None:
        missing = sorted({f for f in vector.get("fixtures", []) if f not in fixtures})
        if missing:
            return Failure(suite, vid, name, "fixtures",
                           "missing fixture(s): " + ", ".join(missing)), 0

    def failed(where: str, message: str, expected: Any = None, actual: Any = None) -> Failure:
        return Failure(suite, vid, name, where, message, expected, actual)

    if vector["level"] == "op":
        ctx = _context(vector, fixture_map)
        try:
            actual = call(vector["op"], vector["args"], ctx)
            if same(actual, vector["expect"]):
                return None, 1
        except Exception as exc:  # 后端异常与编码异常都算这条向量失败
            return failed("expect", f"backend raised {type(exc).__name__}: {exc}"), 1
        return failed("expect", "result mismatch", vector["expect"], actual), 1

    for index, step in enumerate(vector["steps"]):
        ctx = _context(vector, fixture_map, index, step["op"])
        try:
            actual = call(step["op"], step["args"], ctx)
            if same(actual, step["result"]):
                continue
        except Exception as exc:
            return failed(f"steps[{index}].result",
                          f"backend raised {type(exc).__name__}: {exc}"), index + 1
        return failed(f"steps[{index}].result", "result mismatch",
                      step["result"], actual), index + 1
    # trace 的 expect 是对同一批 step result 的断言；逐步全等已蕴含它成立。
    return None, len(vector["steps"])


def _load_backend(spec: str) -> tuple[Call, Mapping[str, Any] | None]:
    """`--backend module:function` 或 `path/to/file.py:function`。"""
    if ":" in spec:
        module_name, attribute = spec.rsplit(":", 1)
    else:
        module_name, attribute = spec, "call"
    path = Path(module_name)
    if module_name.endswith(".py") or path.exists():
        resolved = path.resolve()
        mod_spec = importlib.util.spec_from_file_location("_neume_backend", resolved)
        if mod_spec is None or mod_spec.loader is None:
            raise SystemExit(f"cannot load backend from file {module_name!r}")
        module = importlib.util.module_from_spec(mod_spec)
        sys.modules["_neume_backend"] = module
        mod_spec.loader.exec_module(module)
    else:
        module = importlib.import_module(module_name)
    call = getattr(module, attribute, None)
    if not callable(call):
        raise SystemExit(f"backend has no callable {attribute!r}")
    fixtures = getattr(module, "FIXTURES", None)
    if fixtures is not None and not isinstance(fixtures, Mapping):
        raise SystemExit("backend FIXTURES must be a mapping of fixture name -> object")
    return call, fixtures


def _print_summary(vectors: Sequence[Mapping[str, Any]]) -> None:
    from collections import Counter

    levels = Counter(v["level"] for v in vectors)
    suites = len({v["suite"] for v in vectors})
    steps = sum(len(v.get("steps", [])) for v in vectors)
    print(f"loaded {len(vectors)} vectors in {suites} suites "
          f"(op {levels.get('op', 0)}, trace {levels.get('trace', 0)}); "
          f"{steps} trace steps")


def _print_report(report: Report, max_failures: int, max_length: int) -> None:
    print(f"replayed {report.total} vectors: {report.passed} passed, {report.failed} failed; "
          f"{report.calls} calls compared")
    if report.suites:
        width = max(len(name) for name in report.suites)
        for suite in sorted(report.suites):
            stat = report.suites[suite]
            print(f"  {suite:<{width}}  {stat.passed:>3} passed  {stat.failed:>3} failed")
    for failure in report.failures[:max_failures]:
        print("FAIL " + failure.format(max_length))
    if len(report.failures) > max_failures:
        print(f"... and {len(report.failures) - max_failures} more failure(s)")
    print("PASS" if report.ok else "FAILED")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Replay NeumeCore conformance vectors against a backend callable.")
    parser.add_argument("vectors", nargs="?", default="vectors.json",
                        help="path to vectors.json (default: ./vectors.json)")
    parser.add_argument("--backend", metavar="MODULE:FUNCTION",
                        help="backend callable: module:function or path/to/file.py:function")
    parser.add_argument("--suite", action="append", default=[], metavar="NAME",
                        help="only replay this suite (repeatable)")
    parser.add_argument("--fail-fast", action="store_true",
                        help="stop after the first failing vector")
    parser.add_argument("--max-failures", type=int, default=20,
                        help="how many failures to print (default: 20)")
    parser.add_argument("--max-length", type=int, default=320,
                        help="maximum characters per expected/actual snippet")
    args = parser.parse_args(argv)

    try:
        vectors = load_vectors(args.vectors)
    except (OSError, json.JSONDecodeError, VectorFileError) as exc:
        print(f"vectors: {args.vectors}: {exc}", file=sys.stderr)
        return 2

    _print_summary(vectors)
    if args.backend is None:
        print("structure valid; no --backend given, so no implementation was replayed")
        return 0
    call, fixtures = _load_backend(args.backend)
    report = replay(vectors, call, fixtures=fixtures,
                    suites=args.suite or None, fail_fast=args.fail_fast)
    _print_report(report, args.max_failures, args.max_length)
    return 0 if report.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
