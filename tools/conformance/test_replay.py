"""Driver 自测：不验证语义，只验证回放驱动器本身的机制。

运行：
    python -m unittest discover -s tools/conformance -p "test_*.py"
"""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import replay  # noqa: E402


ROOT = Path(__file__).resolve().parents[2]
VECTORS_PATH = ROOT / "vectors.json"


def vector(suite: str, vid: str, level: str, **fields: object) -> dict:
    base = {"suite": suite, "id": vid, "name": vid, "level": level,
            "expect": None}
    base.update(fields)
    return base


def document(vectors: list[dict]) -> dict:
    return {"format": "neumecore-conformance/1", "count": len(vectors),
            "vectors": vectors}


class CurrentVectorsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.vectors = replay.load_vectors(VECTORS_PATH)

    def test_shape_and_levels(self) -> None:
        self.assertEqual(len(self.vectors), 675)
        levels = Counter(v["level"] for v in self.vectors)
        self.assertEqual(levels, {"op": 236, "trace": 439})
        self.assertEqual(len({v["suite"] for v in self.vectors}), 19)
        self.assertNotIn("assert", {v["level"] for v in self.vectors})

    def test_recorded_backend_replays_every_vector(self) -> None:
        """把录制结果本身当后端：驱动应当能处理全部 675 条的形状。

        这不是语义验证（结果来自同一份向量），只是证明驱动器对每一条
        op/trace 向量都能正确解码、调用并比较——包括 18 条带 op 字段的 trace。
        """
        calls: list[tuple[str, str, object, object]] = []
        for v in self.vectors:
            if v["level"] == "op":
                calls.append((v["suite"], v["op"], v["args"], v["expect"]))
            else:
                for step in v["steps"]:
                    calls.append((v["suite"], step["op"], step["args"], step["result"]))
        remaining = iter(calls)

        def call(op, args, ctx):
            suite, expected_op, expected_args, result = next(remaining)
            self.assertEqual(ctx.suite, suite)
            self.assertEqual(op, expected_op)
            self.assertEqual(replay.canonical(args), replay.canonical(expected_args))
            return result

        report = replay.replay(self.vectors, call)
        self.assertEqual((report.total, report.passed, report.failed), (675, 675, 0))
        self.assertEqual(report.calls, len(calls))
        self.assertEqual(sum(1 for _ in remaining), 0)


class NormalizationTest(unittest.TestCase):
    def test_bool_tag_and_json_bool_are_the_same(self) -> None:
        self.assertTrue(replay.same(True, {"$tag": "true"}))
        self.assertTrue(replay.same(False, {"$tag": "false"}))
        self.assertTrue(replay.same({"a": [{"$tag": "true"}]}, {"a": [True]}))

    def test_types_are_strict(self) -> None:
        self.assertFalse(replay.same(True, 1))
        self.assertFalse(replay.same(False, 0))
        self.assertFalse(replay.same(1, "1"))
        self.assertFalse(replay.same(None, []))

    def test_field_order_is_irrelevant(self) -> None:
        self.assertTrue(replay.same({"a": 1, "b": 2}, {"b": 2, "a": 1}))
        self.assertEqual(replay.canonical({"b": 2, "a": 1}),
                         replay.canonical({"a": 1, "b": 2}))

    def test_non_json_value_is_rejected(self) -> None:
        with self.assertRaises(TypeError):
            replay.canonical(object())


class SyntheticReplayTest(unittest.TestCase):
    def test_op_pass(self) -> None:
        vectors = [vector("S", "O1", "op", op="Op.f", args=[1, 2],
                          expect=[3])]
        report = replay.replay(vectors, lambda op, args, ctx: [3])
        self.assertTrue(report.ok)
        self.assertEqual(report.calls, 1)

    def test_op_mismatch_is_reported(self) -> None:
        vectors = [vector("S", "O1", "op", op="Op.f", args=[1, 2],
                          expect=[3])]
        report = replay.replay(vectors, lambda op, args, ctx: [4])
        self.assertFalse(report.ok)
        failure = report.failures[0]
        self.assertEqual((failure.where, failure.message), ("expect", "result mismatch"))
        self.assertEqual((failure.expected, failure.actual), ([3], [4]))

    def test_trace_compares_every_step_in_order(self) -> None:
        vectors = [vector(
            "S", "T1", "trace",
            steps=[{"op": "Op.a", "args": [1], "result": 10},
                   {"op": "Op.b", "args": [10], "result": 20}],
            # projection of the last result, NOT equal to it: this is fine
            expect={"doubled": 20},
        )]
        seen = []

        def call(op, args, ctx):
            seen.append((op, ctx.step_index))
            return 10 if op == "Op.a" else 20

        report = replay.replay(vectors, call)
        self.assertTrue(report.ok)
        self.assertEqual(seen, [("Op.a", 0), ("Op.b", 1)])
        self.assertEqual(report.calls, 2)

    def test_trace_reports_first_bad_step(self) -> None:
        vectors = [vector(
            "S", "T1", "trace",
            steps=[{"op": "Op.a", "args": [1], "result": 10},
                   {"op": "Op.b", "args": [10], "result": 20}],
            expect=20,
        )]

        def call(op, args, ctx):
            return 10 if op == "Op.a" else 21

        report = replay.replay(vectors, call)
        self.assertEqual(report.failed, 1)
        self.assertEqual(report.failures[0].where, "steps[1].result")
        self.assertEqual(report.calls, 2)  # stopped after the bad step

    def test_backend_exception_is_a_failure(self) -> None:
        vectors = [vector("S", "O1", "op", op="Op.f", args=[], expect=1)]

        def call(op, args, ctx):
            raise ValueError("boom")

        report = replay.replay(vectors, call)
        self.assertEqual(report.failed, 1)
        self.assertIn("ValueError: boom", report.failures[0].message)

    def test_fixture_names_are_checked_when_a_table_is_given(self) -> None:
        vectors = [vector("S", "O1", "op", op="Op.f", args=[], expect=1,
                          fixtures=["digestFn"])]
        report = replay.replay(vectors, lambda op, args, ctx: 1, fixtures={})
        self.assertEqual(report.failed, 1)
        self.assertEqual(report.failures[0].where, "fixtures")
        self.assertIn("digestFn", report.failures[0].message)
        self.assertEqual(report.calls, 0)
        # 不传 fixtures 表示不做这项检查
        self.assertTrue(replay.replay(vectors, lambda op, args, ctx: 1).ok)

    def test_context_exposes_metadata_and_fixtures(self) -> None:
        vectors = [vector("S", "T1", "trace",
                          steps=[{"op": "Op.a", "args": [], "result": 0}],
                          expect=0, fixtures=["fn"])]
        got = []

        def call(op, args, ctx):
            got.append(ctx)
            return 0

        replay.replay(vectors, call, fixtures={"fn": object()})
        ctx = got[0]
        self.assertEqual((ctx.suite, ctx.id, ctx.level), ("S", "T1", "trace"))
        self.assertEqual((ctx.step_index, ctx.step_op), (0, "Op.a"))
        self.assertIn("fn", ctx.fixtures)

    def test_suite_filter(self) -> None:
        vectors = [vector("A", "A1", "op", op="Op.f", args=[], expect=1),
                   vector("B", "B1", "op", op="Op.f", args=[], expect=2)]
        report = replay.replay(vectors, lambda op, args, ctx: 1, suites=["A"])
        self.assertEqual(report.total, 1)


class ValidationTest(unittest.TestCase):
    def good(self) -> list[dict]:
        return [vector("S", "O1", "op", op="Op.f", args=[], expect=1)]

    def test_count_must_match(self) -> None:
        doc = document(self.good())
        doc["count"] = 2
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(doc)

    def test_duplicate_key_rejected(self) -> None:
        vectors = self.good() + self.good()
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(document(vectors))

    def test_suites_must_be_contiguous(self) -> None:
        vectors = [vector("A", "A1", "op", op="Op.f", args=[], expect=1),
                   vector("B", "B1", "op", op="Op.f", args=[], expect=1),
                   vector("A", "A2", "op", op="Op.f", args=[], expect=1)]
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(document(vectors))

    def test_assert_level_is_not_silently_skipped(self) -> None:
        vectors = [vector("S", "A1", "assert", expect=True)]
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(document(vectors))

    def test_trace_needs_steps(self) -> None:
        vectors = [vector("S", "T1", "trace", expect=None, steps=[])]
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(document(vectors))

    def test_step_needs_result(self) -> None:
        vectors = [vector("S", "T1", "trace", expect=None,
                          steps=[{"op": "Op.a", "args": []}])]
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(document(vectors))

    def test_op_needs_args(self) -> None:
        vectors = [vector("S", "O1", "op", op="Op.f", expect=1)]
        with self.assertRaises(replay.VectorFileError):
            replay.parse_vectors(document(vectors))


if __name__ == "__main__":
    unittest.main()
