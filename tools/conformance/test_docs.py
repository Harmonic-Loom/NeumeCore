"""文档守卫：HOST_CONTRACTS / PORTING 的关键清单不得与仓库脱节。

运行方式同 test_replay.py：
    python -m unittest discover -s tools/conformance -p "test_*.py"
"""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs"


class HostContractsGuard(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.text = (DOCS / "HOST_CONTRACTS.md").read_text(encoding="utf-8")

    def test_ids_are_contiguous_and_match_the_summary_table(self) -> None:
        headings = re.findall(r"^## (HC-\d+)\b", self.text, re.M)
        expected = [f"HC-{i:02d}" for i in range(1, len(headings) + 1)]
        self.assertEqual(headings, expected, "HC headings must run HC-01, HC-02, ...")
        table = re.findall(r"^\| (HC-\d+) \|", self.text, re.M)
        self.assertEqual(table, headings, "summary table and section headings disagree")
        self.assertGreaterEqual(len(headings), 10)

    def test_every_mentioned_contract_id_has_a_section(self) -> None:
        headings = set(re.findall(r"^## (HC-\d+)\b", self.text, re.M))
        mentioned = set(re.findall(r"HC-\d+", self.text))
        self.assertLessEqual(mentioned, headings)

    def test_lean_paths_mentioned_in_the_doc_exist(self) -> None:
        paths = set(re.findall(r"NeumeCore/[A-Za-z0-9_./-]+\.lean", self.text))
        self.assertGreater(len(paths), 10)
        for rel in paths:
            self.assertTrue((ROOT / rel).is_file(), f"documented Lean file missing: {rel}")

    def test_relative_markdown_links_resolve(self) -> None:
        for target in re.findall(r"\]\(([^)]+)\)", self.text):
            if target.startswith(("http://", "https://", "#")):
                continue
            path = target.split("#", 1)[0]
            if not path:
                continue
            self.assertTrue((DOCS / path).exists(), f"broken link in HOST_CONTRACTS: {target}")


class PortingGuard(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.text = (DOCS / "PORTING.md").read_text(encoding="utf-8")
        with open(ROOT / "vectors.json", encoding="utf-8") as handle:
            cls.vectors = json.load(handle)["vectors"]

    def test_suite_table_matches_vectors_json(self) -> None:
        start = self.text.index("## 2.")
        end = self.text.index("## 3.")
        rows = re.findall(r"^\| ([A-Za-z][A-Za-z0-9]*) \| (\d+) \|",
                          self.text[start:end], re.M)
        self.assertEqual({name: int(count) for name, count in rows},
                         Counter(v["suite"] for v in self.vectors))
        self.assertEqual(sum(int(count) for _, count in rows), len(self.vectors))

    def test_relative_markdown_links_resolve(self) -> None:
        for target in re.findall(r"\]\(([^)]+)\)", self.text):
            if target.startswith(("http://", "https://", "#")):
                continue
            path = target.split("#", 1)[0]
            if not path:
                continue
            self.assertTrue((DOCS / path).exists(), f"broken link in PORTING: {target}")


if __name__ == "__main__":
    unittest.main()
