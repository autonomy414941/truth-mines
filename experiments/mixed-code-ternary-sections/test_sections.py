"""Check the catalogue independently, damage covers and test small searches."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile
import unittest

from replay import CATALOGUE, HERE, build, decode, invariant


class SectionTest(unittest.TestCase):
    def test_extensions(self):
        signatures = set()
        sizes = Counter()
        for line in CATALOGUE.read_text().splitlines():
            code, bit, first, second = [
                [decode(int(s)) for s in group.split()] for group in line.split("|")
            ]
            self.assertEqual((len(code), len(bit)), (19, 8))
            sizes[len(first) + len(second)] += 1
            for groups in ((code, bit), (code, first, second)):
                words = [(a, *w) for a, group in enumerate(groups) for w in group]
                for x, y in combinations(words, 2):
                    self.assertGreaterEqual(sum(i != j for i, j in zip(x, y)), 7)
            signature = invariant(code)
            self.assertNotIn(signature, signatures)
            signatures.add(signature)
            transformed = [(1 - w[1], w[0], *((s + 1) % 3 for s in w[:1:-1]))
                           for w in reversed(code)]
            self.assertEqual(invariant(transformed), signature)
        self.assertEqual(sizes, {11: 5, 12: 5, 13: 4})

    def test_corruption(self):
        with tempfile.TemporaryDirectory() as directory:
            checker = Path(directory) / "triples"
            build(checker, "triples.cpp")
            data = (HERE / "eight-row-sections.txt").read_text()
            first, rest = data.split("\n", 1)
            for damaged, message in [
                (rest, "missing base orbit"),
                (first + "\n" + data, "duplicate base orbit"),
                (first.rsplit(" ", 1)[0], "bad row count"),
                (first.rsplit(" ", 1)[0] + " -1", "base out of range"),
                ("0 " * 8, "bad witness distance"),
            ]:
                result = subprocess.run([checker, "large"], input=damaged, text=True,
                                        capture_output=True, check=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)

    def test_small_search(self):
        with tempfile.TemporaryDirectory() as directory:
            checker = Path(directory) / "small"
            build(checker, "test_sections.cpp")
            subprocess.run([checker], check=True)


if __name__ == "__main__":
    unittest.main()
