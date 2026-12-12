"""Independently decode every witness and test rejection of damaged certificates."""

from itertools import combinations
from pathlib import Path
import subprocess
import tempfile
import unittest

from replay import CASES, HERE, build


def decode(x, bits, trits):
    digits = []
    for radix in [2] * (bits - 1) + [3] * trits:
        x, digit = divmod(x, radix)
        digits.append(digit)
    return (x, *digits)


class CompletionTest(unittest.TestCase):
    def test_witnesses(self):
        for bits, (name, t, d, n, r, _, _) in CASES.items():
            for line in (HERE / f"{name}.txt").read_text().splitlines():
                left, right = line.split("|")
                base = [decode(int(x), bits, t) for x in left.split()]
                extra = [decode(int(x), bits, t) for x in right.split()]
                self.assertEqual(len(base), n)
                self.assertLess(len(extra), r)
                self.assertTrue(all(x[0] == 0 for x in base))
                self.assertTrue(all(x[0] in (0, 1) for x in extra))
                for x, y in combinations(base + extra, 2):
                    self.assertGreaterEqual(sum(a != b for a, b in zip(x, y)), d)

    def test_corruption(self):
        with tempfile.TemporaryDirectory() as directory:
            checker = Path(directory) / "completion"
            build(checker)
            data = (HERE / "nine-bits-three-trits.txt").read_text()
            first, rest = data.split("\n", 1)
            for damaged, error in [
                (rest, "missing base orbit"),
                (first + "\n" + data, "duplicate base orbit"),
                (first.rsplit(" ", 1)[0], "larger completion"),
                (first.rsplit(" ", 1)[0] + " 0", "bad witness distance"),
                (first + " -1", "extra out of range"),
                (first + " x", "invalid integer"),
            ]:
                result = subprocess.run([checker, "10"], text=True, input=damaged,
                                        capture_output=True, check=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stderr)

    def test_small_search(self):
        with tempfile.TemporaryDirectory() as directory:
            checker = Path(directory) / "small"
            build(checker, "test_completion.cpp")
            subprocess.run([checker], check=True)


if __name__ == "__main__":
    unittest.main()
