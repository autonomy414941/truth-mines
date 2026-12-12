"""Cross-check every code directly and ensure incorrect certificates fail."""

from itertools import combinations
from pathlib import Path
import subprocess
import tempfile
import unittest

from verify_four_trits import DATA, build


def decode(x):
    a, rest = divmod(int(x), 256 * 3**4)
    z, bits = divmod(rest, 256)
    return (a, *(bits >> j & 1 for j in range(8)), *(z // 3**j % 3 for j in range(4)))


class FourTritsTest(unittest.TestCase):
    def test_witnesses(self):
        for line in DATA.read_text().splitlines():
            left, right = line.split("|")
            base = [decode(x) for x in left.split()]
            extra = [decode(x) for x in right.split()]
            self.assertEqual(len(base), 11)
            self.assertTrue(all(x[0] == 0 for x in base))
            self.assertLess(len(extra), 8)
            self.assertTrue(all(x[0] in (0, 1) for x in extra))
            for x, y in combinations(base + extra, 2):
                self.assertGreaterEqual(sum(a != b for a, b in zip(x, y)), 7)

    def test_rejection(self):
        first = DATA.read_text().splitlines()[0]
        with tempfile.TemporaryDirectory() as directory:
            checker = Path(directory) / "four_trits"
            build(checker)
            for data, error in [
                ("", "missing base orbit"),
                (first + "\n" + first, "duplicate base orbit"),
                (first.rsplit(" ", 1)[0], "larger completion"),
                (first + " 0", "bad witness distance"),
            ]:
                result = subprocess.run([checker], text=True, input=data,
                                        capture_output=True, check=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stderr)


if __name__ == "__main__":
    unittest.main()
