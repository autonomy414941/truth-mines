"""Cross-check the search and exercise rejection of damaged certificates."""

from itertools import combinations, product
from pathlib import Path
import unittest

from verify_extensions import all_bases, candidates, check_extension, check_orbits, has_clique


class ExtensionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lines = Path(__file__).with_name("extensions.txt").read_text(encoding="ascii").splitlines()
        cls.bases = [tuple(line.split("|")[0].split()) for line in lines]
        cls.base = cls.bases[0]
        cls.witness = lines[0].split("|")[1].split()

    def test_incomplete_or_duplicate_cover(self):
        universe = all_bases()
        with self.assertRaisesRegex(ValueError, "uncovered bases"):
            check_orbits(universe, self.bases[1:])
        with self.assertRaisesRegex(ValueError, "repeated base orbit"):
            check_orbits(universe, [self.base, self.base])

    def test_corrupted_witness(self):
        with self.assertRaisesRegex(ValueError, "bad cross distance"):
            check_extension(self.base, ["".join(c[0] for c in self.base)])
        with self.assertRaisesRegex(ValueError, "bad distance"):
            check_extension(self.base, [self.witness[0]] * 2)
        with self.assertRaisesRegex(ValueError, "larger extension exists"):
            check_extension(self.base, self.witness[:3])

    def test_candidates_by_positions_of_agreement(self):
        # The first row is all zeros. Fix its four matches and try every
        # assignment of nonzero symbols in the other nine positions.
        rows = list(zip(*self.base, strict=True))
        self.assertEqual(rows[0], ("0",) * 13)
        expected = set()
        for zeros in combinations(range(13), 4):
            choices = ["0" if i in zeros else "12" for i in range(13)]
            for w in product(*choices):
                if all(sum(x != y for x, y in zip(w, row)) == 9 for row in rows[1:]):
                    expected.add("".join(w))
        self.assertCountEqual(candidates(rows), expected)

    def test_all_graphs_on_five_vertices(self):
        vertices = range(5)
        pairs = list(combinations(vertices, 2))
        for flags in product((False, True), repeat=len(pairs)):
            edges = {pair for pair, present in zip(pairs, flags) if present}
            later = [0] * 5
            for i, j in edges:
                later[i] |= 1 << j
            for size in range(7):
                expected = any(set(combinations(s, 2)) <= edges
                               for s in combinations(vertices, size))
                self.assertEqual(has_clique(later, 31, size), expected)


if __name__ == "__main__":
    unittest.main()
