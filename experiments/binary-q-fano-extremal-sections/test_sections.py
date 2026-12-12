"""Small independent checks on the pruning rules and certificate reader."""

import unittest
from itertools import combinations
from pathlib import Path

import verify_sections as v


class SectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = Path(__file__).with_name("classes.txt").read_text(encoding="ascii")
        cls.rows = v.read_classes(cls.text)

    def test_coloring_branches(self):
        # Check both completeness and absence of duplicate leaves for every
        # clique size in every labelled simple graph on five vertices.
        vertices = range(5)
        pairs = list(combinations(vertices, 2))

        def search(pool, need):
            if need == 0:
                yield frozenset()
                return
            for i, common in v.branch_vertices(neighbors, pool, need):
                for rest in search(common, need - 1):
                    yield rest | {i}

        for mask in range(1 << len(pairs)):
            edges = {pair for i, pair in enumerate(pairs) if (mask >> i) & 1}
            neighbors = [0] * len(vertices)
            for x, y in edges:
                neighbors[x] |= 1 << y
                neighbors[y] |= 1 << x
            for k in range(1, 6):
                expected = [frozenset(s) for s in combinations(vertices, k)
                            if all(e in edges for e in combinations(s, 2))]
                self.assertCountEqual(search(31, k), expected)

    def test_spreads_by_disjointness(self):
        # Directly try all five-subsets of the 35 planes of ker(Q) through P.
        choices = [i for i, plane in enumerate(v.PLANES) if v.P in plane and plane <= v.KERNEL[v.Q]]
        expected = [frozenset(s) for s in combinations(choices, 5)
                    if len(set().union(*(v.PLANES[i] for i in s))) == 31]
        self.assertCountEqual(v.stars(v.P, v.Q), expected)

    def test_adjacency(self):
        # Include two possible rows at P and the same row at different points.
        labels = [(v.P, v.Q), (v.Q, v.P), (v.P, 16), (2, 16)]
        vertices, neighbors = v.graph(labels)
        for i, (x, f, s) in enumerate(vertices):
            for j, (y, g, t) in enumerate(vertices):
                compatible = (x != y and f != g and all(
                    len(v.PLANES[a] & v.PLANES[b]) <= 1 for a, b in combinations(s | t, 2)))
                self.assertEqual(bool((neighbors[i] >> j) & 1), compatible)

    def test_recover_deleted_planes(self):
        for blocks, _ in self.rows:
            partial = blocks - set(sorted(blocks)[:3])
            self.assertIn(blocks, v.completions(partial, v.degree(partial)))

    def test_reject_bad_planes_and_counts(self):
        with self.assertRaisesRegex(ValueError, "dependent"):
            v.plane((1, 2, 3))
        row = self.text.splitlines()[0].split()
        row[-1] = row[-2]
        with self.assertRaisesRegex(ValueError, "degrees"):
            v.read_classes(" ".join(row))
        with self.assertRaisesRegex(ValueError, "foci"):
            v.section_data(self.rows[0][0], 16)

    def test_reject_false_group_order(self):
        blocks, order = self.rows[0]
        wrong = [(blocks, order + 1)] + self.rows[1:]
        with self.assertRaisesRegex(ValueError, "automorphism order"):
            v.classify(wrong, {s for s, _ in self.rows})

    def test_reject_incomplete_or_repeated_classes(self):
        supplied = {s for s, _ in self.rows}
        for rows in [self.rows[:-1], self.rows[:-1] + self.rows[:1]]:
            with self.assertRaisesRegex(ValueError, "representatives"):
                v.classify(rows, supplied)


if __name__ == "__main__":
    unittest.main()
