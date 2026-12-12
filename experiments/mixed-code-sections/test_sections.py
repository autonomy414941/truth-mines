"""Small direct enumerations and negative tests of the section verifier."""

from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import unittest

from sections import (
    Sections, binary_patterns, check_case, has_clique, indices, row_permutations, shells,
)


def distance(u, v):
    return sum(a != b for a, b in zip(u, v, strict=True))


def words(q, length):
    return list(product(range(q), repeat=length))


def canonical(column):
    # Lexicographically least under all relabellings of the alphabet.
    return min(tuple(p[a] for a in column) for p in permutations(range(3)))


class Enumeration(unittest.TestCase):
    def test_binary_projections(self):
        # Exhaust the unsplit projection multisets before any reduction.
        b, t = 3, 2
        bits = words(2, b)
        for n, d in ((4, 3), (5, 3), (4, 2)):
            expected = {}
            for rows in combinations_with_replacement(range(len(bits)), n):
                distances = [distance(bits[i], bits[j]) for i, j in combinations(rows, 2)]
                slack = sum(distances) + t * (n * n // 3) - d * len(distances)
                if slack >= 0 and min(distances) + t >= d:
                    expected[rows] = slack
            actual = {}
            for rows, budget in binary_patterns(n, b, t, d).items():
                for perm in permutations(range(b)):
                    for flips in bits:
                        image = [tuple(bits[i][j] ^ a for j, a in zip(perm, flips)) for i in rows]
                        actual[tuple(sorted(bits.index(x) for x in image))] = budget
            self.assertEqual(expected, actual)

    def test_row_permutations(self):
        rows = (0, 0, 1, 2, 3, 3)
        bits = words(2, 2)
        expected = set()
        for p in permutations(range(len(rows))):
            for perm in permutations(range(2)):
                for flips in bits:
                    f = [tuple(x[j] ^ a for j, a in zip(perm, flips)) for x in bits]
                    if all(f[x] == bits[rows[p[i]]] for i, x in enumerate(rows)):
                        expected.add(p)
        self.assertEqual(expected, set(row_permutations(rows, 2)))

    def test_bases_and_extensions(self):
        # Enumerate even non-normalized ternary arrays, then take the
        # minimum under all symbol permutations and sort their columns.
        trits = words(3, 2)
        bits = words(2, 2)
        all_words = list(product(range(4), range(9)))

        def expand(pair):
            return bits[pair[0]] + trits[pair[1]]

        for d in (2, 3):
            space = Sections(2, 2, d)
            for x, slack in binary_patterns(3, 2, 2, d).items():
                expected = set()
                for y in product(trits, repeat=len(x)):
                    block = [bits[i] + v for i, v in zip(x, y)]
                    if all(distance(a, b) >= d for a, b in combinations(block, 2)):
                        cols = sorted(map(canonical, zip(*y)))
                        expected.add(tuple(trits.index(w) for w in zip(*cols)))
                self.assertEqual(expected, set(space.bases(x, slack)))
                for rows in expected:
                    base = list(map(expand, zip(x, rows)))
                    direct = {u for u in all_words if all(distance(expand(u), v) >= d-1
                                                         for v in base)}
                    candidates = space.candidates(x, rows)
                    self.assertEqual(direct, set(candidates))
                    for i, mask in enumerate(space.graph(candidates)):
                        self.assertEqual(set(indices(mask)), {
                            j for j in range(i)
                            if distance(expand(candidates[i]), expand(candidates[j])) >= d
                        })

    def test_shells(self):
        trits = words(3, 4)
        for i, u in enumerate(trits):
            for j, mask in enumerate(shells(i, 4, 5)):
                self.assertEqual(set(indices(mask)),
                                 {k for k, v in enumerate(trits) if 4-distance(u, v) == j})

    def test_clique_decisions(self):
        # All 1,024 labelled graphs on five vertices.
        vertices = range(5)
        pairs = list(combinations(vertices, 2))
        for mask in range(1 << len(pairs)):
            edges = {pairs[i] for i in indices(mask)}
            adj = [sum(1 << i for i in range(j) if (i, j) in edges) for j in vertices]
            for size in range(7):
                expected = any(set(combinations(c, 2)) <= edges
                               for c in combinations(vertices, size))
                self.assertEqual(expected, has_clique(adj, size))


class Certificates(unittest.TestCase):
    def test_empty_extension(self):
        # Two distance-two rows need distinct bits with one ternary position.
        self.assertEqual(check_case(1, 1, 2, 3, 0, []), (0, 0, {}))
        with self.assertRaisesRegex(ValueError, "uncovered"):
            check_case(1, 1, 2, 2, 0, [])

    def test_corruption(self):
        data = Path(__file__).with_name("nine-rows-distance-seven.txt").read_text().splitlines()

        def run(lines, r=7):
            return check_case(2, 8, 7, 9, r, lines)

        self.assertEqual(run(data), (13, 1188, {4: 2, 5: 9, 6: 1}))
        with self.assertRaisesRegex(ValueError, "uncovered"):
            run(data[1:])
        with self.assertRaisesRegex(ValueError, "repeated"):
            run(data + [data[0]])
        with self.assertRaisesRegex(ValueError, "larger extension"):
            run([data[0].rsplit(" ", 1)[0]] + data[1:])
        with self.assertRaisesRegex(ValueError, "internal distance"):
            run([data[0] + " " + data[0].split()[-1]] + data[1:])
        with self.assertRaisesRegex(ValueError, "cross distance"):
            run([data[0].split("|")[0] + "| 0,0"] + data[1:])
        with self.assertRaisesRegex(ValueError, "forbidden size"):
            run(data, 6)


if __name__ == "__main__":
    unittest.main()
