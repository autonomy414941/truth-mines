"""Small controls for verify.py. Run: python3 -m unittest -v test_verify"""
import gzip
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest
from itertools import combinations, product

import verify

SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify.py")
NEAR = ((1, 0), (-1, 0), (0, 1), (0, -1))
POINT = ((0, 0),)
BOX = [[x, y] for x in range(3) for y in range(3)]


def cert(generator=(), cylinders=(), rate=(1, 5)):
    return {"rate": list(rate), "generator": list(generator), "cylinders": list(cylinders)}


SINGLE = cert([[[[0, 0]], -1]])  # -G H({0}) = 1 - 4 lambda (H(domino) - 1)


def run(c, *args, gz=False):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "c.json")
        data = json.dumps(c).encode()
        with open(path, "wb") as f:
            f.write(gzip.compress(data) if gz else data)
        p = subprocess.run([sys.executable, SCRIPT, path, *args], capture_output=True, text=True)
    return p.returncode, p.stdout


def naive(c, H):
    """D * bracket at concrete values H, straight from the definitions with Python sets."""
    N, D = c["rate"]
    total = 0
    for A, w in c["generator"]:
        A = {tuple(p) for p in A}
        g = D * sum(H(A - {x}) - H(A) for x in A)
        g += N * sum(H(A | {y}) - H(A) for x in A for y in [(x[0] + a, x[1] + b) for a, b in NEAR] if y not in A)
        total += w * g
    for I, Z, v in c["cylinders"]:
        I, Z = [tuple(p) for p in I], {tuple(p) for p in Z}
        atom = -sum((-1) ** k * H(Z | set(U)) for k in range(len(I) + 1) for U in combinations(I, k))
        total -= D * v * atom
    return total


def random_values(rng):
    table = {}
    return lambda S: table.setdefault(verify.canonical(S), rng.randint(-10**6, 10**6)) if S else 0


def random_cert(rng):
    gen = [[rng.sample(BOX, rng.randint(1, 4)), rng.randint(-5, 5)] for _ in range(4)]
    cyl = []
    for _ in range(12):  # exact assignments on the 3x3 box share one base
        I = rng.sample(BOX, rng.randint(1, 9))
        cyl.append([I, [p for p in BOX if p not in I], rng.randint(0, 5)])
    for _ in range(6):  # partial cylinders on smaller bases
        S = rng.sample(BOX, rng.randint(1, 6))
        k = rng.randint(1, len(S))
        cyl.append([S[:k], S[k:], rng.randint(0, 5)])
    return cert(gen, cyl, (rng.randint(1, 9), rng.randint(1, 9)))


def moved(c, rng):
    a, b, swap = rng.choice((1, -1)), rng.choice((1, -1)), rng.random() < 0.5
    tx, ty = rng.randint(-9, 9), rng.randint(-9, 9)
    f = lambda p: [a * p[1] + tx, b * p[0] + ty] if swap else [a * p[0] + tx, b * p[1] + ty]
    return cert([[list(map(f, A)), w] for A, w in c["generator"]],
                [[list(map(f, I)), list(map(f, Z)), v] for I, Z, v in c["cylinders"]], c["rate"])


class Controls(unittest.TestCase):
    def test_singleton_at_threshold(self):
        # min over H(domino) in [1, 2] of D - 4N (H(domino) - 1) is D - 4N, zero exactly at 1/4
        for rate, low in [((1, 5), 1), ((99, 400), 4), ((1, 4), 0), ((26, 100), -4)]:
            self.assertEqual(verify.minimum(verify.coefficients(SINGLE, rate)[0]), low)
        code, out = run(SINGLE)
        self.assertEqual((code, "sign: positive" in out), (0, True))
        code, out = run(SINGLE, "--rate", "1/4")
        self.assertEqual(code, 1)
        self.assertIn("rate: lambda = 1/4 (override)", out)
        self.assertIn("sign: zero", out)

    def test_repeated_neighbouring_edges(self):
        # A = {(0,0),(1,1)}: (1,0) and (0,1) each touch both sites, so the L-tromino gets 2 x 2 terms
        coef, _ = verify.coefficients(cert([[[[0, 0], [1, 1]], 1]]), (3, 7))
        c = verify.canonical
        self.assertEqual(coef, {c([(0, 0), (1, 1)]): -2 * 7 - 8 * 3, POINT: 2 * 7,
                                c([(0, 0), (1, 0), (1, 1)]): 4 * 3, c([(0, 0), (1, 0), (2, 1)]): 4 * 3})

    def test_classes_count_free_polyominoes(self):
        shapes, counts = {POINT}, [1]
        for _ in range(6):
            shapes = {verify.canonical(S + ((x + a, y + b),)) for S in shapes for x, y in S
                      for a, b in NEAR if (x + a, y + b) not in S}
            counts.append(len(shapes))
        self.assertEqual(counts, [1, 1, 2, 5, 12, 35, 108])

    def test_symmetry_invariance_and_cancellation(self):
        rng = random.Random(1)
        for _ in range(5):
            c = random_cert(rng)
            self.assertEqual(verify.coefficients(c)[0], verify.coefficients(moved(c, rng))[0])
        c = random_cert(rng)
        both = cert(c["generator"] + [[A, -w] for A, w in moved(c, rng)["generator"]])
        self.assertEqual(verify.coefficients(both)[0], {})
        self.assertEqual(run(both)[0], 1)  # a zero minimum proves nothing

    def test_atom_cancellation(self):
        # the atoms of all exact assignments with I nonempty add up to H(base)
        every = [[I, [p for p in BOX if p not in I], 1]
                 for s in range(1, 512) for I in [[BOX[j] for j in range(9) if s >> j & 1]]]
        coef, info = verify.coefficients(cert(cylinders=every))
        self.assertEqual((coef, info["transform"]), ({verify.canonical([tuple(p) for p in BOX]): -5}, 1))
        # a cylinder equals the sum of its refinements to exact assignments on the 3x3 box
        rng = random.Random(2)
        for _ in range(5):
            S = rng.sample(BOX, rng.randint(1, 6))
            k = rng.randint(1, len(S))
            rest = [p for p in BOX if p not in S]
            parts = [[S[:k] + [p for j, p in enumerate(rest) if s >> j & 1],
                      S[k:] + [p for j, p in enumerate(rest) if not s >> j & 1], 3] for s in range(1 << len(rest))]
            self.assertEqual(verify.coefficients(cert(cylinders=[[S[:k], S[k:], 3]]))[0],
                             verify.coefficients(cert(cylinders=parts))[0])

    def test_transform_matches_direct_expansion_and_definitions(self):
        rng = random.Random(3)
        for _ in range(5):
            c = random_cert(rng)
            fast, info = verify.coefficients(c, method="transform")
            slow, _ = verify.coefficients(c, method="direct")
            self.assertEqual(fast, slow)
            H = random_values(rng)
            self.assertEqual(sum(k * H(S) for S, k in fast.items()), naive(c, H))

    def test_minimum_matches_box_vertices(self):
        rng = random.Random(4)
        for rate in [(1, 5), (2, 3), (7, 2)]:
            c = cert([[[[0, 0], [1, 1]], rng.randint(-9, 9)], [[[0, 0]], rng.randint(-9, 9)]],
                     [[[[0, 0]], [[1, 1]], rng.randint(0, 9)], [[[0, 0], [1, 0]], [], rng.randint(0, 9)]], rate)
            coef, _ = verify.coefficients(c)
            free = [S for S in coef if len(S) > 1]
            vertices = [dict(zip(free, vals)) for vals in product(*[(1, len(S)) for S in free])]
            best = min(naive(c, lambda S: len(S) if len(S) < 2 else h.get(verify.canonical(S), 1)) for h in vertices)
            self.assertEqual(verify.minimum(coef), best)

    def test_denominator_scales_cylinders(self):
        # lambda = 1/10: bracket = 1 - (4/10 + 1)(H(domino) - 1) has minimum -2/5, i.e. -4 at D = 10.
        # Scaling only the generator part would give 10 - 4 - 1 = +5 and a spurious pass.
        c = cert(SINGLE["generator"], [[[[0, 0]], [[1, 0]], 1]], (1, 10))
        code, out = run(c)
        self.assertEqual(code, 1)
        self.assertIn("exact minimum of D * bracket (D = 10): -4", out)
        self.assertIn("exact minimum of bracket: -2/5", out)

    def test_rejects_malformed_input(self):
        bad = [cert([[[], 1]]), cert([[[[0, 0], [0, 0]], 1]]), cert([[[[0, True]], 1]]), cert([[[[0, 0]], 1.0]]),
               cert(cylinders=[[[], [[0, 0]], 1]]), cert(cylinders=[[[[0, 0]], [[0, 0]], 1]]),
               cert(cylinders=[[[[0, 0]], [], -1]]), cert(rate=(1, 0)), cert(rate=(-1, 5))]
        for c in bad:
            with self.assertRaises(ValueError):
                verify.coefficients(c)
        self.assertEqual(run(bad[0])[0], 2)
        self.assertEqual(run(SINGLE, "--rate", "1/0")[0], 2)

    def test_gzip_input(self):
        c = random_cert(random.Random(5))
        self.assertEqual(run(c, gz=True), run(c))


if __name__ == "__main__":
    unittest.main()
