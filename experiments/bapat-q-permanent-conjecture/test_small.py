"""Compare with literal permutation sums and an order-sensitive three-block example."""

from itertools import permutations
from math import factorial, prod
from unittest import TestCase, main

from verify import mul, product_mass, wedge_mass


def gram(v, w):
    parts = [mul((a, -b), z) for (a, b), z in zip(v, w)]
    return tuple(map(sum, zip(*parts)))


class SmallGramTest(TestCase):
    def compare(self, blocks):
        rows = [(mul(a, s), mul(b, s)) for a, b in blocks
                for s in ((1, 0), (1, 1), (0, 1), (-1, 1))]
        n = len(rows)
        g = [[gram(v, w) for w in rows] for v in rows]
        h = [[2 * z[0] for z in row] for row in g]
        a = [[64 * h[i][j] + int(i == j) for j in range(n)] for i in range(n)]
        p = lifted = signed = signed_lifted = real = imag = 0
        for perm in permutations(range(n)):
            inv = sum(perm[j] < perm[i] for i in range(n) for j in range(i + 1, n))
            weight = n * (n - 1) - 4 * inv
            z = (1, 0)
            for i, j in enumerate(perm):
                z = mul(z, g[j][i])
            real += weight * z[0]
            imag += weight * z[1]
            x = prod(h[j][i] for i, j in enumerate(perm))
            y = prod(a[j][i] for i, j in enumerate(perm))
            p += x
            signed += weight * x
            lifted += y
            signed_lifted += weight * y

        fact = [factorial(i) for i in range(n + 1)]
        scale = 4 ** len(blocks)
        self.assertEqual(p, scale * product_mass(blocks, fact))
        self.assertEqual((real, imag), (2 * scale * wedge_mass(blocks, fact), 0))
        self.assertLessEqual(2 * real, signed)
        self.assertLessEqual(64**n * signed, signed_lifted)
        self.assertLessEqual(64**n * p, lifted)
        self.assertLessEqual(lifted * prod(h[i][i] for i in range(n)),
                             p * prod(a[i][i] for i in range(n)))

    def test_single_block(self):
        self.compare([((1, 2), (3, -1))])

    def test_two_blocks(self):
        self.compare([((1, 2), (3, -1)), ((-3, 2), (-1, 4))])

    def test_order_changes_the_wedge(self):
        x, y = ((1, 0), (0, 0)), ((0, 0), (1, 0))
        fact = [factorial(i) for i in range(13)]
        self.assertEqual(product_mass([x, y, x], fact), product_mass([x, x, y], fact))
        # Each of the 16 early pairs cancels a late pair in the first order.
        # In the second order all 32 determinants have the same sign.
        self.assertEqual(wedge_mass([x, y, x], fact), 0)
        self.assertEqual(wedge_mass([x, x, y], fact), 32**2 * fact[7] * fact[3])


if __name__ == "__main__":
    main()
