"""Check the affine constructions in the four offset-three cases at 21/11."""

from itertools import combinations
import unittest


class SupportLinksTest(unittest.TestCase):
    def test_offset_three(self):
        for k in range(33, 37):
            with self.subTest(k=k):
                v = 2*k - 3
                self.assertGreaterEqual(11*v, 21*k)
                self.assertLessEqual(12*v, 23*k)
                a, residue = divmod(k, 4)
                changed = ({0, 1}, set(), {0, 1}, {0, 1, 2, 4})[residue]
                delta = -1 if residue == 0 else 1
                fibres = [x for x in range(8) for _ in range(a + delta * (x in changed))]
                self.assertEqual(len(fibres), v + 1)
                points = set(range(v))
                blocks = set()
                for f in range(1, 8):
                    for b in (0, 1):
                        plane = {i for i in points if (f & fibres[i]).bit_count() % 2 == b}
                        self.assertLessEqual(len(plane), k)
                        plane.update(sorted(points - plane)[:k-len(plane)])
                        blocks.add(frozenset(plane))
                self.assertEqual(len(blocks), 14)
                self.assertTrue(all(len(block) == k for block in blocks))
                self.assertTrue(all(any(x in block and y in block and z in block
                                        for block in blocks)
                                    for x, y, z in combinations(points, 3)))


if __name__ == "__main__":
    unittest.main()
