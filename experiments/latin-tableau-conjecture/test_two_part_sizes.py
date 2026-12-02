"""Fast checks of the two-part construction; the full runs are listed in README.md."""
import unittest

from common import cds, check_tableau, partitions, dominates, two_part
from twopart import build, conditions, count_flow


class TwoPartSizes(unittest.TestCase):
    def test_builds_a_tableau_of_type_delta_for_small_shapes(self):
        for a in range(2, 8):
            for b in range(1, a):
                for p in range(1, 6):
                    for q in range(1, 7 - p):
                        lam = two_part(a, b, p, q)
                        delta = cds(lam)
                        T = build(a, b, p, q, delta)
                        self.assertEqual(check_tableau(lam, T, delta), (True, "ok"), (a, b, p, q))

    def test_conditions_match_dominance_and_flow_for_every_type(self):
        for a, b, p, q in [(4, 1, 3, 2), (5, 3, 2, 2), (3, 2, 1, 3), (6, 2, 2, 1)]:
            lam = two_part(a, b, p, q)
            delta = cds(lam)
            for mu in partitions(sum(lam)):
                expected = dominates(delta, mu)
                self.assertEqual(all(conditions(a, b, p, q, mu).values()), expected, (a, b, p, q, mu))
                self.assertEqual(count_flow(a, b, p, q, mu) is not None, expected, (a, b, p, q, mu))

    def test_computes_delta_of_the_smallest_new_shape(self):
        self.assertEqual(cds([4, 4, 4, 1, 1]), [4, 4, 3, 2, 1])


if __name__ == "__main__":
    unittest.main()
