"""Unit tests for verify_flat_coeulerian.py."""

import unittest

from verify_flat_coeulerian import (
    complete_graph,
    folded_cube,
    gf2_rank,
    has_two_vertex_disjoint_triangles,
    hypercube,
    is_co_eulerian,
    is_flat_coeulerian,
    local_block_count,
    majid_graph_h_twelve,
    verify_all,
    verify_bowtie_triple_subset_bound,
    verify_disjoint_triangles_obstruction,
    verify_f2_five_orthonormal_obstruction,
    verify_small_local_components,
)


class TestFlatCoEulerianVerifier(unittest.TestCase):
    def test_verify_all_passes(self) -> None:
        summary = verify_all()
        self.assertEqual(summary["positive_flat_count"], 11)
        self.assertEqual(summary["negative_odd_controls"], 3)
        self.assertEqual(summary["f2_five_bases"], 6)
        self.assertEqual(summary["f2_five_nonstd"], 5)
        self.assertEqual(summary["f2_five_max_edge_sum"], 31)
        self.assertEqual(summary["bowtie_max_valid_w3"], 4)

    def test_known_graph_invariants(self) -> None:
        h12 = majid_graph_h_twelve()
        self.assertTrue(is_flat_coeulerian(h12))
        self.assertEqual(gf2_rank(h12), 6)
        self.assertEqual(local_block_count(h12, 0), 2)

        q4 = hypercube(4)
        self.assertTrue(is_flat_coeulerian(q4))
        self.assertEqual(gf2_rank(q4), 8)
        self.assertEqual(local_block_count(q4, 0), 4)

        # Odd complete graphs are not co-Eulerian; even complete graphs are flat co-Eulerian.
        self.assertFalse(is_co_eulerian(complete_graph(5)))
        self.assertTrue(is_flat_coeulerian(complete_graph(6)))

        # Folded cube FQ_4 = K_{4,4} has equal neighborhoods and fails flatness.
        fq4 = folded_cube(4)
        self.assertTrue(is_co_eulerian(fq4))
        self.assertFalse(is_flat_coeulerian(fq4))

    def test_obstruction_helpers_individually(self) -> None:
        comps = verify_small_local_components()
        self.assertEqual(comps["nonbipartite_3"], {(2, 2, 2): 1})
        self.assertEqual(comps["nonbipartite_5"], {(2, 2, 2, 2, 4): 15, (4, 4, 4, 4, 4): 1})
        self.assertEqual(comps["bipartite_three_by_three"], {(2, 2, 2): 6})

        self.assertEqual(verify_f2_five_orthonormal_obstruction(), (6, 5, 31))
        self.assertEqual(verify_bowtie_triple_subset_bound(), 4)
        verify_disjoint_triangles_obstruction()

        # Positive sanity check for disjoint-triangle detector.
        two_disjoint = [
            frozenset((0, 1)),
            frozenset((1, 2)),
            frozenset((0, 2)),
            frozenset((3, 4)),
            frozenset((4, 5)),
            frozenset((3, 5)),
        ]
        self.assertTrue(has_two_vertex_disjoint_triangles(6, two_disjoint))


if __name__ == "__main__":
    unittest.main()
