#!/usr/bin/env python3
"""Unit tests for experiments/gauss-group-function/verify_gauss_group.py."""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_gauss_group as vgg


def brute_force_subgroups(group: vgg.FiniteGroup) -> set[frozenset[int]]:
    """Independently enumerate every subgroup by scanning all subsets containing 0."""
    n = group.n
    mul = group.mul
    found: set[frozenset[int]] = set()
    for mask in range(1, 1 << n, 2):
        elems = [i for i in range(n) if (mask >> i) & 1]
        if n % len(elems) != 0:
            continue
        elem_set = set(elems)
        closed = True
        for a in elems:
            for b in elems:
                if mul[a][b] not in elem_set:
                    closed = False
                    break
            if not closed:
                break
        if closed:
            found.add(frozenset(elems))
    return found


class GaussGroupVerifierTest(unittest.TestCase):
    def test_subgroup_enumeration_matches_brute_force_subsets(self) -> None:
        small_groups = [
            vgg.cyclic_group(6),
            vgg.direct_product(vgg.cyclic_group(2), vgg.cyclic_group(2), "V_4"),
            vgg.dihedral_group(3),
            vgg.dihedral_group(4),
            vgg.quaternion_group(3),
            vgg.group_from_permutations([(1, 2, 0, 3), (1, 0, 3, 2)], 4, "A_4"),
        ]
        for group in small_groups:
            group.verify_axioms()
            self.assertEqual(
                group.all_subgroups(),
                brute_force_subgroups(group),
                msg=f"Subgroup lattice mismatch for {group.name}",
            )

    def test_abelian_aut_formula_matches_backtracking_and_known_orders(self) -> None:
        cases = [
            (vgg.cyclic_group(1), 1),
            (vgg.cyclic_group(8), 4),
            (vgg.direct_product(vgg.cyclic_group(2), vgg.cyclic_group(2), "V_4"), 6),
            (vgg.direct_product(vgg.cyclic_group(4), vgg.cyclic_group(2), "Z_4 x Z_2"), 8),
            (
                vgg.direct_product(
                    vgg.direct_product(vgg.cyclic_group(2), vgg.cyclic_group(2)),
                    vgg.cyclic_group(2),
                    "Z_2^3",
                ),
                168,
            ),
            (vgg.direct_product(vgg.cyclic_group(3), vgg.cyclic_group(3), "Z_3^2"), 48),
            (vgg.direct_product(vgg.cyclic_group(8), vgg.cyclic_group(2), "Z_8 x Z_2"), 16),
            (vgg.direct_product(vgg.cyclic_group(4), vgg.cyclic_group(4), "Z_4^2"), 96),
            (vgg.direct_product(vgg.cyclic_group(6), vgg.cyclic_group(2), "Z_6 x Z_2"), 12),
        ]
        for group, expected_aut in cases:
            self.assertEqual(group.abelian_aut_order(), expected_aut, msg=group.name)
            self.assertEqual(group.backtrack_aut_order(), expected_aut, msg=group.name)

    def test_isomorphism_and_non_isomorphism_pairs(self) -> None:
        s3_perm = vgg.group_from_permutations([(1, 2, 0), (1, 0, 2)], 3, "S_3")
        d6 = vgg.dihedral_group(3)
        self.assertTrue(vgg.are_isomorphic(s3_perm, d6))

        a4 = vgg.group_from_permutations([(1, 2, 0, 3), (1, 0, 3, 2)], 4, "A_4")
        v4_z3 = vgg.build_v4_rtimes_z3_power(1)
        self.assertTrue(vgg.are_isomorphic(a4, v4_z3))

        sl2_3 = vgg.matrix_group_mod(2, 3, [((1, 1), (0, 1)), ((0, 1), (2, 0))], "SL_2(3)")
        q8_z3 = vgg.build_q8_rtimes_z3_power(1)
        self.assertTrue(vgg.are_isomorphic(sl2_3, q8_z3))

        s3_x_d10 = vgg.direct_product(vgg.dihedral_group(3), vgg.dihedral_group(5))
        z15_v4 = vgg.build_z15_rtimes_v4_faithful()
        self.assertTrue(vgg.are_isomorphic(s3_x_d10, z15_v4))

        self.assertFalse(vgg.are_isomorphic(vgg.dihedral_group(4), vgg.quaternion_group(3)))
        z8_x_z2 = vgg.direct_product(vgg.cyclic_group(8), vgg.cyclic_group(2))
        m16 = vgg.modular_p_group(2, 4)
        self.assertFalse(vgg.are_isomorphic(z8_x_z2, m16))
        self.assertEqual(z8_x_z2.compute_gauss_value()[1], m16.compute_gauss_value()[1])

    def test_coprime_multiplicativity_and_non_coprime_failure(self) -> None:
        v4 = vgg.direct_product(vgg.cyclic_group(2), vgg.cyclic_group(2), "V_4")
        s3 = vgg.dihedral_group(3)
        z3 = vgg.cyclic_group(3)
        z5 = vgg.cyclic_group(5)
        d8 = vgg.dihedral_group(4)

        for left, right in [(v4, z3), (s3, z5), (d8, z3)]:
            _, f_left = left.compute_gauss_value()
            _, f_right = right.compute_gauss_value()
            _, f_prod = vgg.direct_product(left, right).compute_gauss_value()
            self.assertEqual(f_prod, f_left * f_right)

        _, f_z2 = vgg.cyclic_group(2).compute_gauss_value()
        _, f_v4 = v4.compute_gauss_value()
        self.assertEqual(f_z2, Fraction(1, 1))
        self.assertEqual(f_v4, Fraction(5, 2))
        self.assertNotEqual(f_v4, f_z2 * f_z2)

    def test_invalid_inputs_raise_value_error(self) -> None:
        with self.assertRaises(ValueError):
            vgg.FiniteGroup([[0, 1], [0, 2]], "out_of_range")

        non_associative = vgg.FiniteGroup(
            [
                [0, 1, 2],
                [1, 0, 2],
                [2, 1, 0],
            ],
            "non_associative",
        )
        with self.assertRaises(ValueError):
            non_associative.verify_axioms()

        with self.assertRaises(ValueError):
            vgg.dihedral_group(3).abelian_aut_order()

        with self.assertRaises(ValueError):
            vgg.z_group_closed_form(6, 4, 5)

        with self.assertRaises(ValueError):
            vgg.z_group_closed_form(15, 2, 11)

        self.assertEqual(vgg.z_group_closed_form(1, 7, 1), Fraction(1, 1))
        self.assertEqual(
            vgg.split_metacyclic_group(1, 7, 1).compute_gauss_value()[1],
            Fraction(1, 1),
        )

    def test_verify_all_complete_suite(self) -> None:
        summary = vgg.verify_all()

        expected_benchmarks = {
            "S_3": Fraction(2, 1),
            "Z_3 rtimes Z_4": Fraction(2, 1),
            "V_4": Fraction(5, 2),
            "Z_4 x Z_2": Fraction(11, 4),
            "D_8": Fraction(7, 2),
            "D_12": Fraction(9, 2),
            "A_4": Fraction(7, 2),
            "Q_8": Fraction(4, 1),
            "Q_8 x Z_2": Fraction(167, 8),
            "Z_9 rtimes Z_2": Fraction(5, 1),
            "Z_9 rtimes Z_4": Fraction(5, 1),
            "M_16": Fraction(23, 8),
            "M_32": Fraction(47, 16),
        }
        self.assertEqual(summary.benchmarks, expected_benchmarks)

        self.assertEqual(
            summary.p_group_census.counts,
            {8: 5, 16: 14, 27: 5, 32: 51},
        )
        self.assertEqual(
            summary.p_group_census.by_order[8].below_three,
            {"Z_8": Fraction(1, 1), "Z_4 x Z_2": Fraction(11, 4)},
        )
        self.assertEqual(
            summary.p_group_census.by_order[16].below_three,
            {
                "Z_16": Fraction(1, 1),
                "Z_8 x Z_2": Fraction(23, 8),
                "M_16": Fraction(23, 8),
            },
        )
        self.assertEqual(
            summary.p_group_census.by_order[27].below_three,
            {"Z_27": Fraction(1, 1)},
        )
        self.assertEqual(
            summary.p_group_census.by_order[27].min_noncyclic,
            Fraction(43, 9),
        )
        self.assertGreaterEqual(
            summary.p_group_census.by_order[27].min_noncyclic,
            Fraction(37, 9),
        )
        self.assertEqual(
            summary.p_group_census.by_order[32].below_three,
            {
                "Z_32": Fraction(1, 1),
                "Z_16 x Z_2": Fraction(47, 16),
                "M_32": Fraction(47, 16),
            },
        )

        z_map = dict(summary.z_groups)
        self.assertGreaterEqual(len(z_map), 18)
        self.assertEqual(z_map[(3, 2, 2)], Fraction(2, 1))
        self.assertEqual(z_map[(5, 4, 2)], Fraction(3, 1))
        self.assertEqual(z_map[(7, 3, 2)], Fraction(3, 1))
        self.assertEqual(z_map[(7, 6, 3)], Fraction(4, 1))
        self.assertEqual(z_map[(11, 5, 4)], Fraction(3, 1))
        self.assertEqual(z_map[(35, 4, 27)], Fraction(12, 1))
        for value in z_map.values():
            self.assertFalse(Fraction(2, 1) < value < Fraction(3, 1))
            self.assertFalse(Fraction(3, 1) < value < Fraction(4, 1))

        self.assertEqual(
            summary.families.boundary,
            {
                "V_4 rtimes Z_3": Fraction(7, 2),
                "V_4 rtimes Z_9": Fraction(7, 2),
                "Q_8 rtimes Z_3": Fraction(3, 1),
                "Q_8 rtimes Z_9": Fraction(3, 1),
            },
        )
        self.assertEqual(
            summary.families.structural,
            {
                "S_4": Fraction(6, 1),
                "GL_2(3)": Fraction(29, 4),
                "A_5": Fraction(17, 2),
                "SL_2(5)": Fraction(7, 1),
            },
        )
        self.assertGreaterEqual(len(summary.families.monotonicity), 10)
        for label, (f_semi, f_actor) in summary.families.monotonicity.items():
            self.assertGreaterEqual(f_semi, f_actor, msg=label)


if __name__ == "__main__":
    unittest.main()
