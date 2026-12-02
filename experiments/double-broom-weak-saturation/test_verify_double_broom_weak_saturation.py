#!/usr/bin/env python3
"""Unit tests for verify_double_broom_weak_saturation.py."""

from __future__ import annotations

from collections import UserDict
from dataclasses import replace
import pathlib
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_double_broom_weak_saturation as vdb


class BrokenOrderInt(int):
    """Int subclass with hostile comparison methods to test strict type checks."""

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")


class TypeErrorList(list):
    """List subclass whose iteration raises TypeError."""

    def __iter__(self):
        raise TypeError("iteration refused")


class NotImplementedList(list):
    """List subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration unimplemented")


class SubclassTuple(tuple):
    """Tuple subclass to verify exact tuple enforcement."""


class DoubleBroomClassificationBehaviorTest(unittest.TestCase):
    def test_structure_and_classification_across_all_regimes(self) -> None:
        minimal = vdb.DoubleBroom(1, 2, 2)
        self.assertEqual(minimal.num_vertices, 6)
        self.assertEqual(minimal.num_edges, 5)
        self.assertTrue(minimal.is_minimum_weakly_saturated_asymptotic())
        self.assertEqual(minimal.classification_regime(), "single_leaf_even_counterexample")

        cases = (
            (vdb.DoubleBroom(1, 1, 2), True, "single_leaf_even_counterexample"),
            (vdb.DoubleBroom(3, 1, 4), True, "single_leaf_even_counterexample"),
            (vdb.DoubleBroom(1, 4, 3), True, "single_leaf_odd_broom"),
            (vdb.DoubleBroom(2, 3, 3), True, "odd_backbone_percolating"),
            (vdb.DoubleBroom(4, 2, 5), True, "odd_backbone_percolating"),
            (vdb.DoubleBroom(1, 5, 1), True, "double_star_percolating"),
            (vdb.DoubleBroom(2, 4, 1), True, "double_star_percolating"),
            (vdb.DoubleBroom(5, 2, 1), True, "double_star_percolating"),
            (vdb.DoubleBroom(2, 2, 2), False, "even_backbone_barrier"),
            (vdb.DoubleBroom(3, 2, 4), False, "even_backbone_barrier"),
            (vdb.DoubleBroom(3, 3, 1), False, "double_star_barrier"),
            (vdb.DoubleBroom(5, 3, 1), False, "double_star_barrier"),
        )
        for broom, expected_min_wsat, expected_regime in cases:
            self.assertEqual(broom.is_minimum_weakly_saturated_asymptotic(), expected_min_wsat)
            self.assertEqual(broom.classification_regime(), expected_regime)
            self.assertEqual(len(broom.edges), broom.num_edges)
            self.assertEqual(len(set(broom.edges)), broom.num_edges)

    def test_minimal_counterexample_percolates_from_any_removed_edge(self) -> None:
        broom = vdb.DoubleBroom(1, 2, 2)
        for removed_edge in broom.edges:
            for extra_q in (0, 1, 2, 3):
                witness = vdb.build_single_leaf_broom_witness(
                    right_leaves=2,
                    backbone_length=2,
                    extra_vertices=extra_q,
                    removed_edge=removed_edge,
                )
                self.assertEqual(len(witness.initial_edges), broom.num_edges - 1)
                self.assertNotIn(removed_edge, witness.initial_edges)
                replayed = vdb.verify_percolation_witness(witness)
                total_v = broom.num_vertices + extra_q
                expected_steps = total_v * (total_v - 1) // 2 - (broom.num_edges - 1)
                self.assertEqual(replayed, expected_steps)

    def test_mirrored_and_raw_pair_witness_replay(self) -> None:
        mirrored_cases = (
            (vdb.DoubleBroom(3, 1, 2), 0, (0, 3)),
            (vdb.DoubleBroom(3, 1, 2), 1, (2, 6)),
            (vdb.DoubleBroom(4, 2, 3), 1, (1, 2)),
            (vdb.DoubleBroom(4, 2, 1), 1, (0, 1)),
        )
        for broom, extra_q, removed in mirrored_cases:
            witness = vdb.build_percolation_witness(broom, extra_q, removed_edge=removed)
            self.assertEqual(witness.broom, broom)
            self.assertNotIn(removed, witness.initial_edges)
            replayed = vdb.verify_percolation_witness(witness)
            total_v = broom.num_vertices + extra_q
            self.assertEqual(replayed, total_v * (total_v - 1) // 2 - (broom.num_edges - 1))

            # Replay via the raw (new_edge, embedding) sequence interface with reversed edges.
            raw_steps = [
                ((step.new_edge[1], step.new_edge[0]), list(step.embedding))
                for step in witness.steps
            ]
            raw_replayed = vdb.verify_percolation_sequence(
                broom, total_v, list(witness.initial_edges), raw_steps
            )
            self.assertEqual(raw_replayed, replayed)

    def test_impossibility_barriers_and_positive_contrasts(self) -> None:
        self.assertEqual(vdb.verify_even_backbone_barrier_instance(2, 2, 1), 6)
        self.assertEqual(vdb.verify_even_backbone_barrier_instance(2, 3, 2), 9)
        self.assertEqual(vdb.verify_k_eo_has_no_infectable_edge(vdb.DoubleBroom(2, 2, 2), 0), 11)
        self.assertEqual(vdb.verify_k_eo_has_no_infectable_edge(vdb.DoubleBroom(2, 3, 2), 0), 16)

        self.assertEqual(vdb.verify_double_star_degree_barrier_instance(3, 3, 0), 15)
        self.assertEqual(vdb.verify_double_star_barrier_bruteforce(3, 3, 0), 15)

        # Positive contrasts prove the exhaustive copy detector finds real escape copies.
        even_escape = vdb.DoubleBroom(1, 2, 2)
        k_eo_edges = vdb.build_complete_bipartite_edges(even_escape.num_vertices, (0, 2))
        even_copy = vdb.find_double_broom_copy_using_edge(
            even_escape, even_escape.num_vertices, k_eo_edges, (1, 3)
        )
        self.assertIsNotNone(even_copy)
        self.assertEqual(len(even_copy), even_escape.num_vertices)  # type: ignore[arg-type]

        ds_escape = vdb.DoubleBroom(2, 3, 1)
        g_star_edges = vdb.build_double_star_barrier_edges(ds_escape.num_vertices)
        ds_copy = vdb.find_double_broom_copy_using_edge(
            ds_escape, ds_escape.num_vertices, g_star_edges, (2, 3)
        )
        self.assertIsNotNone(ds_copy)
        self.assertEqual(len(ds_copy), ds_escape.num_vertices)  # type: ignore[arg-type]

    def test_fgj_theorem_20_discrepancy_witness_n16(self) -> None:
        fgj = vdb.verify_fgj_theorem_20_discrepancy()
        self.assertEqual(fgj.broom, vdb.DoubleBroom(1, 2, 4))
        self.assertEqual(fgj.extra_vertices, 8)
        self.assertEqual(fgj.host_vertices, 16)
        self.assertEqual(fgj.initial_edge_count, 6)
        self.assertEqual(fgj.steps_replayed, 114)

        witness = vdb.build_single_leaf_broom_witness(
            right_leaves=2, backbone_length=4, extra_vertices=8
        )
        self.assertEqual(len(witness.initial_edges), 6)
        self.assertEqual(vdb.verify_percolation_witness(witness), 114)

    def test_full_verification_suite_and_require_condition_under_optimize(self) -> None:
        with self.assertRaises(vdb.VerificationFailure):
            vdb._require_condition(False, "tampered invariant")

        report = vdb.run_all_verifications()
        validated = vdb._validate_full_verification_report(report)
        self.assertIs(validated, report)
        validated_cli = vdb._validate_default_cli_report(report)
        self.assertIs(validated_cli, report)

        ce = report.counterexample_sweep
        self.assertEqual(ce.minimal_counterexample, vdb.DoubleBroom(1, 2, 2))
        self.assertEqual(ce.minimal_counterexample_qs, (0, 1, 2, 3))
        self.assertEqual(ce.minimal_counterexample_steps, (11, 17, 24, 32))
        self.assertEqual(ce.even_counterexample_instances, 72)
        self.assertEqual(ce.total_single_leaf_instances, 120)
        self.assertEqual(ce.total_steps_replayed, 6070)

        fgj = report.fgj_discrepancy
        self.assertEqual(fgj.broom, vdb.DoubleBroom(1, 2, 4))
        self.assertEqual(fgj.extra_vertices, 8)
        self.assertEqual(fgj.host_vertices, 16)
        self.assertEqual(fgj.initial_edge_count, 6)
        self.assertEqual(fgj.steps_replayed, 114)

        self.assertEqual(report.odd_backbone_sweep.instances_verified, 60)
        self.assertEqual(report.odd_backbone_sweep.backbone_lengths, (3, 5, 7))
        self.assertEqual(report.odd_backbone_sweep.q_values, (1, 2))
        self.assertEqual(report.odd_backbone_sweep.total_steps_replayed, 5390)

        self.assertEqual(report.double_star_sweep.instances_verified, 33)
        self.assertEqual(report.double_star_sweep.n_values, (1, 2))
        self.assertEqual(report.double_star_sweep.q_values, (1, 2, 3))
        self.assertEqual(report.double_star_sweep.total_steps_replayed, 1130)

        bar = report.impossibility_barriers
        self.assertEqual(bar.even_algebraic_instances, 75)
        self.assertEqual(bar.even_cuts_checked, 1050)
        self.assertEqual(bar.even_bruteforce_missing_edges_checked, 87)
        self.assertTrue(bar.even_contrast_copy_found)
        self.assertEqual(bar.double_star_degree_instances, 30)
        self.assertEqual(bar.double_star_missing_edges_checked, 1405)
        self.assertEqual(bar.double_star_bruteforce_missing_edges_checked, 57)
        self.assertTrue(bar.double_star_contrast_copy_found)


class PercolationTamperingDetectionTest(unittest.TestCase):
    def setUp(self) -> None:
        self.witness = vdb.build_single_leaf_broom_witness(
            right_leaves=2, backbone_length=2, extra_vertices=0
        )
        self.broom = self.witness.broom
        self.num_vertices = self.broom.num_vertices

    def test_rejects_wrong_initial_edge_count(self) -> None:
        # Starting from full H (|E(H)| edges instead of |E(H)| - 1) must fail.
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom,
                self.num_vertices,
                self.broom.edges,
                self.witness.steps[1:],
            )

        # Starting from |E(H)| - 2 edges must fail.
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom,
                self.num_vertices,
                self.witness.initial_edges[:-1],
                self.witness.steps,
            )

    def test_rejects_duplicate_step_edge_missing_prereq_unused_edge_and_incomplete_end(self) -> None:
        # Adding an already-present edge fails.
        existing_edge = self.witness.initial_edges[0]
        bad_dup_step = vdb.PercolationStep(
            new_edge=existing_edge, embedding=self.witness.steps[0].embedding
        )
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom,
                self.num_vertices,
                self.witness.initial_edges,
                (bad_dup_step,) + self.witness.steps,
            )

        # Embedding that does not use new_edge fails.
        # After step 0 restores H, step 1 adds a chord; pass identity embedding (all edges in G).
        bad_unused = vdb.PercolationStep(
            new_edge=self.witness.steps[1].new_edge,
            embedding=tuple(range(self.num_vertices)),
        )
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom,
                self.num_vertices,
                self.witness.initial_edges,
                (self.witness.steps[0], bad_unused) + self.witness.steps[2:],
            )

        # Missing prerequisite edge: omit step 0 so step 1 runs before H is restored.
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom,
                self.num_vertices,
                self.witness.initial_edges,
                self.witness.steps[1:] + (self.witness.steps[0],),
            )

        # Truncated sequence stopping one edge short of K_N fails.
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom,
                self.num_vertices,
                self.witness.initial_edges,
                self.witness.steps[:-1],
            )

        # Empty sequence fails.
        with self.assertRaises(vdb.VerificationFailure):
            vdb.verify_percolation_sequence(
                self.broom, self.num_vertices, self.witness.initial_edges, ()
            )


class AdversarialBoundaryValidationTest(unittest.TestCase):
    def test_rejects_bool_int_subclass_float_and_invalid_domains(self) -> None:
        evil = BrokenOrderInt(2)
        for bad_int in (True, False, evil, 2.0, "2", None):
            with self.assertRaises(ValueError):
                vdb.require_strict_int(bad_int, "val")
            with self.assertRaises(ValueError):
                vdb.DoubleBroom(bad_int, 2, 2)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.DoubleBroom(1, bad_int, 2)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.DoubleBroom(1, 2, bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.build_single_leaf_broom_witness(bad_int, 2, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.build_odd_backbone_witness(2, 2, 3, bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.build_double_star_witness(1, 2, bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.verify_even_backbone_barrier_instance(2, 2, bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.verify_double_star_degree_barrier_instance(3, 3, bad_int)  # type: ignore[arg-type]

        # Non-positive / out-of-domain parameter rejections.
        with self.assertRaises(ValueError):
            vdb.DoubleBroom(0, 2, 2)
        with self.assertRaises(ValueError):
            vdb.DoubleBroom(1, -1, 2)
        with self.assertRaises(ValueError):
            vdb.DoubleBroom(1, 2, 0)
        with self.assertRaises(ValueError):
            vdb.build_single_leaf_broom_witness(2, 1, 0)
        with self.assertRaises(ValueError):
            vdb.build_single_leaf_broom_witness(2, 2, -1)
        with self.assertRaises(ValueError):
            vdb.build_odd_backbone_witness(1, 2, 3, 1)
        with self.assertRaises(ValueError):
            vdb.build_odd_backbone_witness(3, 2, 3, 1)
        with self.assertRaises(ValueError):
            vdb.build_odd_backbone_witness(2, 2, 4, 1)
        with self.assertRaises(ValueError):
            vdb.build_odd_backbone_witness(2, 2, 3, 0)
        with self.assertRaises(ValueError):
            vdb.build_double_star_witness(3, 3, 1)
        with self.assertRaises(ValueError):
            vdb.build_double_star_witness(2, 1, 1)
        with self.assertRaises(ValueError):
            vdb.build_double_star_witness(2, 2, 0)
        with self.assertRaises(ValueError):
            vdb.build_percolation_witness(vdb.DoubleBroom(2, 2, 2), 1)
        with self.assertRaises(ValueError):
            vdb.build_percolation_witness(vdb.DoubleBroom(3, 3, 1), 1)
        with self.assertRaises(ValueError):
            vdb.build_single_leaf_broom_witness(2, 2, 0, removed_edge=(0, 2))
        with self.assertRaises(ValueError):
            vdb.build_percolation_witness(vdb.DoubleBroom(2, 1, 2), 0, removed_edge=(0, 2))
        with self.assertRaises(ValueError):
            vdb.verify_even_backbone_barrier_instance(1, 2, 1)
        with self.assertRaises(ValueError):
            vdb.verify_k_eo_has_no_infectable_edge(vdb.DoubleBroom(2, 2, 3), 0)
        with self.assertRaises(ValueError):
            vdb.verify_double_star_degree_barrier_instance(2, 3, 0)
        with self.assertRaises(ValueError):
            vdb.verify_double_star_barrier_bruteforce(2, 3, 0)

    def test_rejects_mappings_sets_strings_duplicates_and_bad_containers(self) -> None:
        bad_containers = (
            "01",
            b"01",
            bytearray(b"01"),
            memoryview(b"01"),
            {0: 1, 1: 2},
            UserDict({0: 1, 1: 2}),
            {0, 1},
            frozenset((0, 1)),
            TypeErrorList([0, 1]),
            NotImplementedList([0, 1]),
            42,
            None,
        )
        broom = vdb.DoubleBroom(1, 2, 2)
        for bad in bad_containers:
            with self.assertRaises(ValueError):
                vdb.require_strict_sequence(bad, "seq")
            with self.assertRaises(ValueError):
                vdb.require_canonical_edge(bad, 6, "edge")
            with self.assertRaises(ValueError):
                vdb.require_edge_sequence(bad, 6, "edges")
            with self.assertRaises(ValueError):
                vdb.require_injective_embedding(bad, 6, 6, "emb")
            with self.assertRaises(ValueError):
                vdb.build_complete_bipartite_edges(6, bad)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vdb.verify_percolation_sequence(broom, 6, bad, ())

        # Duplicate edges (including reversed orientation), self-loops, duplicate vertices, out of bounds.
        with self.assertRaises(ValueError):
            vdb.require_edge_sequence(((0, 1), (1, 0)), 6, "edges")
        with self.assertRaises(ValueError):
            vdb.require_canonical_edge((2, 2), 6, "edge")
        with self.assertRaises(ValueError):
            vdb.require_canonical_edge((0, 6), 6, "edge")
        with self.assertRaises(ValueError):
            vdb.require_canonical_edge((-1, 2), 6, "edge")
        with self.assertRaises(ValueError):
            vdb.require_injective_embedding((0, 1, 2, 3, 4, 4), 6, 6, "emb")
        with self.assertRaises(ValueError):
            vdb.require_injective_embedding((0, 1, 2, 3, 4, 6), 6, 6, "emb")
        with self.assertRaises(ValueError):
            vdb.build_complete_bipartite_edges(6, (0, 0))
        with self.assertRaises(ValueError):
            vdb.find_double_broom_copy_using_edge(broom, 6, ((0, 1),), (0, 1))

        # Eager validation without short-circuiting: must point to the bad element, not length.
        with self.assertRaisesRegex(ValueError, r"seq\[3\].*exact int") as ctx_bool:
            vdb.require_int_tuple((0, 1, 2, True), "seq", expected_length=2)
        self.assertNotIn("length", str(ctx_bool.exception))
        with self.assertRaisesRegex(ValueError, r"seq\[3\].*exact int") as ctx_sub:
            vdb.require_int_tuple((0, 1, 2, BrokenOrderInt(3)), "seq", expected_length=2)
        self.assertNotIn("length", str(ctx_sub.exception))

        witness = vdb.build_single_leaf_broom_witness(2, 2, 0)
        # Trailing malformed step must fail with ValueError on the bad element before step-0 logic runs.
        bad_logic_step = vdb.PercolationStep(
            new_edge=witness.initial_edges[0], embedding=witness.steps[0].embedding
        )
        with self.assertRaisesRegex(ValueError, r"steps\[1\]\[1\]\[5\].*exact int"):
            vdb.verify_percolation_sequence(
                broom,
                6,
                witness.initial_edges,
                (bad_logic_step, ((0, 2), (0, 1, 2, 3, 4, BrokenOrderInt(5)))),
            )

        # Reject tuple subclass inside PercolationWitness.initial_edges.
        with self.assertRaises(ValueError):
            vdb.PercolationWitness(
                broom=broom,
                extra_vertices=0,
                initial_edges=(SubclassTuple(witness.initial_edges[0]),) + witness.initial_edges[1:],
                steps=witness.steps,
            )

    def test_rejects_toctou_broom_mutation_and_method_shadowing(self) -> None:
        # _require_double_broom must always return a brand-new DoubleBroom snapshot.
        raw_broom = vdb.DoubleBroom(3, 3, 1)
        snapshot = vdb._require_double_broom(raw_broom, "broom")
        self.assertEqual(snapshot, raw_broom)
        self.assertIsNot(snapshot, raw_broom)

        class MutatingIterable:
            """Iterable that mutates a DoubleBroom's __dict__ mid-iteration."""

            def __init__(self, items, target_broom: vdb.DoubleBroom, new_n: int, new_m: int, new_ell: int):
                self._items = tuple(items)
                self._target = target_broom
                self._new_n = new_n
                self._new_m = new_m
                self._new_ell = new_ell

            def __iter__(self):
                for idx, item in enumerate(self._items):
                    if idx == 0:
                        object.__setattr__(self._target, "left_leaves", self._new_n)
                        object.__setattr__(self._target, "right_leaves", self._new_m)
                        object.__setattr__(self._target, "backbone_length", self._new_ell)
                    yield item

        # TOCTOU attack on verify_percolation_sequence:
        # Pass B(3, 3, 1) (impossible barrier double star), mutate it to B(2, 4, 1) or B(1, 5, 1)
        # mid-iteration of initial_edges (same |V|=8, |E|=7), then mutate it back during steps.
        for fake_n, fake_m in ((2, 4), (1, 5)):
            fake_witness = vdb.build_double_star_witness(fake_n, fake_m, extra_vertices=1)
            victim = vdb.DoubleBroom(3, 3, 1)
            evil_initial = MutatingIterable(
                fake_witness.initial_edges, victim, fake_n, fake_m, 1
            )
            evil_steps = MutatingIterable(
                fake_witness.steps, victim, 3, 3, 1
            )
            with self.assertRaises(vdb.VerificationFailure):
                vdb.verify_percolation_sequence(
                    victim,
                    victim.num_vertices + 1,
                    evil_initial,
                    evil_steps,
                )
            # Confirm the attack actually attempted the swap during iteration.
            self.assertEqual(victim, vdb.DoubleBroom(3, 3, 1))

            # Also test mutation happening only inside steps iterable.
            victim_steps_only = vdb.DoubleBroom(3, 3, 1)
            evil_steps_only = MutatingIterable(
                fake_witness.steps, victim_steps_only, fake_n, fake_m, 1
            )
            with self.assertRaises(vdb.VerificationFailure):
                vdb.verify_percolation_sequence(
                    victim_steps_only,
                    victim_steps_only.num_vertices + 1,
                    fake_witness.initial_edges,
                    evil_steps_only,
                )

        # TOCTOU attack on find_double_broom_copy_using_edge:
        # G* = K_{2, 6} + {0, 1} on 8 vertices has NO new-edge copy of B(3, 3, 1) on (2, 3),
        # whereas it DOES have a new-edge copy of B(2, 4, 1) and B(1, 5, 1) on (2, 3).
        g_star_8 = vdb.build_double_star_barrier_edges(8)
        for fake_n, fake_m in ((2, 4), (1, 5)):
            self.assertIsNotNone(
                vdb.find_double_broom_copy_using_edge(
                    vdb.DoubleBroom(fake_n, fake_m, 1), 8, g_star_8, (2, 3)
                )
            )
            victim = vdb.DoubleBroom(3, 3, 1)
            evil_graph = MutatingIterable(g_star_8, victim, fake_n, fake_m, 1)
            found = vdb.find_double_broom_copy_using_edge(victim, 8, evil_graph, (2, 3))
            self.assertIsNone(found)
            # Confirm the malicious iterable mutated the caller's object while the verifier ignored it.
            self.assertEqual(victim, vdb.DoubleBroom(fake_n, fake_m, 1))

        # Instance-level method shadowing on barrier DoubleBroom must be ignored by builders.
        for barrier_broom in (vdb.DoubleBroom(3, 3, 1), vdb.DoubleBroom(2, 2, 2)):
            object.__setattr__(
                barrier_broom, "is_minimum_weakly_saturated_asymptotic", lambda: True
            )
            object.__setattr__(
                barrier_broom,
                "classification_regime",
                lambda: "single_leaf_even_counterexample",
            )
            with self.assertRaises(ValueError):
                vdb.build_percolation_witness(barrier_broom, 1)

    def test_rejects_impossible_report_ratios_and_partial_cli_reports(self) -> None:
        valid_report = vdb.run_all_verifications()

        # Impossible step/instance ratios must be rejected by dataclass __post_init__.
        with self.assertRaises(ValueError):
            replace(
                valid_report.counterexample_sweep,
                total_single_leaf_instances=1_000_000,
                total_steps_replayed=84,
            )
        with self.assertRaises(ValueError):
            replace(
                valid_report.counterexample_sweep,
                even_counterexample_instances=4,
                total_single_leaf_instances=10,
                total_steps_replayed=100,  # needs >= 84 + 7 * 6 = 126
            )
        with self.assertRaises(ValueError):
            vdb.OddBackboneSweepResult(
                instances_verified=1,
                backbone_lengths=(3,),
                q_values=(1,),
                total_steps_replayed=1,
            )
        with self.assertRaises(ValueError):
            vdb.OddBackboneSweepResult(
                instances_verified=1,
                backbone_lengths=(3,),
                q_values=(1,),
                total_steps_replayed=29,  # min is 30
            )
        with self.assertRaises(ValueError):
            vdb.DoubleStarSweepResult(
                instances_verified=1,
                n_values=(1,),
                q_values=(1,),
                total_steps_replayed=1,
            )
        with self.assertRaises(ValueError):
            vdb.DoubleStarSweepResult(
                instances_verified=1,
                n_values=(1,),
                q_values=(1,),
                total_steps_replayed=7,  # min is 8
            )
        with self.assertRaises(ValueError):
            replace(
                valid_report.impossibility_barriers,
                even_algebraic_instances=1,
                even_cuts_checked=6,
            )
        with self.assertRaises(ValueError):
            replace(
                valid_report.impossibility_barriers,
                double_star_degree_instances=2,
                double_star_missing_edges_checked=30,
            )
        with self.assertRaises(ValueError):
            replace(
                valid_report.impossibility_barriers,
                double_star_bruteforce_missing_edges_checked=56,
            )

        # FgjDiscrepancyResult field tamperings.
        with self.assertRaises(ValueError):
            replace(valid_report.fgj_discrepancy, broom=vdb.DoubleBroom(1, 2, 2))
        with self.assertRaises(ValueError):
            replace(valid_report.fgj_discrepancy, extra_vertices=7)
        with self.assertRaises(ValueError):
            replace(valid_report.fgj_discrepancy, host_vertices=15)
        with self.assertRaises(ValueError):
            replace(valid_report.fgj_discrepancy, initial_edge_count=7)
        with self.assertRaises(ValueError):
            replace(valid_report.fgj_discrepancy, steps_replayed=113)

        # Tight generic lower bounds: odd single-leaf >= 11 steps (84+11=95),
        # enumerated even brooms B(2,2,2)+B(2,3,2) >= 6+7=13 cuts,
        # enumerated double-star (3,3,0)+(3,3,1) >= 15+21=36 missing edges.
        with self.assertRaises(ValueError):
            vdb.CounterexampleSweepResult(
                minimal_counterexample=vdb.DoubleBroom(1, 2, 2),
                minimal_counterexample_qs=(0, 1, 2, 3),
                minimal_counterexample_steps=(11, 17, 24, 32),
                even_counterexample_instances=4,
                total_single_leaf_instances=5,
                total_steps_replayed=91,
            )
        with self.assertRaises(ValueError):
            vdb.ImpossibilityBarrierResult(
                even_algebraic_instances=2,
                even_cuts_checked=12,
                even_bruteforce_instances=((2, 2, 2, 0), (2, 3, 2, 0)),
                even_bruteforce_missing_edges_checked=27,
                even_contrast_copy_found=True,
                double_star_degree_instances=1,
                double_star_missing_edges_checked=15,
                double_star_bruteforce_instances=((3, 3, 0),),
                double_star_bruteforce_missing_edges_checked=15,
                double_star_contrast_copy_found=True,
            )
        with self.assertRaises(ValueError):
            vdb.ImpossibilityBarrierResult(
                even_algebraic_instances=2,
                even_cuts_checked=13,
                even_bruteforce_instances=((2, 2, 2, 0), (2, 3, 2, 0)),
                even_bruteforce_missing_edges_checked=27,
                even_contrast_copy_found=True,
                double_star_degree_instances=2,
                double_star_missing_edges_checked=30,
                double_star_bruteforce_instances=((3, 3, 0), (3, 3, 1)),
                double_star_bruteforce_missing_edges_checked=36,
                double_star_contrast_copy_found=True,
            )

        # Valid-but-shrunken sub-reports pass _validate_full_verification_report
        # but MUST be rejected by _validate_default_cli_report and main().
        shrunken_ce = vdb.CounterexampleSweepResult(
            minimal_counterexample=vdb.DoubleBroom(1, 2, 2),
            minimal_counterexample_qs=(0, 1, 2, 3),
            minimal_counterexample_steps=(11, 17, 24, 32),
            even_counterexample_instances=4,
            total_single_leaf_instances=4,
            total_steps_replayed=84,
        )
        shrunken_odd = vdb.OddBackboneSweepResult(
            instances_verified=1,
            backbone_lengths=(3,),
            q_values=(1,),
            total_steps_replayed=30,
        )
        shrunken_ds = vdb.DoubleStarSweepResult(
            instances_verified=1,
            n_values=(1,),
            q_values=(1,),
            total_steps_replayed=8,
        )
        shrunken_bar = vdb.ImpossibilityBarrierResult(
            even_algebraic_instances=2,
            even_cuts_checked=13,
            even_bruteforce_instances=((2, 2, 2, 0), (2, 3, 2, 0)),
            even_bruteforce_missing_edges_checked=27,
            even_contrast_copy_found=True,
            double_star_degree_instances=1,
            double_star_missing_edges_checked=15,
            double_star_bruteforce_instances=((3, 3, 0),),
            double_star_bruteforce_missing_edges_checked=15,
            double_star_contrast_copy_found=True,
        )

        partial_reports = (
            replace(valid_report, counterexample_sweep=shrunken_ce),
            replace(valid_report, odd_backbone_sweep=shrunken_odd),
            replace(valid_report, double_star_sweep=shrunken_ds),
            replace(valid_report, impossibility_barriers=shrunken_bar),
        )
        for partial in partial_reports:
            self.assertIs(vdb._validate_full_verification_report(partial), partial)
            with self.assertRaises(ValueError):
                vdb._validate_default_cli_report(partial)
            with patch.object(vdb, "run_all_verifications", return_value=partial):
                with self.assertRaises(ValueError):
                    vdb.main()

    def test_rejects_forged_dataclasses_and_shadowed_post_init(self) -> None:
        valid_report = vdb.run_all_verifications()

        # Tampered sub-reports via dataclasses.replace.
        with self.assertRaises(ValueError):
            replace(valid_report.counterexample_sweep, minimal_counterexample=vdb.DoubleBroom(1, 3, 2))
        with self.assertRaises(ValueError):
            replace(valid_report.counterexample_sweep, minimal_counterexample_steps=(11, 17, 24, 99))
        with self.assertRaises(ValueError):
            replace(valid_report.counterexample_sweep, even_counterexample_instances=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            replace(valid_report.odd_backbone_sweep, backbone_lengths=(2, 3))
        with self.assertRaises(ValueError):
            replace(valid_report.odd_backbone_sweep, q_values=(0, 1))
        with self.assertRaises(ValueError):
            replace(valid_report.double_star_sweep, n_values=(1, 3))
        with self.assertRaises(ValueError):
            replace(valid_report.impossibility_barriers, even_contrast_copy_found=False)
        with self.assertRaises(ValueError):
            replace(valid_report.impossibility_barriers, even_contrast_copy_found=1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            replace(valid_report.impossibility_barriers, double_star_contrast_copy_found=False)
        with self.assertRaises(ValueError):
            replace(valid_report.impossibility_barriers, even_bruteforce_missing_edges_checked=86)
        with self.assertRaises(ValueError):
            replace(valid_report.impossibility_barriers, even_cuts_checked=100)

        # Forge CounterexampleSweepResult bypassing __post_init__ AND shadow __post_init__.
        forged_ce = object.__new__(vdb.CounterexampleSweepResult)
        for field_name in valid_report.counterexample_sweep.__dataclass_fields__:
            object.__setattr__(
                forged_ce,
                field_name,
                getattr(valid_report.counterexample_sweep, field_name),
            )
        object.__setattr__(forged_ce, "even_counterexample_instances", True)
        object.__setattr__(forged_ce, "__post_init__", lambda: None)

        forged_report = object.__new__(vdb.FullVerificationReport)
        object.__setattr__(forged_report, "counterexample_sweep", forged_ce)
        object.__setattr__(forged_report, "fgj_discrepancy", valid_report.fgj_discrepancy)
        object.__setattr__(forged_report, "odd_backbone_sweep", valid_report.odd_backbone_sweep)
        object.__setattr__(forged_report, "double_star_sweep", valid_report.double_star_sweep)
        object.__setattr__(forged_report, "impossibility_barriers", valid_report.impossibility_barriers)
        object.__setattr__(forged_report, "__post_init__", lambda: None)

        with self.assertRaises(ValueError):
            vdb._validate_full_verification_report(forged_report)
        with self.assertRaises(ValueError):
            vdb._validate_default_cli_report(forged_report)

        # Forge FgjDiscrepancyResult bypassing __post_init__ AND shadow __post_init__.
        forged_fgj = object.__new__(vdb.FgjDiscrepancyResult)
        for field_name in valid_report.fgj_discrepancy.__dataclass_fields__:
            object.__setattr__(
                forged_fgj,
                field_name,
                getattr(valid_report.fgj_discrepancy, field_name),
            )
        object.__setattr__(forged_fgj, "steps_replayed", 113)
        object.__setattr__(forged_fgj, "__post_init__", lambda: None)
        forged_report_fgj = object.__new__(vdb.FullVerificationReport)
        object.__setattr__(forged_report_fgj, "counterexample_sweep", valid_report.counterexample_sweep)
        object.__setattr__(forged_report_fgj, "fgj_discrepancy", forged_fgj)
        object.__setattr__(forged_report_fgj, "odd_backbone_sweep", valid_report.odd_backbone_sweep)
        object.__setattr__(forged_report_fgj, "double_star_sweep", valid_report.double_star_sweep)
        object.__setattr__(forged_report_fgj, "impossibility_barriers", valid_report.impossibility_barriers)
        object.__setattr__(forged_report_fgj, "__post_init__", lambda: None)
        with self.assertRaises(ValueError):
            vdb._validate_full_verification_report(forged_report_fgj)
        with self.assertRaises(ValueError):
            vdb._validate_default_cli_report(forged_report_fgj)

        # Forge DoubleBroom with shadowed __post_init__ and bool field.
        forged_broom = object.__new__(vdb.DoubleBroom)
        object.__setattr__(forged_broom, "left_leaves", True)
        object.__setattr__(forged_broom, "right_leaves", 2)
        object.__setattr__(forged_broom, "backbone_length", 2)
        object.__setattr__(forged_broom, "__post_init__", lambda: None)
        with self.assertRaises(ValueError):
            _ = forged_broom.edges
        with self.assertRaises(ValueError):
            vdb.build_percolation_witness(forged_broom, 0)

        # Forge PercolationStep with duplicate vertex and shadowed __post_init__.
        forged_step = object.__new__(vdb.PercolationStep)
        object.__setattr__(forged_step, "new_edge", (0, 2))
        object.__setattr__(forged_step, "embedding", (0, 1, 2, 3, 4, 4))
        object.__setattr__(forged_step, "__post_init__", lambda: None)
        witness = vdb.build_single_leaf_broom_witness(2, 2, 0)
        with self.assertRaises(ValueError):
            vdb.verify_percolation_sequence(
                witness.broom,
                witness.broom.num_vertices,
                witness.initial_edges,
                (forged_step,),
            )

        # Forge PercolationWitness with shadowed __post_init__.
        forged_witness = object.__new__(vdb.PercolationWitness)
        object.__setattr__(forged_witness, "broom", witness.broom)
        object.__setattr__(forged_witness, "extra_vertices", True)
        object.__setattr__(forged_witness, "initial_edges", witness.initial_edges)
        object.__setattr__(forged_witness, "steps", witness.steps)
        object.__setattr__(forged_witness, "__post_init__", lambda: None)
        with self.assertRaises(ValueError):
            vdb.verify_percolation_witness(forged_witness)


if __name__ == "__main__":
    unittest.main()
