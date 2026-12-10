import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_krzyz_eighth_exact as mod  # noqa: E402


BUNDLE_PATH = Path(__file__).resolve().with_name(mod.DEFAULT_JSON_NAME)


class TestVerifyKrzyzEighthExact(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bundle_data = json.loads(BUNDLE_PATH.read_text(encoding="utf-8"))

    def test_full_bundle_passes(self) -> None:
        report = mod.verify_json_bundle(BUNDLE_PATH, quiet=True)
        self.assertEqual(report["b2_cells"], 496)
        self.assertEqual(report["tail_1d_cells"], 46)
        self.assertEqual(report["point_1d_certs"], 1089)
        self.assertGreaterEqual(len(report["full_trees"]), 1)
        n3_summary = report["full_trees"][0]
        self.assertEqual(n3_summary["n_atoms"], 3)
        self.assertEqual(n3_summary["nodes"], 439)
        self.assertLess(n3_summary["max_ub9"], mod.TARGET_UB_NANO)
        for _n_atoms, _nid, ub9 in report["leaf_spot_checks"]:
            self.assertLess(ub9, mod.TARGET_UB_NANO)

    def test_limb_packed_gram_matches_naive_dot_product(self) -> None:
        m, r = 7, 5
        q_flat = [
            ((i * 17 - c * 31) % 41 - 20) * 123456
            for i in range(m)
            for c in range(r)
        ]
        packed = mod.compute_gram_flat_exact(q_flat, m, r)
        for i in range(m):
            for j in range(i, m):
                naive = sum(q_flat[i * r + c] * q_flat[j * r + c] for c in range(r))
                self.assertEqual(packed[i * m + j], naive)

    def test_rejects_target_exceeding_two_div_e(self) -> None:
        # 2 / e = 0.7357588823..., so 735_800_000 / 10^9 > 2 / e must be rejected.
        with self.assertRaises(RuntimeError):
            mod.verify_elementary_exp_constants(735_800_000)

    def test_rejects_tampered_b2_remainder_and_monotonicity(self) -> None:
        b2_sec = self.bundle_data["b2_table"]
        bad_cells = copy.deepcopy(b2_sec["cells"])
        # Zeroing midpoint remainder r1 on cell 0 violates the exact midpoint remainder inequality.
        bad_cells[0][2] = 0
        tab = mod.VerifiedB2Table()
        with self.assertRaises(RuntimeError):
            tab.verify_cells(b2_sec["tail_ub6"], bad_cells)

        # Inflating cell 10 ub6 above cell 9 violates required non-increasing monotonicity.
        bad_mono = copy.deepcopy(b2_sec["cells"])
        bad_mono[10][4] = bad_mono[9][4] + 10_000
        with self.assertRaises(RuntimeError):
            tab.verify_cells(b2_sec["tail_ub6"], bad_mono)

    def test_rejects_tampered_one_dim_contiguity_and_point_cert(self) -> None:
        t1d_sec = self.bundle_data["one_dim_table"]
        bad_tail = copy.deepcopy(t1d_sec["tail_cells"])
        bad_tail[5][0] += 1  # Break [ka, kb) interval contiguity
        tab = mod.Verified1DTable()
        with self.assertRaises(RuntimeError):
            tab.verify_tail_cells(t1d_sec["tail_k"], t1d_sec["tail_ub_nano"], bad_tail)

        bad_pts = copy.deepcopy(t1d_sec["point_certs"][:4])
        bad_pts[0][2] = 1  # Claim impossibly small ub_nano = 1e-9
        with self.assertRaises(RuntimeError):
            tab.verify_point_certs(bad_pts)

    def test_rejects_uncovered_or_cyclic_subdivision_tree(self) -> None:
        b2_tab = mod.VerifiedB2Table()
        b2_tab.verify_cells(
            self.bundle_data["b2_table"]["tail_ub6"],
            self.bundle_data["b2_table"]["cells"],
        )
        tab1d = mod.Verified1DTable()
        t1d_sec = self.bundle_data["one_dim_table"]
        tab1d.verify_tail_cells(t1d_sec["tail_k"], t1d_sec["tail_ub_nano"], t1d_sec["tail_cells"])

        # Single root `.empty` leaf on [0, 400]^3 has 3 * (48 + 1200) >= 1024 -> must fail.
        with self.assertRaises(RuntimeError):
            mod.verify_complete_tree(3, [(1, 0, -1, -1, 0)], [], b2_tab, tab1d)

        # Two-node cycle 0 -> (0, 1) must fail cycle/DAG check.
        with self.assertRaises(RuntimeError):
            mod.verify_complete_tree(
                3,
                [(0, 0, 0, 1, 0), (2, 0, -1, -1, 0)],
                [],
                b2_tab,
                tab1d,
            )

    def test_rejects_corrupted_sos_leaf_witness(self) -> None:
        b2_tab = mod.VerifiedB2Table()
        b2_tab.verify_cells(
            self.bundle_data["b2_table"]["tail_ub6"],
            self.bundle_data["b2_table"]["cells"],
        )
        tab1d = mod.Verified1DTable()
        t1d_sec = self.bundle_data["one_dim_table"]
        tab1d.verify_tail_cells(t1d_sec["tail_k"], t1d_sec["tail_ub_nano"], t1d_sec["tail_cells"])
        tab1d.verify_point_certs(t1d_sec["point_certs"])

        bad_leaf = copy.deepcopy(self.bundle_data["near_extremal_leaves"][0])
        # Zero out all SOS matrices so corner polynomial cancellation breaks.
        for rec in bad_leaf["sos_corners"]:
            rec[1] = 0
            rec[2] = 0
            rec[3] = []
        with self.assertRaises(RuntimeError):
            mod.verify_leaf_spot_witness(bad_leaf, b2_tab, tab1d)


if __name__ == "__main__":
    unittest.main()
