import copy
import json
from pathlib import Path
import sys
import tempfile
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
        self.assertEqual([s["n_atoms"] for s in report["full_trees"]], [3, 4, 5])
        for summary in report["full_trees"]:
            self.assertLess(summary["max_ub9"], mod.TARGET_UB_NANO)

    def test_rejects_missing_required_full_trees_or_partial_leaves(self) -> None:
        truncated = {
            "b2_table": self.bundle_data["b2_table"],
            "one_dim_table": self.bundle_data["one_dim_table"],
            "full_trees": self.bundle_data["full_trees"][:2],
        }
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_bundle = Path(tmpdir) / "truncated.json"
            tmp_bundle.write_text(json.dumps(truncated), encoding="utf-8")
            with self.assertRaises(RuntimeError):
                mod.verify_json_bundle(tmp_bundle, quiet=True)

            partial_claim = dict(self.bundle_data)
            partial_claim["near_extremal_leaves"] = [{"n_atoms": 6}]
            tmp_partial = Path(tmpdir) / "partial.json"
            tmp_partial.write_text(json.dumps(partial_claim), encoding="utf-8")
            with self.assertRaises(RuntimeError):
                mod.verify_json_bundle(tmp_partial, quiet=True)

    def test_rejects_forged_small_one_dim_tail_ub_nano(self) -> None:
        # B_0(113/16) ~ 0.7336 > 0.500, so forged tail_ub_nano = 500_000_000 <= 735_000_000
        # must fail the direct endpoint inequality against tail_ub_nano.
        t1d_sec = self.bundle_data["one_dim_table"]
        tab = mod.Verified1DTable()
        with self.assertRaises(RuntimeError):
            tab.verify_tail_cells(t1d_sec["tail_k"], 500_000_000, t1d_sec["tail_cells"])

    def test_rejects_negative_remainder_radii_across_all_tables(self) -> None:
        # Negating r1 or r2 leaves r1^2 and r2^2 unchanged, so explicit non-negativity checks are essential.
        b2_sec = self.bundle_data["b2_table"]
        for col_idx in (2, 3):
            bad_b2 = copy.deepcopy(b2_sec["cells"])
            bad_b2[0][col_idx] = -abs(bad_b2[0][col_idx]) - 1
            with self.assertRaises(RuntimeError):
                mod.VerifiedB2Table().verify_cells(b2_sec["tail_ub6"], bad_b2)

        t1d_sec = self.bundle_data["one_dim_table"]
        for col_idx in (2, 3):
            bad_tail = copy.deepcopy(t1d_sec["tail_cells"])
            bad_tail[0][col_idx] = -abs(bad_tail[0][col_idx]) - 1
            with self.assertRaises(RuntimeError):
                mod.Verified1DTable().verify_tail_cells(
                    t1d_sec["tail_k"], t1d_sec["tail_ub_nano"], bad_tail
                )

        bad_pts = copy.deepcopy(t1d_sec["point_certs"][:4])
        bad_pts[0][1] = -abs(bad_pts[0][1]) - 1
        with self.assertRaises(RuntimeError):
            mod.Verified1DTable().verify_point_certs(bad_pts)

    def test_rejects_bool_or_float_spoofing(self) -> None:
        t1d_sec = self.bundle_data["one_dim_table"]
        bad_pts = copy.deepcopy(t1d_sec["point_certs"][:2])
        bad_pts[0][1] = True  # bool is a subclass of int in Python; must be rejected
        with self.assertRaises(RuntimeError):
            mod.Verified1DTable().verify_point_certs(bad_pts)

        bad_pts_float = copy.deepcopy(t1d_sec["point_certs"][:2])
        bad_pts_float[0][2] = 735000000.5
        with self.assertRaises(RuntimeError):
            mod.Verified1DTable().verify_point_certs(bad_pts_float)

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
        bad_cells[0][2] = 0
        tab = mod.VerifiedB2Table()
        with self.assertRaises(RuntimeError):
            tab.verify_cells(b2_sec["tail_ub6"], bad_cells)

        bad_mono = copy.deepcopy(b2_sec["cells"])
        bad_mono[10][4] = bad_mono[9][4] + 10_000
        with self.assertRaises(RuntimeError):
            tab.verify_cells(b2_sec["tail_ub6"], bad_mono)

    def test_rejects_tampered_one_dim_contiguity_and_point_cert(self) -> None:
        t1d_sec = self.bundle_data["one_dim_table"]
        bad_tail = copy.deepcopy(t1d_sec["tail_cells"])
        bad_tail[5][0] += 1
        tab = mod.Verified1DTable()
        with self.assertRaises(RuntimeError):
            tab.verify_tail_cells(t1d_sec["tail_k"], t1d_sec["tail_ub_nano"], bad_tail)

        bad_pts = copy.deepcopy(t1d_sec["point_certs"][:4])
        bad_pts[0][2] = 1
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

        with self.assertRaises(RuntimeError):
            mod.verify_complete_tree(3, [(1, 0, -1, -1, 0)], [], b2_tab, tab1d)

        with self.assertRaises(RuntimeError):
            mod.verify_complete_tree(
                3,
                [(0, 0, 0, 1, 0), (2, 0, -1, -1, 0)],
                [],
                b2_tab,
                tab1d,
            )

    def test_rejects_corrupted_hex_sos_record(self) -> None:
        with self.assertRaises(RuntimeError):
            mod.decode_sos_record_entry(15, [[0, 0, 0], 1, 0, 10, "zz"])
        with self.assertRaises(RuntimeError):
            mod.decode_sos_record_entry(15, [[0, 0, 0], 1, 0, 10, "0000"])


if __name__ == "__main__":
    unittest.main()
