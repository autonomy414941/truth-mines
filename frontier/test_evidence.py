from __future__ import annotations

from contextlib import redirect_stdout
import csv
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import build
import evidence
import frontiers


SOURCE = "10.1234/example"
QUOTE = "Exact source quote."
SOURCES = {SOURCE: "Before. Exact source quote. After."}


def result(case, name, claim="proof", check="review:test", **bounds):
    return {
        "type": "result", "id": f"{case}:{name}", "case": case, "claim": claim,
        "source": SOURCE, "locator": "p. 1", "quote": QUOTE, "check": check, **bounds,
    }


def implication(premises, conclusion):
    return {
        "type": "implication", "id": f"{conclusion}:from-{'-'.join(premises)}",
        "premises": premises, "conclusion": conclusion, "source": SOURCE,
        "locator": "p. 1", "quote": QUOTE, "reviewed_by": "test reviewer",
    }


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = [row.to_curated_dict() for row in frontiers.load_curated_problems(HERE / "curated.csv")]
        cls.records = [json.loads(line) for line in (HERE / "evidence.jsonl").read_text().splitlines() if line.strip()]
        cls.sources = json.loads((HERE / "evidence-sources.json").read_text(encoding="utf-8"))

    def test_pilot_quotes_match_pinned_sources_and_projection_contains_populated_cases(self):
        self.assertEqual(evidence.validate(self.catalog, self.records, self.sources), [])
        projection = evidence.project(self.catalog, self.records)
        self.assertEqual(projection["boundary_mismatches"], [])
        self.assertEqual(projection["contradictions"], [])
        cases = projection["cases"]
        expected_cases = set()
        for row in self.records:
            if row["type"] == "result":
                expected_cases.add(row["case"])
            else:
                expected_cases.add(row["conclusion"])
                expected_cases.update(row["premises"])
        self.assertEqual(set(cases), expected_cases)
        self.assertEqual(evidence.project(self.catalog, [])["cases"], {})

    def test_fixed_row_search_bound_keeps_the_global_interval(self):
        cases = evidence.project(self.catalog, self.records)["cases"]
        global_case = "zarankiewicz-problem-k33-k22:dimensions=23x24,k=3,3"
        global_bounds = cases[global_case]["checked_results"]
        self.assertEqual({(r["direction"], r["value"]) for r in global_bounds}, {(">=", 230), ("<=", 232)})
        scoped, = cases[f"{global_case}:13-rows-fixed-from-the-Davies-matrix"]["checked_results"]
        self.assertEqual((scoped["claim"], scoped["direction"], scoped["value"]), ("bound", "<=", 230))

    def test_implication_requires_its_exact_premise_case(self):
        edge = implication(["a:y"], "b")
        records = [result("a:x", "proof"), edge]
        projection = evidence.project(["a", "b"], records)
        self.assertEqual(projection["cases"]["a:x"]["grounded"], ["proof"])
        self.assertEqual(projection["cases"]["b"]["grounded"], [])
        grounded = evidence.project(["a", "b"], [*records, result("a:y", "proof")])
        self.assertEqual(grounded["cases"]["b"]["grounded"], ["implication"])

    def test_premise_accepts_only_valid_checked_proofs_and_constructions(self):
        edge = implication(["a:x"], "b")
        for claim, check in (
            ("refutation", "review:test"), ("bound", "review:test"),
            ("proof", "none"), ("proof", "review:"), ("construction", "unverified"),
        ):
            with self.subTest(claim=claim, check=check):
                cases = evidence.project(["a", "b"], [result("a:x", claim, claim, check), edge])["cases"]
                self.assertEqual(cases["b"]["grounded"], [])
        cases = evidence.project(["a", "b"], [result("a:x", "construction", "construction"), edge])["cases"]
        self.assertEqual(cases["b"]["grounded"], ["implication"])

    def test_implication_requires_every_premise_even_under_the_same_problem(self):
        edge = implication(["a:p1", "a:p2"], "b")
        first = result("a:p1", "proof")
        projection = evidence.project(["a", "b"], [first, edge])
        self.assertEqual(projection["cases"]["b"]["grounded"], [])
        projection = evidence.project(["a", "b"], [first, result("a:p2", "proof"), edge])
        self.assertEqual(projection["cases"]["b"]["grounded"], ["implication"])

    def test_contradicted_case_blocks_implications_and_boundary_promotion(self):
        catalog = {"a": {"boundary": "[1, 3]"}, "b": {}}
        proof = result("a", "proof", quantity="n", direction=">=", value=9)
        contradiction = result("a", "upper", claim="bound", quantity="n", direction="<=", value=3)
        edge = implication(["a"], "b")
        normally = evidence.project(catalog, [edge, proof])
        self.assertEqual(normally["boundary_mismatches"], [{"case": "a", "quantity": "n"}])
        blocked = evidence.project(catalog, [edge, proof, contradiction])
        self.assertEqual(blocked["contradictions"], [{"case": "a", "quantity": "n"}])
        self.assertEqual(blocked["cases"]["a"]["grounded"], [])
        self.assertEqual(blocked["cases"]["b"]["grounded"], [])
        self.assertEqual(blocked["boundary_mismatches"], [])
        refutation = result("a", "refutation", "refutation")
        blocked = evidence.project(catalog, [edge, proof, refutation])
        self.assertEqual(blocked["contradictions"], [{"case": "a", "quantity": ""}])
        self.assertEqual(blocked["cases"]["b"]["grounded"], [])
        self.assertEqual(blocked["boundary_mismatches"], [])

    def test_settled_problems_ignore_prose_intervals_in_boundary_checks(self):
        settled_cases = (
            (
                "permanental-stars-direct-sum",
                "None for direct-sum closure; star iff x in {0, 1} U [1/16, 15/16]",
                "min_order",
                "=",
                3,
            ),
            (
                "settled-historical-bracket",
                "None (historical bracket was [1, 3])",
                "n",
                ">=",
                9,
            ),
            (
                "settled-zarankiewicz",
                "None (resolved from z(23, 24; 3, 3) in [230, 232])",
                "z(23,24;3,3)",
                "=",
                235,
            ),
        )
        for case, boundary, quantity, direction, value in settled_cases:
            with self.subTest(case=case):
                catalog = {case: {"status": "settled", "boundary": boundary}}
                record = result(case, "exact", "construction", quantity=quantity, direction=direction, value=value)
                self.assertEqual(evidence.project(catalog, [record])["boundary_mismatches"], [])

    def test_non_bound_mathematical_intervals_are_skipped_while_real_bounds_match(self):
        non_bound_boundaries = (
            ("function-space-compact", "Complemented subspaces of L_1[0,1]"),
            ("function-space-spaced", "Continuous functions on C[0, 1]"),
            ("function-argument-domain", "0.4222286000 <= t_Z([0,1]) <= 0.4226846976"),
            ("ascii-set-union", "star iff x in {0, 1} U [1/16, 15/16]"),
            ("unicode-set-union", "star iff x in {0, 1} \u222a [1/16, 15/16]"),
            ("disjoint-union-left-and-right", "x in [0, 1] U [2, 3]"),
        )
        for label, boundary in non_bound_boundaries:
            with self.subTest(non_bound=label):
                catalog = {"demo": {"status": "open", "boundary": boundary}}
                record = result("demo", "exact", "bound", quantity="x", direction="=", value=3)
                self.assertEqual(evidence.project(catalog, [record])["boundary_mismatches"], [])

        skipped_then_bound = {"demo": {"status": "bounded", "boundary": "On L_1[0,1], sharp constant c in [4, 5]"}}
        in_range = result("demo", "inside", "bound", quantity="c", direction="=", value="9/2")
        out_of_range = result("demo", "outside", "bound", quantity="c", direction=">=", value=9)
        self.assertEqual(evidence.project(skipped_then_bound, [in_range])["boundary_mismatches"], [])
        self.assertEqual(
            evidence.project(skipped_then_bound, [out_of_range])["boundary_mismatches"],
            [{"case": "demo", "quantity": "c"}],
        )

        genuine_bounds = (
            ("status-omitted-bare", {"boundary": "[1, 3]"}, "n", 2, 9),
            ("open-bound", {"status": "open", "boundary": "R^s in [4, 5]"}, "R^s", "9/2", 9),
            (
                "rational-bound",
                {"status": "bounded", "boundary": "R^s in [4199/1000, 425452/100000] = [4.199, 4.25452]"},
                "R^s",
                "4199/1000",
                5,
            ),
            (
                "function-value-bound",
                {"status": "bounded", "boundary": "f(B^2) in [571/2500, 1/4] = [0.2284, 0.25]"},
                "f(B^2)",
                "571/2500",
                1,
            ),
            (
                "zarankiewicz-bound",
                {"status": "open", "boundary": "z(23, 24; 3, 3) in [230, 232]"},
                "z(23,24;3,3)",
                231,
                240,
            ),
        )
        for label, row, quantity, valid_value, mismatch_value in genuine_bounds:
            with self.subTest(genuine_bound=label):
                catalog = {"demo": row}
                matching = result("demo", "within", "bound", quantity=quantity, direction=">=", value=valid_value)
                mismatching = result("demo", "above", "bound", quantity=quantity, direction=">=", value=mismatch_value)
                self.assertEqual(evidence.project(catalog, [matching])["boundary_mismatches"], [])
                self.assertEqual(
                    evidence.project(catalog, [mismatching])["boundary_mismatches"],
                    [{"case": "demo", "quantity": quantity}],
                )

    def test_implication_cycles_need_grounding(self):
        edges = [implication(["a"], "b"), implication(["b"], "a")]
        cases = evidence.project(["a", "b"], edges)["cases"]
        self.assertEqual(cases["a"]["grounded"], [])
        self.assertEqual(cases["b"]["grounded"], [])
        cases = evidence.project(["a", "b"], [*edges, result("a", "proof")])["cases"]
        self.assertEqual(cases["b"]["grounded"], ["implication"])

    def test_implication_outcome_does_not_stand_in_for_a_checked_premise(self):
        records = [result("a", "proof"), implication(["a"], "b"), implication(["b"], "c")]
        cases = evidence.project(["a", "b", "c"], records)["cases"]
        self.assertEqual(cases["b"]["grounded"], ["implication"])
        self.assertEqual(cases["c"]["grounded"], [])
        cases = evidence.project(["a", "b", "c"], [*records, result("b", "proof")])["cases"]
        self.assertEqual(cases["c"]["grounded"], ["implication"])

    def test_bounds_use_both_tightest_endpoints_and_all_exact_values(self):
        def bounds(*pairs):
            return [
                result("a", f"bound-{index}", "bound", quantity="n", direction=direction, value=value)
                for index, (direction, value) in enumerate(pairs)
            ]

        for pairs in (
            ((">=", 9), (">=", 1), ("<=", 3)),
            (("<=", 3), ("<=", 9), (">=", 5)),
            ((">=", 1), ("<=", 3), ("=", 5)),
            ((">=", 1), ("<=", 3), ("=", 0)),
            (("=", 2), ("=", "5/2")),
        ):
            for ordering in (pairs, tuple(reversed(pairs))):
                with self.subTest(ordering=ordering):
                    errors = evidence.validate(["a"], bounds(*ordering), SOURCES)
                    self.assertEqual(errors, ["inconsistent bounds for 'a', 'n'"])
        consistent = bounds((">=", 1), ("<=", 3), ("=", 2), ("=", "4/2"))
        self.assertEqual(evidence.validate(["a"], consistent, SOURCES), [])

    def test_invalid_premise_shapes_and_serial_record_ids_return_validation_errors(self):
        for premises in (None, "a", {"case": "a"}, 1, []):
            with self.subTest(premises=premises):
                edge = dict(implication(["a"], "b"), premises=premises)
                self.assertEqual(evidence.validate(["a", "b"], [edge], SOURCES),
                                 ["record[0] premises must be a non-empty list"])
        errors = evidence.validate(["a"], [dict(result("a", "proof"), id="001")], SOURCES)
        self.assertEqual(errors, ["record[0] id must start with its case and identify the statement"])

    def test_ours_only_enforces_source_quotes_and_requires_source_text(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            root = Path(tmp)
            path = root / "test-evidence.jsonl"
            source_path = root / "test-evidence-sources.json"
            out = root / "data"
            valid = self.records[0]
            path.write_text(json.dumps(valid) + "\n", encoding="utf-8")
            args = ["--ours-only", "--no-atlas", "--out", str(out), "--evidence", str(path)]
            with self.assertRaisesRegex(ValueError, "no supplied source text"):
                build.main(args)
            source_path.write_text(json.dumps(self.sources), encoding="utf-8")
            path.write_text(json.dumps(dict(valid, quote=valid["quote"].lower())) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "quote is absent from supplied source text"):
                build.main(args)
            path.write_text(json.dumps(valid) + "\n", encoding="utf-8")
            build.main(args)
            meta = json.loads((out / "meta.json").read_text(encoding="utf-8"))
            self.assertEqual(set(meta["evidence"]["cases"]), {valid["case"]})

    def test_ours_only_problem_ids_are_independent_of_evidence(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()), patch(
            "socket.create_connection", side_effect=AssertionError("ours-only requested network"),
        ):
            root = Path(tmp)
            path = root / "evidence.jsonl"
            (root / "evidence-sources.json").write_text(json.dumps(self.sources), encoding="utf-8")
            ids_by_run = []
            for name, contents in (("empty", ""), ("populated", (HERE / "evidence.jsonl").read_text(encoding="utf-8"))):
                path.write_text(contents, encoding="utf-8")
                out = root / name
                build.main(["--ours-only", "--no-atlas", "--out", str(out)], evidence_path=path)
                with (out / "problems.csv").open(encoding="utf-8", newline="") as handle:
                    ids_by_run.append({row["id"] for row in csv.DictReader(handle)})
                meta = json.loads((out / "meta.json").read_text(encoding="utf-8"))
                self.assertEqual(bool(meta["evidence"]["cases"]), bool(contents))
            self.assertIn("hadamard-conjecture", ids_by_run[0])
            self.assertEqual(ids_by_run[0], ids_by_run[1])

    def test_obstruction_and_flaw_claims_populate_case_buckets_without_grounding_or_contradicting(self):
        catalog = {"a": {"boundary": "[1, 3]"}, "b": {}}
        proof = result("a", "proof", "proof")
        checked_obs = result("a", "approach-obstruction", "obstruction")
        unchecked_obs = result("a", "unverified-obstruction", "obstruction", check="none")
        checked_flaw = result("a", "standalone-flaw", "flaw")
        unchecked_flaw = result("a", "unverified-flaw", "flaw", check="none")
        edge = implication(["a"], "b")

        self.assertEqual(
            evidence.validate(catalog, [checked_obs, unchecked_obs, checked_flaw, unchecked_flaw], SOURCES),
            [],
        )
        obs_only = evidence.project(catalog, [checked_obs, unchecked_obs, checked_flaw, unchecked_flaw, edge])
        self.assertEqual(obs_only["contradictions"], [])
        self.assertEqual(obs_only["flawed_records"], [])
        self.assertEqual(obs_only["cases"]["a"]["grounded"], [])
        self.assertEqual(obs_only["cases"]["b"]["grounded"], [])
        self.assertEqual([r["id"] for r in obs_only["cases"]["a"]["obstructions"]], ["a:approach-obstruction"])
        self.assertEqual([r["id"] for r in obs_only["cases"]["a"]["flaws"]], ["a:standalone-flaw"])

        with_proof = evidence.project(catalog, [proof, checked_obs, checked_flaw, edge])
        self.assertEqual(with_proof["contradictions"], [])
        self.assertEqual(with_proof["cases"]["a"]["grounded"], ["proof"])
        self.assertEqual(with_proof["cases"]["b"]["grounded"], ["implication"])

    def test_checked_flaw_supersedes_invalidates_grounding_implications_bounds_and_contradictions(self):
        catalog = {"a": {"boundary": "[1, 3]"}, "b": {}}
        bad_proof = result("a", "bad-proof", "proof", quantity="n", direction=">=", value=9)
        good_bound = result("a", "good-upper", "bound", quantity="n", direction="<=", value=3)
        edge = implication(["a"], "b")
        unchecked_flaw = result("a", "draft-flaw", "flaw", check="none", supersedes=bad_proof["id"])
        checked_flaw = result("a", "verified-flaw", "flaw", supersedes=bad_proof["id"])

        # Without a checked flaw, the inconsistent bounds fail validation and trigger a contradiction.
        self.assertEqual(
            evidence.validate(catalog, [bad_proof, good_bound, unchecked_flaw], SOURCES),
            ["inconsistent bounds for 'a', 'n'"],
        )
        draft_proj = evidence.project(catalog, [bad_proof, unchecked_flaw, edge])
        self.assertEqual(draft_proj["flawed_records"], [])
        self.assertEqual(draft_proj["cases"]["a"]["grounded"], ["proof"])
        self.assertEqual(draft_proj["cases"]["b"]["grounded"], ["implication"])
        self.assertEqual(draft_proj["boundary_mismatches"], [{"case": "a", "quantity": "n"}])

        # With a checked flaw superseding bad_proof, validation succeeds and bad_proof is excluded from
        # grounding, implication premises, bound grouping, contradictions, and boundary mismatches,
        # while remaining visible in checked_results with flawed=True.
        self.assertEqual(
            evidence.validate(catalog, [bad_proof, good_bound, checked_flaw], SOURCES),
            [],
        )
        proj = evidence.project(catalog, [bad_proof, good_bound, checked_flaw, edge])
        self.assertEqual(proj["flawed_records"], [bad_proof["id"]])
        self.assertEqual(proj["contradictions"], [])
        self.assertEqual(proj["boundary_mismatches"], [])
        self.assertEqual(proj["cases"]["a"]["grounded"], [])
        self.assertEqual(proj["cases"]["b"]["grounded"], [])
        self.assertEqual([r["id"] for r in proj["cases"]["a"]["flaws"]], [checked_flaw["id"]])
        by_id = {r["id"]: r for r in proj["cases"]["a"]["checked_results"]}
        self.assertTrue(by_id[bad_proof["id"]].get("flawed"))
        self.assertNotIn("flawed", by_id[good_bound["id"]])
        self.assertNotIn("flawed", by_id[checked_flaw["id"]])

        # A separate non-flawed proof still grounds the case and satisfies implications.
        good_proof = result("a", "good-proof", "proof")
        recovered = evidence.project(catalog, [bad_proof, good_proof, good_bound, checked_flaw, edge])
        self.assertEqual(recovered["contradictions"], [])
        self.assertEqual(recovered["cases"]["a"]["grounded"], ["proof"])
        self.assertEqual(recovered["cases"]["b"]["grounded"], ["implication"])

        # A checked flaw superseding a refutation clears the refutation contradiction,
        # and a checked flaw superseding an implication blocks that implication.
        bad_ref = result("a", "bad-refutation", "refutation")
        flaw_ref = result("a", "flaw-refutation", "flaw", supersedes=bad_ref["id"])
        flaw_edge = result("b", "flaw-implication", "flaw", supersedes=edge["id"])
        cleared = evidence.project(catalog, [good_proof, bad_ref, flaw_ref, edge, flaw_edge])
        self.assertEqual(cleared["flawed_records"], sorted([bad_ref["id"], edge["id"]]))
        self.assertEqual(cleared["contradictions"], [])
        self.assertEqual(cleared["cases"]["a"]["grounded"], ["proof"])
        self.assertEqual(cleared["cases"]["b"]["grounded"], [])

    def test_seeded_alon_jaeger_tarsi_obstructions_are_projected(self):
        projection = evidence.project(self.catalog, self.records)
        cases = projection["cases"]
        for case_id in (
            "alon-jaeger-tarsi:p79-nine-point-adaptive-box",
            "alon-jaeger-tarsi:p79-fourier-arrowhead",
        ):
            with self.subTest(case=case_id):
                self.assertIn(case_id, cases)
                self.assertEqual(cases[case_id]["grounded"], [])
                self.assertEqual(len(cases[case_id]["obstructions"]), 1)
                self.assertEqual(cases[case_id]["obstructions"][0]["claim"], "obstruction")


if __name__ == "__main__":
    unittest.main()
