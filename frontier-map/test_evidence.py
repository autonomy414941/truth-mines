from __future__ import annotations

from contextlib import redirect_stdout
import csv
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import build
import evidence
import frontiers


HERE = Path(__file__).resolve().parent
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
        cases = evidence.project(self.catalog, self.records)["cases"]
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


if __name__ == "__main__":
    unittest.main()
