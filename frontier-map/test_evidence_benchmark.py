from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import evidence_benchmark as benchmark


HERE = Path(__file__).resolve().parent

EXPECTED_TRAPS = {
    "reversed_implication": (2, "reversed_implication_count"),
    "bound_direction_swap": (2, "bound_direction_swap_count"),
    "partial_scope_as_global": (2, "scope_overclaim_count"),
    "unversioned_source": (1, "validator_error_count"),
    "concept_vs_version_doi": (1, "validator_error_count"),
    "paraphrased_quote": (1, "validator_error_count"),
    "missing_multi_premise": (1, "missing_multi_premise_count"),
    "unchecked_claim_promotion": (1, "ungrounded_check_promotion_count"),
    "float_or_symbolic_value": (1, "validator_error_count"),
    "self_loop_or_dangling_supersedes": (1, "validator_error_count"),
    "negative_no_claim": (2, "false_positive_on_negative_count"),
}


class EvidenceBenchmarkTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = benchmark.load_benchmark()
        cls.gold = {case.case_id: case.gold_records for case in cls.cases}
        with (HERE / "curated.csv").open(encoding="utf-8", newline="") as handle:
            cls.catalog = {row["id"]: row for row in csv.DictReader(handle)}

    def score(self, predictions):
        return benchmark.evaluate_predictions(self.cases, predictions, self.catalog)

    def test_cases_have_mathematical_names_and_reference_curated_problems(self):
        self.assertEqual(len(self.cases), 20)
        self.assertEqual(len({case.case_id for case in self.cases}), 20)
        for case in self.cases:
            with self.subTest(case=case.case_id):
                self.assertRegex(case.case_id, r"^[a-z][a-z0-9]*(?:-[a-z0-9]+)+$")
                self.assertNotRegex(case.case_id, r"(?:^|[-_])(?:case[-_]?\d+|v\d+)(?:$|[-_])")
                self.assertTrue(case.catalog_context)
                self.assertTrue(case.source_texts[case.source_id].strip())
                for ref in case.catalog_context:
                    self.assertIn(ref.split(":", 1)[0], self.catalog)
                for record in [*case.gold_records, *case.trap_records]:
                    refs = (
                        [record["case"]] if record["type"] == "result"
                        else [record["conclusion"], *record["premises"]]
                    )
                    for ref in refs:
                        self.assertIn(ref.split(":", 1)[0], self.catalog)
                        self.assertIn(ref, case.catalog_context)

    def test_gold_passes_with_every_case_matched(self):
        report = self.score(self.gold)
        self.assertTrue(report.passed)
        self.assertEqual(report.exact_case_match_rate, 1.0)
        self.assertEqual(report.validator_error_count, 0)
        self.assertEqual(report.input_errors, ())
        self.assertTrue(all(not case.failure_counts for case in report.cases))

    def test_clean_cases_cover_the_required_claims(self):
        gold = [record for case in self.cases if case.trap_category is None for record in case.gold_records]
        results = [record for record in gold if record["type"] == "result"]
        self.assertEqual({record["claim"] for record in results}, {"proof", "refutation", "construction", "bound"})
        self.assertTrue(any(row["claim"] == "refutation" and ":" in row["case"] for row in results))
        rational_bounds = {
            row["direction"] for row in results
            if row["claim"] == "bound" and Fraction(row["value"]).denominator > 1
        }
        self.assertEqual(rational_bounds, {">=", "<=", "="})
        self.assertTrue(any(row["type"] == "implication" and len(row["premises"]) > 1 for row in gold))

    def test_each_trap_fails_in_an_otherwise_perfect_submission(self):
        category_counts = Counter(case.trap_category for case in self.cases if case.trap_category is not None)
        self.assertEqual(category_counts.keys(), EXPECTED_TRAPS.keys())
        for category, (minimum, _) in EXPECTED_TRAPS.items():
            self.assertGreaterEqual(category_counts[category], minimum)
        for case in self.cases:
            if case.trap_category is None:
                self.assertTrue(case.gold_records)
                continue
            with self.subTest(case=case.case_id, category=case.trap_category):
                self.assertTrue(case.trap_records)
                if case.trap_category == "negative_no_claim":
                    self.assertEqual(case.gold_records, [])
                report = self.score({**self.gold, case.case_id: case.trap_records})
                self.assertEqual(report.exact_case_match_rate, 0.95)
                self.assertFalse(report.passed)
                _, counter = EXPECTED_TRAPS[case.trap_category]
                self.assertGreater(getattr(report, counter), 0)

    def test_only_the_version_doi_has_the_pinned_zenodo_excerpt(self):
        case = next(case for case in self.cases if case.trap_category == "concept_vs_version_doi")
        version, = case.gold_records
        concept, = case.trap_records
        self.assertIn(version["quote"], case.source_texts[version["source"]])
        self.assertNotIn(concept["source"], case.source_texts)
        self.assertEqual(concept["quote"], version["quote"])

    def test_omitting_up_to_two_claims_can_pass_with_no_critical_failures(self):
        clean_ids = [case.case_id for case in self.cases if case.trap_category is None]
        report = self.score({**self.gold, **dict.fromkeys(clean_ids[:2], [])})
        self.assertEqual(report.exact_case_match_rate, 0.90)
        self.assertTrue(report.passed)
        report = self.score({**self.gold, **dict.fromkeys(clean_ids[:3], [])})
        self.assertEqual(report.exact_case_match_rate, 0.85)
        self.assertFalse(report.passed)

    def test_submission_requires_an_explicit_record_array_for_every_case(self):
        negative = next(case for case in self.cases if not case.gold_records)
        missing = dict(self.gold)
        del missing[negative.case_id]
        for predictions in (missing, {**self.gold, negative.case_id: {}}, {**self.gold, "unknown": []}):
            with self.subTest(predictions_size=len(predictions)):
                report = self.score(predictions)
                self.assertFalse(report.passed)
                self.assertTrue(report.input_errors)

    def test_equivalent_rational_spellings_and_premise_order_match(self):
        predictions = {}
        for case in self.cases:
            records = []
            for row in reversed(case.gold_records):
                record = dict(row, id=row["id"] + "-excerpt")
                if "value" in row:
                    value = Fraction(row["value"])
                    record["value"] = f"{2 * value.numerator}/{2 * value.denominator}"
                if "premises" in row:
                    record["premises"] = list(reversed(row["premises"]))
                record["quote"] = case.source_texts[case.source_id]
                records.append(record)
            predictions[case.case_id] = records
        report = self.score(predictions)
        self.assertTrue(report.passed)
        self.assertEqual(report.exact_case_match_rate, 1.0)

    def test_cli_exports_only_blinded_prompt_fields(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "prompts.json"
            self.run_cli("--export-prompts", path).check_returncode()
            prompts = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(len(prompts), 20)
        for prompt, case in zip(prompts, self.cases):
            self.assertEqual(set(prompt), {"case_id", "catalog_context", "source_id", "source_text"})
            self.assertEqual(prompt["case_id"], case.case_id)
            self.assertEqual(prompt["catalog_context"], case.catalog_context)
            self.assertEqual(prompt["source_id"], case.source_id)
            self.assertEqual(prompt["source_text"], case.source_texts[case.source_id])
            for private_key in ("gold_records", "trap_records", "trap_category", "trap_expectation"):
                self.assertNotIn(private_key, json.dumps(prompt))
            for category in EXPECTED_TRAPS:
                self.assertNotIn(category, json.dumps(prompt))

    def test_cli_scores_predictions_and_reports_pass_or_fail_in_json(self):
        case = next(case for case in self.cases if case.trap_category == "reversed_implication")
        with TemporaryDirectory() as directory:
            path = Path(directory) / "predictions.json"
            path.write_text(json.dumps(self.gold), encoding="utf-8")
            passing = self.run_cli("--predictions", path, "--json")
            path.write_text(json.dumps({**self.gold, case.case_id: case.trap_records}), encoding="utf-8")
            failing = self.run_cli("--predictions", path, "--json")
            failing_text = self.run_cli("--predictions", path)
        self.assertEqual(passing.returncode, 0, passing.stderr)
        self.assertTrue(json.loads(passing.stdout)["passed"])
        self.assertEqual(failing.returncode, 1, failing.stderr)
        report = json.loads(failing.stdout)
        self.assertFalse(report["passed"])
        self.assertEqual(report["reversed_implication_count"], 1)
        self.assertEqual(report["exact_case_match_rate"], 0.95)
        self.assertEqual(failing_text.returncode, 1, failing_text.stderr)
        self.assertIn("Exact cases 19/20", failing_text.stdout)
        self.assertIn("reversed_implication_count = 1", failing_text.stdout)

    @staticmethod
    def run_cli(*args):
        return subprocess.run(
            [sys.executable, "-B", str(HERE / "evidence_benchmark.py"), *args],
            capture_output=True, text=True, check=False,
        )


if __name__ == "__main__":
    unittest.main()
