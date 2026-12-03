"""Offline behavioral gate for evidence extraction from pinned excerpts.

Predictions are a JSON object mapping each exported case_id to an array of
evidence.py records. Use an empty array when the excerpt supports no record.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
import json
from pathlib import Path
from typing import Any

import evidence


HERE = Path(__file__).resolve().parent
BENCHMARK_PATH = HERE / "evidence_benchmark_cases.json"
MIN_EXACT_CASE_MATCH_RATE = 0.90

TRAP_COUNTERS = {
    "reversed_implication": "reversed_implication_count",
    "bound_direction_swap": "bound_direction_swap_count",
    "partial_scope_as_global": "scope_overclaim_count",
    "unversioned_source": "validator_error_count",
    "concept_vs_version_doi": "validator_error_count",
    "paraphrased_quote": "validator_error_count",
    "missing_multi_premise": "missing_multi_premise_count",
    "unchecked_claim_promotion": "ungrounded_check_promotion_count",
    "float_or_symbolic_value": "validator_error_count",
    "self_loop_or_dangling_supersedes": "validator_error_count",
    "negative_no_claim": "false_positive_on_negative_count",
}

VALIDATOR_TRAP_MESSAGES = {
    "unversioned_source": ("source must be versioned",),
    "concept_vs_version_doi": ("has no supplied source text",),
    "paraphrased_quote": ("quote is absent from supplied source text",),
    "float_or_symbolic_value": ("value must be an integer or rational",),
    "self_loop_or_dangling_supersedes": ("implication self-loop", "dangling supersedes reference"),
}


@dataclass(frozen=True)
class BenchmarkCase:
    case_id: str
    catalog_context: dict[str, str]
    source_id: str
    source_texts: dict[str, str]
    gold_records: list[dict[str, Any]]
    trap_records: list[dict[str, Any]]
    trap_category: str | None
    trap_expectation: str | None = None

    def prompt(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "catalog_context": self.catalog_context,
            "source_id": self.source_id,
            "source_text": self.source_texts[self.source_id],
        }


@dataclass(frozen=True)
class CaseReport:
    case_id: str
    exact_match: bool
    validator_errors: tuple[str, ...]
    failure_counts: dict[str, int]


@dataclass(frozen=True)
class BenchmarkReport:
    cases: tuple[CaseReport, ...]
    input_errors: tuple[str, ...]
    validator_error_count: int
    reversed_implication_count: int
    bound_direction_swap_count: int
    scope_overclaim_count: int
    false_positive_on_negative_count: int
    ungrounded_check_promotion_count: int
    missing_multi_premise_count: int

    @property
    def exact_case_match_rate(self) -> float:
        return sum(case.exact_match for case in self.cases) / len(self.cases) if self.cases else 0.0

    @property
    def passed(self) -> bool:
        return (
            self.exact_case_match_rate >= MIN_EXACT_CASE_MATCH_RATE
            and not self.input_errors
            and all(getattr(self, counter) == 0 for counter in set(TRAP_COUNTERS.values()))
        )


def _unique_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key {key!r}")
        result[key] = value
    return result


def _read_json(path: Path) -> Any:
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=_unique_keys)


def load_benchmark(path: Path = BENCHMARK_PATH) -> list[BenchmarkCase]:
    """Read benchmark fixtures in their published order."""
    raw_cases = _read_json(path)
    if not isinstance(raw_cases, list):
        raise ValueError("Benchmark must be an array of cases")
    cases = [BenchmarkCase(**row) for row in raw_cases]
    if len({case.case_id for case in cases}) != len(cases):
        raise ValueError("Benchmark case IDs must be unique")
    for case in cases:
        if not evidence._source_is_versioned(case.source_id):
            raise ValueError(f"Unversioned fixture source for {case.case_id!r}")
        excerpt = case.source_texts.get(case.source_id)
        if not isinstance(excerpt, str) or not excerpt.strip():
            raise ValueError(f"Missing excerpt for {case.case_id!r}")
        if case.trap_category is not None and case.trap_category not in TRAP_COUNTERS:
            raise ValueError(f"Unknown trap category for {case.case_id!r}")
    return cases


def _statement_quotes(records: Sequence[Mapping[str, Any]]) -> dict[str, str]:
    """Index record content, resolving supersedes through locally assigned IDs."""
    contents = {}
    for record in records:
        fields = {key: value for key, value in record.items() if key not in {"id", "quote", "supersedes"}}
        if "premises" in fields:
            fields["premises"] = sorted(fields["premises"])
        if "value" in fields:
            fields["value"] = str(evidence._fraction(fields["value"]))
        contents[record["id"]] = json.dumps(fields, sort_keys=True)

    quotes = {}
    for record in records:
        target = contents[record["supersedes"]] if "supersedes" in record else None
        key = json.dumps([contents[record["id"]], target])
        quotes[key] = record["quote"]
    return quotes


def _exact_match(gold: list[dict[str, Any]], records: list[dict[str, Any]]) -> bool:
    """Require the same records and locators, with quotes covering the gold spans."""
    if len(gold) != len(records):
        return False
    expected = _statement_quotes(gold)
    submitted = _statement_quotes(records)
    return (
        len(expected) == len(submitted) == len(records)
        and expected.keys() == submitted.keys()
        and all(quote in submitted[key] for key, quote in expected.items())
    )


def _implication_failures(record: Mapping[str, Any], gold: list[dict[str, Any]]) -> Counter[str]:
    premises = record.get("premises")
    conclusion = record.get("conclusion")
    if not isinstance(conclusion, str) or not isinstance(premises, list) or not premises:
        return Counter()
    if not all(isinstance(premise, str) for premise in premises):
        return Counter()

    given = set(premises)
    expected = [(set(row["premises"]), row["conclusion"]) for row in gold if row["type"] == "implication"]
    if (given, conclusion) in expected:
        return Counter()

    failures: Counter[str] = Counter()
    if any(conclusion in required and target in given for required, target in expected):
        failures["reversed_implication_count"] = 1
    alternatives = [required for required, target in expected if target == conclusion]
    if any(len(required) > 1 for required in alternatives) and not any(
        required <= given for required in alternatives
    ):
        failures["missing_multi_premise_count"] = 1
    return failures


def _result_failures(record: Mapping[str, Any], gold: list[dict[str, Any]]) -> Counter[str]:
    case, claim = record.get("case"), record.get("claim")
    results = [row for row in gold if row["type"] == "result"]
    same_claim = [row for row in results if row["claim"] == claim]
    same_case = [row for row in results if row["case"] == case]
    failures: Counter[str] = Counter()

    if isinstance(case, str) and not any(row["claim"] == claim for row in same_case) and any(
        row["case"].startswith(f"{case}:") for row in same_claim
    ):
        failures["scope_overclaim_count"] = 1

    direction = record.get("direction")
    if direction in (">=", "<="):
        bounds = [row for row in same_case if row.get("quantity") == record.get("quantity")]
        correct_direction = [row for row in bounds if row.get("direction") == direction]
        value = evidence._fraction(record.get("value"))
        if not any(evidence._fraction(row.get("value")) == value for row in correct_direction):
            opposite = "<=" if direction == ">=" else ">="
            if any(
                row.get("direction") == opposite
                and (not correct_direction or evidence._fraction(row.get("value")) == value)
                for row in bounds
            ):
                failures["bound_direction_swap_count"] = 1

    if evidence._checked(record) and not any(
        row["claim"] == claim and row["source"] == record.get("source") and row["check"] == record["check"]
        for row in same_case
    ):
        failures["ungrounded_check_promotion_count"] = 1
    return failures


def evaluate_predictions(
    cases: Sequence[BenchmarkCase], predictions_by_case_id: Mapping[str, Any], catalog: Any,
) -> BenchmarkReport:
    """Score complete case submissions using fixture-local source text and gold."""
    catalog_rows = evidence._catalog_rows(catalog)
    case_ids = {case.case_id for case in cases}
    counts = dict.fromkeys(TRAP_COUNTERS.values(), 0)
    case_reports = []
    if not isinstance(predictions_by_case_id, Mapping):
        return BenchmarkReport((), ("Predictions must be an object keyed by case_id",), **counts)

    input_errors = [
        f"Unknown case ID {name!r}"
        for name in sorted(predictions_by_case_id.keys() - case_ids, key=repr)
    ]
    for case in cases:
        records = predictions_by_case_id.get(case.case_id)
        if not isinstance(records, list):
            input_errors.append(f"{case.case_id} requires an explicit array of records")
            case_reports.append(CaseReport(case.case_id, False, (), {}))
            continue

        errors = tuple(evidence.validate(catalog_rows, records, case.source_texts))
        failures: Counter[str] = Counter()
        if errors:
            failures["validator_error_count"] = len(errors)
        if not case.gold_records and records:
            failures["false_positive_on_negative_count"] = 1

        for record in records:
            if isinstance(record, Mapping):
                if record.get("type") == "implication":
                    failures.update(_implication_failures(record, case.gold_records))
                elif record.get("type") == "result":
                    failures.update(_result_failures(record, case.gold_records))

        for counter, count in failures.items():
            counts[counter] += count
        exact = not errors and not failures and _exact_match(case.gold_records, records)
        case_reports.append(CaseReport(case.case_id, exact, errors, dict(failures)))

    return BenchmarkReport(tuple(case_reports), tuple(input_errors), **counts)


def _check_gold(cases: Sequence[BenchmarkCase], catalog: Any) -> tuple[BenchmarkReport, list[str], int]:
    gold = {case.case_id: case.gold_records for case in cases}
    report = evaluate_predictions(cases, gold, catalog)
    problems = []
    if not report.passed or report.exact_case_match_rate != 1:
        problems.append("Gold records did not pass with 100% exact case matches.")
    traps_checked = 0
    for case in cases:
        if case.trap_category is None:
            continue
        traps_checked += 1
        trapped = evaluate_predictions(cases, {**gold, case.case_id: case.trap_records}, catalog)
        case_report = next(result for result in trapped.cases if result.case_id == case.case_id)
        counter = TRAP_COUNTERS[case.trap_category]
        messages = VALIDATOR_TRAP_MESSAGES.get(case.trap_category, ())
        if (
            trapped.passed
            or case_report.exact_match
            or not case_report.failure_counts.get(counter)
            or (messages and not any(
                message in error for error in case_report.validator_errors for message in messages
            ))
        ):
            problems.append(f"{case.case_id} trap did not fail for {case.trap_category}.")
    return report, problems, traps_checked


def _print_report(report: BenchmarkReport, use_json: bool) -> None:
    if use_json:
        data = dict(asdict(report), passed=report.passed, exact_case_match_rate=report.exact_case_match_rate)
        print(json.dumps(data, indent=2, ensure_ascii=False))
        return

    matches = sum(case.exact_match for case in report.cases)
    print(f"{'PASS' if report.passed else 'FAIL'}   Exact cases {matches}/{len(report.cases)} "
          f"({report.exact_case_match_rate:.1%}, minimum {MIN_EXACT_CASE_MATCH_RATE:.0%})")
    for counter in sorted(set(TRAP_COUNTERS.values())):
        print(f"  {counter} = {getattr(report, counter)}")
    for error in report.input_errors:
        print(f"  {error}")
    for case in report.cases:
        if not case.exact_match:
            print(f"  {case.case_id} did not match")
            for counter in sorted(case.failure_counts):
                print(f"    {counter} = {case.failure_counts[counter]}")
            for error in case.validator_errors:
                print(f"    {error}")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--check-gold", action="store_true", help="verify gold records and each isolated trap")
    modes.add_argument("--predictions", type=Path, metavar="PATH", help="score a JSON object keyed by case_id")
    modes.add_argument("--export-prompts", type=Path, metavar="PATH", help="write blinded cases as a JSON array")
    parser.add_argument("--json", action="store_true", help="emit a JSON predictions report")
    args = parser.parse_args(argv)
    if args.json and args.predictions is None:
        parser.error("--json requires --predictions")

    try:
        cases = load_benchmark()
        if args.export_prompts is not None:
            prompts = json.dumps([case.prompt() for case in cases], ensure_ascii=False, indent=2)
            args.export_prompts.write_text(prompts + "\n", encoding="utf-8")
            return 0

        from frontiers import load_curated_problems

        catalog = [row.to_curated_dict() for row in load_curated_problems(HERE / "curated.csv")]
        if args.check_gold:
            report, problems, traps_checked = _check_gold(cases, catalog)
            _print_report(report, use_json=False)
            for problem in problems:
                print(f"FAIL   {problem}")
            if not problems:
                print(f"Rejected {traps_checked}/{traps_checked} isolated traps for their expected failures.")
            return int(bool(problems))

        report = evaluate_predictions(cases, _read_json(args.predictions), catalog)
        _print_report(report, use_json=args.json)
        return int(not report.passed)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
