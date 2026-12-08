"""Validation and projection for the frontier map's sparse evidence index."""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
import re
from typing import Any, Mapping, Sequence

RESULT_REQUIRED = {"type", "id", "case", "claim", "source", "locator", "quote", "check"}
RESULT_KEYS = RESULT_REQUIRED | {"quantity", "direction", "value", "supersedes"}
IMPLICATION_REQUIRED = {"type", "id", "premises", "conclusion", "source", "locator", "quote", "reviewed_by"}
CLAIMS = ("proof", "refutation", "construction", "bound", "obstruction", "flaw")
DIRECTIONS = ("<=", ">=", "=")
POSITIVE_CLAIMS = {"proof", "construction"}
NON_BOUND_CLAIMS = {"obstruction", "flaw"}
_ARXIV = re.compile(r"(?:arxiv:|arxiv\.org/(?:abs|pdf)/|10\.48550/arxiv\.)([^\s?#]+v\d+)(?:\.pdf)?", re.I)
_DOI = re.compile(r"10\.\d{4,9}/[^\s?#]+", re.I)
_SHA = re.compile(r"(?<![0-9a-f])[0-9a-f]{40}(?![0-9a-f])", re.I)
_CHECK = re.compile(r"(?:none|review:\s*\S.*|certificate:[^@#]+@[0-9a-f]{7,40}#[0-9a-f]{64})", re.I)
_INTERVAL = r"\[\s*(-?\d+(?:/[1-9]\d*)?)\s*,\s*(-?\d+(?:/[1-9]\d*)?)\s*\]"
_INTERVAL_RE = re.compile(_INTERVAL)
_NON_BOUND_INTERVAL_PREFIX = re.compile(r"(?:[\w}](?:\(\s*)?|(?:(?<!\w)U|\u222a|\\cup)\s*)$")
_SET_UNION_SUFFIX = re.compile(r"^\s*(?:\u222a|\\cup(?![a-zA-Z])|U(?!\w))")


def _catalog_rows(catalog: Any) -> Mapping[str, Any]:
    if isinstance(catalog, Mapping):
        return catalog
    return {
        row.get("id") if isinstance(row, Mapping) else row: row
        for row in catalog
    }


def _base_case(case: object, catalog_rows: Mapping[str, Any]) -> str:
    if not isinstance(case, str) or not all(part.strip() for part in case.split(":")):
        return ""
    while case:
        if case in catalog_rows:
            return case
        case = case.rpartition(":")[0]
    return ""


def _fraction(value: Any) -> Fraction | None:
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str) and re.fullmatch(r"[+-]?(?:\d+|\d+/[1-9]\d*)", value):
        try:
            return Fraction(value)
        except ValueError:
            return None
    return None


def _source_is_versioned(source: str) -> bool:
    lowered = source.lower()
    if "arxiv" in lowered:
        return bool(_ARXIV.search(source))
    if "github.com" in lowered or "gitlab.com" in lowered or lowered.startswith("repo:"):
        return bool(_SHA.search(source) and re.search(r"(?:/|:)\S+", source))
    return bool(_DOI.fullmatch(source.removeprefix("https://doi.org/")))


def _valid_check(check: object) -> bool:
    return isinstance(check, str) and bool(_CHECK.fullmatch(check))


def _checked(record: Mapping[str, Any]) -> bool:
    check = record.get("check")
    return _valid_check(check) and check.lower() != "none"


@dataclass
class _Bounds:
    lower: Fraction | None = None
    upper: Fraction | None = None
    exact: set[Fraction] = field(default_factory=set)

    def inconsistent(self) -> bool:
        return (
            (self.lower is not None and self.upper is not None and self.lower > self.upper)
            or len(self.exact) > 1
            or any(
                (self.lower is not None and value < self.lower)
                or (self.upper is not None and value > self.upper)
                for value in self.exact
            )
        )


def _flawed_record_ids(records: Sequence[Mapping[str, Any]]) -> set[str]:
    flawed: set[str] = set()
    for record in records:
        if not isinstance(record, Mapping):
            continue
        if record.get("type") != "result" or record.get("claim") != "flaw":
            continue
        if not _checked(record):
            continue
        target = record.get("supersedes")
        if isinstance(target, str) and target and target != record.get("id"):
            flawed.add(target)
    return flawed


def _group_bounds(
    records: Sequence[Mapping[str, Any]],
    *,
    excluded_ids: set[str] | frozenset[str] = frozenset(),
) -> dict[tuple[str, str], _Bounds]:
    grouped: dict[tuple[str, str], _Bounds] = defaultdict(_Bounds)
    for row in records:
        if not isinstance(row, Mapping) or row.get("type") != "result":
            continue
        rec_id = row.get("id")
        if isinstance(rec_id, str) and rec_id in excluded_ids:
            continue
        if row.get("claim") in NON_BOUND_CLAIMS:
            continue
        case, quantity, direction = row.get("case"), row.get("quantity"), row.get("direction")
        value = _fraction(row.get("value"))
        if not isinstance(case, str) or not isinstance(quantity, str) or not quantity:
            continue
        if value is None or direction not in DIRECTIONS:
            continue
        bounds = grouped[case, quantity]
        if direction == ">=":
            bounds.lower = value if bounds.lower is None else max(bounds.lower, value)
        elif direction == "<=":
            bounds.upper = value if bounds.upper is None else min(bounds.upper, value)
        else:
            bounds.exact.add(value)
    return grouped


def validate(
    catalog: Any,
    records: Sequence[Mapping[str, Any]],
    source_texts: Mapping[str, str],
) -> list[str]:
    """Return deterministic validation errors for records and their pinned source text."""
    catalog_rows = _catalog_rows(catalog)
    errors: list[str] = []
    ids: set[str] = set()
    supersedes: list[tuple[int, str]] = []
    for index, record in enumerate(records):
        label = f"record[{index}]"
        if not isinstance(record, Mapping):
            errors.append(f"{label} must be an object")
            continue
        kind = record.get("type")
        if kind == "result":
            required, allowed = RESULT_REQUIRED, RESULT_KEYS
        elif kind == "implication":
            required = allowed = IMPLICATION_REQUIRED
        else:
            errors.append(f"{label} has unknown type {kind!r}")
            continue
        if extra := record.keys() - allowed:
            errors.append(f"{label} has unknown keys {sorted(extra)}")
        if missing := required - record.keys():
            errors.append(f"{label} is missing keys {sorted(missing)}")

        case = record.get("case") if kind == "result" else record.get("conclusion")
        ident = record.get("id")
        prefix = f"{case}:"
        suffix = ident.removeprefix(prefix) if isinstance(ident, str) and ident.startswith(prefix) else ""
        if not re.search(r"[a-z]", suffix, re.I):
            errors.append(f"{label} id must start with its case and identify the statement")
        elif ident in ids:
            errors.append(f"duplicate record id {ident!r}")
        else:
            ids.add(ident)

        refs = [case]
        if kind == "implication":
            premises = record.get("premises")
            if not isinstance(premises, list) or not premises:
                errors.append(f"{label} premises must be a non-empty list")
            else:
                refs.extend(premises)
                if case in premises:
                    errors.append(f"{label} implication self-loop")
            if not isinstance(record.get("reviewed_by"), str) or not record["reviewed_by"].strip():
                errors.append(f"{label} is missing reviewed_by")
        else:
            if record.get("claim") not in CLAIMS:
                errors.append(f"{label} has invalid claim")
            if not _valid_check(record.get("check")):
                errors.append(f"{label} has invalid check")
            if "quantity" in record and (not isinstance(record["quantity"], str) or not record["quantity"].strip()):
                errors.append(f"{label} has invalid quantity")
            if "direction" in record and record["direction"] not in DIRECTIONS:
                errors.append(f"{label} has invalid direction")
            if "value" in record and _fraction(record["value"]) is None:
                errors.append(f"{label} value must be an integer or rational")
            if "value" in record and ("direction" not in record or "quantity" not in record):
                errors.append(f"{label} value requires direction and quantity")
            if "supersedes" in record:
                ref = record["supersedes"]
                if not isinstance(ref, str) or not ref or ref == ident:
                    errors.append(f"{label} has invalid supersedes reference")
                else:
                    supersedes.append((index, ref))
        for ref in refs:
            if not _base_case(ref, catalog_rows):
                errors.append(f"{label} has unknown case reference {ref!r}")

        source = record.get("source")
        if not isinstance(source, str) or not _source_is_versioned(source):
            errors.append(f"{label} source must be versioned")
        for key in ("locator", "quote"):
            if not isinstance(record.get(key), str) or not record[key].strip():
                errors.append(f"{label} has empty {key}")
        if isinstance(source, str) and _source_is_versioned(source):
            source_text = source_texts.get(source)
            if not isinstance(source_text, str) or not source_text:
                errors.append(f"{label} has no supplied source text")
            elif isinstance(record.get("quote"), str) and record["quote"] not in source_text:
                errors.append(f"{label} quote is absent from supplied source text")

    for index, ref in supersedes:
        if ref not in ids:
            errors.append(f"record[{index}] has dangling supersedes reference {ref!r}")
    flawed_ids = _flawed_record_ids(records)
    for (case, quantity), bounds in sorted(_group_bounds(records, excluded_ids=flawed_ids).items()):
        if bounds.inconsistent():
            errors.append(f"inconsistent bounds for {case!r}, {quantity!r}")
    return errors


def _interval_endpoints(match: re.Match[str] | None) -> tuple[Fraction, Fraction] | None:
    if match is None:
        return None
    lower, upper = map(Fraction, match.groups())
    return lower, upper


def _is_bound_interval(boundary: str, match: re.Match[str]) -> bool:
    prefix = boundary[:match.start()]
    suffix = boundary[match.end():]
    return not (_NON_BOUND_INTERVAL_PREFIX.search(prefix) or _SET_UNION_SUFFIX.match(suffix))


def _boundary_interval(
    case: str,
    quantity: str,
    catalog_rows: Mapping[str, Any],
) -> tuple[Fraction, Fraction] | None:
    base = _base_case(case, catalog_rows)
    row = catalog_rows.get(base)
    if not isinstance(row, Mapping):
        return None
    status = row.get("status")
    if isinstance(status, str) and status.strip().lower() == "settled":
        return None
    boundary = str(row.get("boundary") or "")
    scope = case.removeprefix(base).removeprefix(":")
    if scope and ":" in scope:
        return None
    if zarankiewicz := re.fullmatch(r"z\(\s*(\d+)\s*,\s*(\d+)\s*;\s*(\d+)\s*,\s*(\d+)\s*\)", quantity, re.I):
        m, n, s, t = zarankiewicz.groups()
        if not scope or scope == f"dimensions={m}x{n},k={s},{t}":
            match = re.search(
                rf"z\s*\(\s*{m}\s*,\s*{n}\s*;\s*{s}\s*,\s*{t}\s*\)\s*(?:in|=)?\s*{_INTERVAL}",
                boundary, re.I,
            )
            return _interval_endpoints(match)
        return None
    if case != base or "z(" in quantity.lower():
        return None
    for match in _INTERVAL_RE.finditer(boundary):
        if _is_bound_interval(boundary, match):
            return _interval_endpoints(match)
    return None


def project(catalog: Any, records: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Project checked outcomes and implications with independently checked premises."""
    catalog_rows = _catalog_rows(catalog)

    def new_case() -> dict[str, Any]:
        return {
            "checked_results": [],
            "obstructions": [],
            "flaws": [],
            "incoming_implications": [],
            "outgoing_implications": [],
            "grounded": [],
        }

    flawed_ids = _flawed_record_ids(records)
    cases = defaultdict(new_case)
    outcomes: dict[str, set[str]] = defaultdict(set)
    refuted: set[str] = set()
    checked = []
    implications = []
    for record in records:
        if record["type"] == "result":
            case = record["case"]
            is_checked = _checked(record)
            is_flawed = record["id"] in flawed_ids
            entry = dict(record, checked=is_checked)
            if is_flawed:
                entry["flawed"] = True
            cases[case]["checked_results"].append(entry)
            if is_checked and not is_flawed:
                checked.append(record)
                claim = record["claim"]
                if claim in POSITIVE_CLAIMS:
                    outcomes[case].add(claim)
                elif claim == "refutation":
                    refuted.add(case)
                elif claim == "obstruction":
                    cases[case]["obstructions"].append(dict(entry))
                elif claim == "flaw":
                    cases[case]["flaws"].append(dict(entry))
        else:
            implication_entry = dict(record)
            if record["id"] in flawed_ids:
                implication_entry["flawed"] = True
            implications.append(implication_entry)
            cases[record["conclusion"]]["incoming_implications"].append(record["id"])
            for premise in record["premises"]:
                cases[premise]["outgoing_implications"].append(record["id"])

    contradictions = {
        (case, quantity)
        for (case, quantity), bounds in _group_bounds(records, excluded_ids=flawed_ids).items()
        if bounds.inconsistent()
    }
    contradictions.update((case, "") for case in refuted & outcomes.keys())
    blocked_cases = refuted | {case for case, _ in contradictions}
    for case in blocked_cases:
        outcomes.pop(case, None)

    checked_premises = set(outcomes)
    for implication in implications:
        if implication["id"] in flawed_ids:
            continue
        conclusion = implication["conclusion"]
        premises = implication["premises"]
        if conclusion not in blocked_cases and premises and checked_premises.issuperset(premises):
            outcomes[conclusion].add("implication")

    boundary_mismatches = []
    for (case, quantity), bounds in sorted(_group_bounds(checked, excluded_ids=flawed_ids).items()):
        if case in blocked_cases:
            continue
        interval = _boundary_interval(case, quantity, catalog_rows)
        if interval is None:
            continue
        stated_lower, stated_upper = interval
        if (
            (bounds.lower is not None and bounds.lower > stated_upper)
            or (bounds.upper is not None and bounds.upper < stated_lower)
            or any(not stated_lower <= value <= stated_upper for value in bounds.exact)
        ):
            boundary_mismatches.append({"case": case, "quantity": quantity})

    for case, row in cases.items():
        row["grounded"] = sorted(outcomes.get(case, ()))
        row["incoming_implications"].sort()
        row["outgoing_implications"].sort()
    return {
        "boundary_mismatches": boundary_mismatches,
        "cases": dict(sorted(cases.items())),
        "contradictions": [{"case": case, "quantity": quantity} for case, quantity in sorted(contradictions)],
        "flawed_records": sorted(flawed_ids),
        "implications": implications,
    }
