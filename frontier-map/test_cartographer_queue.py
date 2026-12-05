from __future__ import annotations

import ast
import csv
import dataclasses
import datetime
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from cartographer_queue import (
    RESPONSIBILITY_KINDS,
    CartographerAgenda,
    QueueItem,
    agenda_to_dict,
    build_cartographer_agenda,
    format_agenda_markdown,
    main,
)

CURATED_HEADER = (
    "id",
    "title",
    "field",
    "tier",
    "status",
    "verification",
    "attention",
    "boundary",
    "evidence",
    "evidence_date",
    "verified_at",
    "source_url",
    "watch_query",
    "aliases",
)

PROBLEMS_HEADER = (
    "id",
    "drift",
    "drift_hits",
)

LANDSCAPE_HEADER = (
    "field_code",
    "field_name",
    "total_problems",
    "curated_count",
    "coverage_tier",
)

FIXED_TODAY = datetime.date(2026, 12, 5)


def _write_csv(path: Path, fieldnames: tuple[str, ...], rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(fieldnames), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({key: row.get(key, "") for key in fieldnames})


def _write_jsonl(path: Path, records: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = [json.dumps(record) for record in records]
    path.write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8")


def _curated_row(**overrides: str) -> dict[str, str]:
    base = {
        "id": "alpha-problem",
        "title": "Alpha Problem",
        "field": "math.CO",
        "tier": "frontier",
        "status": "open",
        "verification": "paper",
        "attention": "quiet",
        "boundary": "Open for all n >= 5",
        "evidence": "Baseline published paper.",
        "evidence_date": "2026-10-01",
        "verified_at": "2026-12-03",
        "source_url": "https://arxiv.org/abs/2610.00001",
        "watch_query": '"alpha problem"',
        "aliases": "",
    }
    base.update(overrides)
    return base


def _result_record(
    case: str,
    *,
    claim: str = "bound",
    source: str = "https://arxiv.org/abs/2610.00001v1",
    record_id: str | None = None,
) -> dict[str, Any]:
    return {
        "type": "result",
        "id": record_id or f"{case}:claim-1",
        "case": case,
        "claim": claim,
        "source": source,
        "locator": "Theorem 1",
        "quote": "Sample quote.",
        "check": "review:unit-test",
    }


def _implication_record(
    premises: list[str],
    conclusion: str,
    *,
    record_id: str | None = None,
) -> dict[str, Any]:
    return {
        "type": "implication",
        "id": record_id or f"{conclusion}:implied-by-premise",
        "premises": premises,
        "conclusion": conclusion,
        "source": "https://arxiv.org/abs/2610.00002v1",
        "locator": "Proposition 2",
        "quote": "Premise implies conclusion.",
        "reviewed_by": "unit-test",
    }


class TruthBoundaryQueueTests(unittest.TestCase):
    def test_surfaces_moved_claimed_unverified_and_stale_with_priority_order(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [
                    _curated_row(id="z-millennium-moved", tier="millennium", status="open"),
                    _curated_row(id="a-frontier-moved", tier="frontier", status="open"),
                    _curated_row(id="m-settled-moved", tier="landmark", status="settled"),
                    _curated_row(id="c-claimed-row", tier="frontier", status="claimed"),
                    _curated_row(id="u-unverified-row", tier="frontier", status="open", verification="unverified"),
                    _curated_row(
                        id="s-stale-landmark",
                        tier="landmark",
                        status="bounded",
                        verified_at="2026-10-01",
                    ),
                    _curated_row(
                        id="s-invalid-date-landmark",
                        tier="landmark",
                        status="open",
                        verified_at="not-a-date",
                    ),
                    _curated_row(
                        id="f-stale-frontier",
                        tier="frontier",
                        status="open",
                        verified_at="2025-01-01",
                    ),
                    _curated_row(
                        id="f-boundary-fresh-landmark",
                        tier="landmark",
                        status="open",
                        verified_at="2026-11-05",
                    ),
                ],
            )
            _write_csv(
                root / "frontier-map" / "data" / "problems.csv",
                PROBLEMS_HEADER,
                [
                    {"id": "z-millennium-moved", "drift": "moved", "drift_hits": "4"},
                    {"id": "a-frontier-moved", "drift": "moved", "drift_hits": "1"},
                    {"id": "m-settled-moved", "drift": "moved", "drift_hits": "9"},
                    {"id": "c-claimed-row", "drift": "current", "drift_hits": "0"},
                ],
            )

            agenda = build_cartographer_agenda(
                repo_root=root,
                today=FIXED_TODAY,
                freshness_days=30,
            )
            items = agenda.items_by_responsibility["truth_boundary"]
            by_id = {item.target_id: item for item in items}

            self.assertEqual(
                [item.target_id for item in items],
                [
                    "z-millennium-moved",
                    "a-frontier-moved",
                    "c-claimed-row",
                    "u-unverified-row",
                    "s-invalid-date-landmark",
                    "s-stale-landmark",
                ],
            )
            self.assertEqual(by_id["z-millennium-moved"].priority, 1)
            self.assertEqual(by_id["a-frontier-moved"].priority, 2)
            self.assertEqual(by_id["c-claimed-row"].priority, 3)
            self.assertEqual(by_id["u-unverified-row"].priority, 3)
            self.assertEqual(by_id["s-stale-landmark"].priority, 4)
            self.assertEqual(by_id["s-invalid-date-landmark"].priority, 4)
            self.assertNotIn("m-settled-moved", by_id)
            self.assertNotIn("f-stale-frontier", by_id)
            self.assertNotIn("f-boundary-fresh-landmark", by_id)
            self.assertEqual(
                items,
                sorted(items, key=lambda item: (item.priority, item.target_id, item.reason)),
            )

    def test_resolving_drift_claim_and_freshness_clears_truth_boundary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_path = root / "frontier-map" / "curated.csv"
            problems_path = root / "frontier-map" / "data" / "problems.csv"
            _write_csv(
                curated_path,
                CURATED_HEADER,
                [
                    _curated_row(
                        id="target-prob",
                        tier="landmark",
                        status="claimed",
                        verification="unverified",
                        verified_at="2026-09-01",
                    )
                ],
            )
            _write_csv(
                problems_path,
                PROBLEMS_HEADER,
                [{"id": "target-prob", "drift": "moved", "drift_hits": "2"}],
            )

            before = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(before.summary["truth_boundary"], 1)
            self.assertEqual(before.items_by_responsibility["truth_boundary"][0].priority, 1)

            _write_csv(
                problems_path,
                PROBLEMS_HEADER,
                [{"id": "target-prob", "drift": "current", "drift_hits": "0"}],
            )
            partial = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(partial.summary["truth_boundary"], 1)
            self.assertEqual(partial.items_by_responsibility["truth_boundary"][0].priority, 3)

            _write_csv(
                curated_path,
                CURATED_HEADER,
                [
                    _curated_row(
                        id="target-prob",
                        tier="landmark",
                        status="open",
                        verification="paper",
                        verified_at="2026-12-05",
                    )
                ],
            )

            after = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(after.summary["truth_boundary"], 0)
            self.assertEqual(after.items_by_responsibility["truth_boundary"], [])


class NegativeKnowledgeQueueTests(unittest.TestCase):
    def test_surfaces_unlinked_prior_work_notes_and_prose_only_gate_holds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pw_dir = root / "mining" / "prior-work"
            pw_dir.mkdir(parents=True)
            (pw_dir / "README.md").write_text("# Ignore readme\n", encoding="utf-8")
            (pw_dir / "registered-note.md").write_text("# Registered\n", encoding="utf-8")
            (pw_dir / "unregistered-note.md").write_text("# Unregistered\n", encoding="utf-8")
            (pw_dir / "linked-via-source.md").write_text("# Linked by URL\n", encoding="utf-8")
            (pw_dir / "linked-via-obstruction.md").write_text("# Linked by claim\n", encoding="utf-8")

            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [
                    _curated_row(
                        id="registered-note",
                        evidence="Recorded GATE HOLD obstruction in mining/prior-work/registered-note.md.",
                    ),
                    _curated_row(
                        id="linked-via-obstruction",
                        evidence="First-pass obstruction recorded.",
                    ),
                    _curated_row(
                        id="prose-gate-hold",
                        evidence="Truth Mines GATE HOLD (Dec 2026): blocked by rank barrier.",
                    ),
                    _curated_row(
                        id="prose-flaw",
                        evidence="Primary audit found a flaw in Lemma 3.",
                    ),
                    _curated_row(
                        id="prose-already-modeled",
                        evidence="Contains GATE HOLD note, already backed by evidence.jsonl.",
                    ),
                    _curated_row(
                        id="identifier-only-script",
                        evidence="Verified by verify.py and check_obstructions.py under -O.",
                    ),
                ],
            )
            _write_jsonl(
                root / "frontier-map" / "evidence.jsonl",
                [
                    _result_record(
                        "prose-already-modeled",
                        claim="bound",
                        source="https://github.com/org/repo/blob/0123456789abcdef0123456789abcdef01234567/mining/prior-work/linked-via-source.md",
                    ),
                    _result_record(
                        "linked-via-obstruction:route-1",
                        claim="obstruction",
                        source="https://arxiv.org/abs/2611.00001v1",
                    ),
                ],
            )

            agenda = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            items = agenda.items_by_responsibility["negative_knowledge"]
            by_id = {item.target_id: item for item in items}

            self.assertEqual(
                [(item.priority, item.target_id) for item in items],
                [
                    (1, "registered-note"),
                    (1, "unregistered-note"),
                    (2, "prose-flaw"),
                    (2, "prose-gate-hold"),
                ],
            )
            self.assertIn("curated row: registered-note", by_id["registered-note"].reason)
            self.assertEqual(by_id["registered-note"].source_path, "mining/prior-work/registered-note.md")
            self.assertIn("no row in curated.csv", by_id["unregistered-note"].reason)
            self.assertIn("curated.csv", by_id["unregistered-note"].action)
            self.assertIn("evidence.jsonl", by_id["unregistered-note"].action)
            self.assertEqual(by_id["prose-gate-hold"].source_path, "frontier-map/curated.csv")
            self.assertNotIn("README", by_id)
            self.assertNotIn("linked-via-source", by_id)
            self.assertNotIn("linked-via-obstruction", by_id)
            self.assertNotIn("prose-already-modeled", by_id)
            self.assertNotIn("identifier-only-script", by_id)
            self.assertEqual(agenda.summary["prior_work_notes_total"], 4)

    def test_resolving_prior_work_note_with_obstruction_record_removes_it(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pw_dir = root / "mining" / "prior-work"
            pw_dir.mkdir(parents=True)
            (pw_dir / "foo.md").write_text("# Obstruction on foo\n", encoding="utf-8")
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [_curated_row(id="foo", evidence="GATE HOLD recorded in mining/prior-work/foo.md.")],
            )

            before = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(
                [item.target_id for item in before.items_by_responsibility["negative_knowledge"]],
                ["foo"],
            )

            _write_jsonl(
                root / "frontier-map" / "evidence.jsonl",
                [
                    _result_record(
                        "foo:first-pass-route",
                        claim="obstruction",
                        source="https://github.com/org/repo/blob/0123456789abcdef0123456789abcdef01234567/mining/prior-work/foo.md",
                    )
                ],
            )

            after = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(after.items_by_responsibility["negative_knowledge"], [])
            self.assertEqual(after.summary["negative_knowledge"], 0)
            self.assertEqual(after.summary["negative_evidence_problems"], 1)

    def test_alias_matched_prior_work_note_and_prose_hold_resolve_via_flaw_record(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pw_dir = root / "mining" / "prior-work"
            pw_dir.mkdir(parents=True)
            (pw_dir / "alias-slug.md").write_text("# Alias note\n", encoding="utf-8")
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [
                    _curated_row(id="canonical-problem", aliases="alias-slug; other-alias"),
                    _curated_row(id="prose-only-hold", evidence="GATE HOLD: missing bound."),
                ],
            )

            before = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            before_items = {
                item.target_id: item
                for item in before.items_by_responsibility["negative_knowledge"]
            }
            self.assertEqual(set(before_items.keys()), {"alias-slug", "prose-only-hold"})
            self.assertIn("curated row: canonical-problem", before_items["alias-slug"].reason)

            _write_jsonl(
                root / "frontier-map" / "evidence.jsonl",
                [
                    _result_record(
                        "canonical-problem:lemma-2",
                        claim="flaw",
                        source="https://arxiv.org/abs/2611.00009v1",
                    ),
                    _result_record(
                        "prose-only-hold:barrier",
                        claim="obstruction",
                        source="https://arxiv.org/abs/2611.00010v1",
                    ),
                ],
            )

            after = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(after.items_by_responsibility["negative_knowledge"], [])
            self.assertEqual(after.summary["negative_evidence_problems"], 2)


class ImplicationGraphQueueTests(unittest.TestCase):
    def test_surfaces_modeled_ours_and_high_tier_without_implications_and_resolves_when_linked(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [
                    _curated_row(id="ours-modeled", tier="frontier", attention="ours"),
                    _curated_row(id="landmark-modeled", tier="landmark", attention="active"),
                    _curated_row(id="millennium-unmodeled", tier="millennium", attention="quiet"),
                    _curated_row(id="frontier-other-modeled", tier="frontier", attention="active"),
                ],
            )
            evidence_path = root / "frontier-map" / "evidence.jsonl"
            _write_jsonl(
                evidence_path,
                [
                    _result_record("ours-modeled:case-a", claim="proof"),
                    _result_record("landmark-modeled:case-b", claim="bound"),
                    _result_record("frontier-other-modeled", claim="bound"),
                ],
            )

            before = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(
                [item.target_id for item in before.items_by_responsibility["implication_graph"]],
                ["landmark-modeled", "ours-modeled"],
            )
            self.assertEqual(before.summary["implication_edges_total"], 0)
            self.assertEqual(before.summary["problems_with_results"], 3)
            self.assertEqual(before.summary["problems_with_implications"], 0)

            _write_jsonl(
                evidence_path,
                [
                    _result_record("ours-modeled:case-a", claim="proof"),
                    _result_record("landmark-modeled:case-b", claim="bound"),
                    _result_record("frontier-other-modeled", claim="bound"),
                    _implication_record(
                        premises=["ours-modeled:case-a"],
                        conclusion="landmark-modeled:case-b",
                    ),
                ],
            )

            after = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(after.items_by_responsibility["implication_graph"], [])
            self.assertEqual(after.summary["implication_graph"], 0)
            self.assertEqual(after.summary["implication_edges_total"], 1)
            self.assertEqual(after.summary["problems_with_results"], 3)
            self.assertEqual(after.summary["problems_with_implications"], 2)


class EditorialConsistencyQueueTests(unittest.TestCase):
    def test_surfaces_unpromoted_ours_blind_spots_and_metadata_inconsistencies_and_skips_low_tier_padding(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_path = root / "frontier-map" / "curated.csv"
            landscape_path = root / "frontier-map" / "data" / "landscape.csv"
            evidence_path = root / "frontier-map" / "evidence.jsonl"

            initial_rows = [
                _curated_row(
                    id="ours-fast-landed",
                    field="math.CO",
                    tier="frontier",
                    attention="ours",
                    evidence_date="2026-12-05",
                    verified_at="2026-12-03",
                    source_url="",
                ),
                _curated_row(
                    id="ours-already-promoted",
                    field="math.CO",
                    tier="frontier",
                    attention="ours",
                    evidence_date="2026-12-01",
                    verified_at="2026-12-03",
                ),
                _curated_row(
                    id="low-tier-row-1",
                    field="math.KT",
                    tier="frontier",
                    attention="quiet",
                ),
                _curated_row(
                    id="low-tier-row-2",
                    field="math.KT",
                    tier="frontier",
                    attention="quiet",
                ),
            ]
            _write_csv(curated_path, CURATED_HEADER, initial_rows)
            _write_csv(
                landscape_path,
                LANDSCAPE_HEADER,
                [
                    {
                        "field_code": "math.CO",
                        "field_name": "Combinatorics",
                        "total_problems": "20",
                        "curated_count": "2",
                        "coverage_tier": "high",
                    },
                    {
                        "field_code": "math.KT",
                        "field_name": "K-Theory",
                        "total_problems": "2",
                        "curated_count": "2",
                        "coverage_tier": "low",
                    },
                    {
                        "field_code": "math.QA",
                        "field_name": "Quantum Algebra",
                        "total_problems": "0",
                        "curated_count": "0",
                        "coverage_tier": "blind_spot",
                    },
                    {
                        "field_code": "math.ST",
                        "field_name": "Statistics Theory",
                        "total_problems": "5",
                        "curated_count": "0",
                        "coverage_tier": "medium",
                    },
                ],
            )
            _write_jsonl(
                evidence_path,
                [_result_record("ours-already-promoted", claim="proof")],
            )

            before = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            items = before.items_by_responsibility["editorial_consistency"]
            self.assertEqual(
                [(item.priority, item.target_id) for item in items],
                [
                    (1, "ours-fast-landed"),
                    (2, "math.QA"),
                    (2, "math.ST"),
                    (3, "ours-fast-landed"),
                ],
            )
            self.assertNotIn("math.KT", {item.target_id for item in items})
            self.assertIn("coverage_tier=blind_spot", items[1].reason)
            self.assertIn("curated_count=0", items[1].reason)
            self.assertIn("curated_count=0", items[2].reason)
            self.assertIn("older than evidence_date", items[3].reason)
            self.assertIn("missing source_url", items[3].reason)

            with_qa_row = [
                *initial_rows,
                _curated_row(
                    id="qa-first-row",
                    field="math.QA",
                    tier="frontier",
                    attention="quiet",
                ),
            ]
            _write_csv(curated_path, CURATED_HEADER, with_qa_row)
            mid = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            mid_p2 = {
                item.target_id: item
                for item in mid.items_by_responsibility["editorial_consistency"]
                if item.priority == 2
            }
            self.assertIn("math.QA", mid_p2)
            self.assertEqual(mid_p2["math.QA"].reason, "landscape coverage_tier=blind_spot")

            resolved_rows = [
                _curated_row(
                    id="ours-fast-landed",
                    field="math.CO",
                    tier="frontier",
                    attention="ours",
                    evidence_date="2026-12-05",
                    verified_at="2026-12-05",
                    source_url="https://github.com/org/repo/tree/main/experiments/foo",
                ),
                _curated_row(
                    id="ours-already-promoted",
                    field="math.CO",
                    tier="frontier",
                    attention="ours",
                    evidence_date="2026-12-01",
                    verified_at="2026-12-03",
                ),
                _curated_row(
                    id="low-tier-row-1",
                    field="math.KT",
                    tier="frontier",
                    attention="quiet",
                ),
                _curated_row(
                    id="low-tier-row-2",
                    field="math.KT",
                    tier="frontier",
                    attention="quiet",
                ),
                _curated_row(
                    id="qa-first-row",
                    field="math.QA",
                    tier="frontier",
                    attention="quiet",
                ),
                _curated_row(
                    id="st-first-row",
                    field="math.ST",
                    tier="frontier",
                    attention="quiet",
                ),
            ]
            _write_csv(curated_path, CURATED_HEADER, resolved_rows)
            _write_csv(
                landscape_path,
                LANDSCAPE_HEADER,
                [
                    {
                        "field_code": code,
                        "field_name": code,
                        "total_problems": "2",
                        "curated_count": "1",
                        "coverage_tier": "low",
                    }
                    for code in ("math.CO", "math.KT", "math.QA", "math.ST")
                ],
            )
            _write_jsonl(
                evidence_path,
                [
                    _result_record("ours-already-promoted", claim="proof"),
                    _result_record("ours-fast-landed", claim="proof"),
                ],
            )

            after = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertEqual(after.items_by_responsibility["editorial_consistency"], [])
            self.assertEqual(after.summary["editorial_consistency"], 0)


class BoundaryAndCliTests(unittest.TestCase):
    def test_optional_files_absent_and_frozen_models(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [_curated_row(id="co-frontier", field="math.CO", tier="frontier")],
            )
            agenda = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            self.assertIsInstance(agenda, CartographerAgenda)
            self.assertEqual(agenda.generated_at, "2026-12-05")
            self.assertEqual(agenda.summary["total_items"], 0)
            with self.assertRaises(dataclasses.FrozenInstanceError):
                setattr(agenda, "generated_at", "2026-12-06")
            sample_item = QueueItem(
                responsibility="truth_boundary",
                priority=1,
                target_id="x",
                reason="r",
                action="a",
            )
            with self.assertRaises(dataclasses.FrozenInstanceError):
                setattr(sample_item, "priority", 2)

    def test_rejects_malformed_jsonl_and_invalid_parameters(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [_curated_row(id="p1")],
            )
            (root / "frontier-map" / "evidence.jsonl").write_text("{not-json\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)

            (root / "frontier-map" / "evidence.jsonl").write_text("", encoding="utf-8")
            with self.assertRaises(ValueError):
                build_cartographer_agenda(repo_root=root, today=FIXED_TODAY, freshness_days=-1)

            agenda = build_cartographer_agenda(repo_root=root, today=FIXED_TODAY)
            with self.assertRaises(ValueError):
                agenda_to_dict(agenda, limit=-1)
            with self.assertRaises(ValueError):
                format_agenda_markdown(agenda, responsibilities=["not_a_kind"])

    def test_cli_json_responsibility_and_limit_flags(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_csv(
                root / "frontier-map" / "curated.csv",
                CURATED_HEADER,
                [
                    _curated_row(id="a-claimed", status="claimed"),
                    _curated_row(id="b-claimed", status="claimed"),
                    _curated_row(id="c-ours", attention="ours"),
                ],
            )
            pw_dir = root / "mining" / "prior-work"
            pw_dir.mkdir(parents=True)
            (pw_dir / "note-one.md").write_text("# one\n", encoding="utf-8")
            (pw_dir / "note-two.md").write_text("# two\n", encoding="utf-8")

            json_out = io.StringIO()
            with redirect_stdout(json_out):
                code = main(
                    [
                        "--repo-root",
                        str(root),
                        "--responsibility",
                        "negative_knowledge",
                        "--responsibility",
                        "truth_boundary",
                        "--limit",
                        "1",
                        "--json",
                    ]
                )
            self.assertEqual(code, 0)
            payload = json.loads(json_out.getvalue())
            self.assertEqual(
                list(payload["items_by_responsibility"].keys()),
                ["truth_boundary", "negative_knowledge"],
            )
            self.assertEqual(len(payload["items_by_responsibility"]["truth_boundary"]), 1)
            self.assertEqual(len(payload["items_by_responsibility"]["negative_knowledge"]), 1)
            self.assertEqual(payload["summary"]["truth_boundary"], 2)
            self.assertEqual(payload["summary"]["negative_knowledge"], 2)

            md_unlimited = io.StringIO()
            with redirect_stdout(md_unlimited):
                code = main(
                    [
                        "--repo-root",
                        str(root),
                        "--responsibility",
                        "negative_knowledge",
                        "--limit",
                        "0",
                    ]
                )
            self.assertEqual(code, 0)
            rendered = md_unlimited.getvalue()
            self.assertIn("`note-one`", rendered)
            self.assertIn("`note-two`", rendered)
            self.assertNotIn("pass `--limit 0`", rendered)

            md_limited = io.StringIO()
            with redirect_stdout(md_limited):
                code = main(
                    [
                        "--repo-root",
                        str(root),
                        "--responsibility",
                        "negative_knowledge",
                        "--limit",
                        "1",
                    ]
                )
            self.assertEqual(code, 0)
            self.assertIn("Showing 1 of 2 items", md_limited.getvalue())

    def test_cartographer_queue_module_has_no_bare_asserts(self) -> None:
        source = (HERE / "cartographer_queue.py").read_text(encoding="utf-8")
        tree = ast.parse(source, filename="cartographer_queue.py")
        assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_lines, [])


class LiveRepoSmokeTests(unittest.TestCase):
    def test_live_repo_agenda_and_cli_smoke(self) -> None:
        agenda = build_cartographer_agenda(repo_root=REPO_ROOT, today=FIXED_TODAY)
        self.assertEqual(tuple(agenda.items_by_responsibility.keys()), RESPONSIBILITY_KINDS)
        self.assertGreater(agenda.summary["curated_total"], 0)
        self.assertGreaterEqual(agenda.summary["implication_edges_total"], 0)
        self.assertGreaterEqual(agenda.summary["problems_with_results"], 0)
        self.assertGreaterEqual(agenda.summary["problems_with_implications"], 0)
        for kind in RESPONSIBILITY_KINDS:
            items = agenda.items_by_responsibility[kind]
            self.assertEqual(agenda.summary[kind], len(items))
            self.assertEqual(
                items,
                sorted(items, key=lambda item: (item.priority, item.target_id, item.reason)),
            )

        md_out = io.StringIO()
        with redirect_stdout(md_out):
            rc_md = main(["--repo-root", str(REPO_ROOT), "--limit", "5"])
        self.assertEqual(rc_md, 0)
        self.assertIn("# Cartographer queue", md_out.getvalue())

        json_out = io.StringIO()
        with redirect_stdout(json_out):
            rc_json = main(["--repo-root", str(REPO_ROOT), "--json", "--limit", "3"])
        self.assertEqual(rc_json, 0)
        parsed = json.loads(json_out.getvalue())
        self.assertEqual(set(parsed["items_by_responsibility"].keys()), set(RESPONSIBILITY_KINDS))
        for kind in RESPONSIBILITY_KINDS:
            self.assertLessEqual(len(parsed["items_by_responsibility"][kind]), 3)


if __name__ == "__main__":
    unittest.main()
