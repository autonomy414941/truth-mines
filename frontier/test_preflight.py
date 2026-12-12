"""Behavior tests for frontier/preflight.py."""
from __future__ import annotations

import csv
import dataclasses
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from preflight import (
    LocalArtifact,
    PreflightReport,
    ProblemMatch,
    fold_text,
    format_markdown,
    main,
    parse_frontier_note,
    run_preflight,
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
    "title",
    "field",
    "tier",
    "status",
    "attention",
    "boundary",
    "evidence",
    "drift",
    "drift_hits",
    "drift_note",
    "truth_mines_path",
)


def _write_csv(path: Path, fieldnames: tuple[str, ...], rows: list[dict[str, str]]) -> None:
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(fieldnames), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({key: row.get(key, "") for key in fieldnames})


def _curated_row(**overrides: str) -> dict[str, str]:
    base = {
        "id": "alpha-conjecture",
        "title": "Alpha Conjecture",
        "field": "math.CO",
        "tier": "frontier",
        "status": "open",
        "verification": "paper",
        "attention": "quiet",
        "boundary": "Open for all n >= 5",
        "evidence": "Baseline paper.",
        "evidence_date": "2024-06-01",
        "verified_at": "2026-12-05",
        "source_url": "https://arxiv.org/abs/2406.00001",
        "watch_query": '"alpha conjecture"',
        "aliases": "",
    }
    base.update(overrides)
    return base


def _evidence_record(
    case: str,
    name: str,
    claim: str = "bound",
    check: str = "review:test",
    **extra: object,
) -> dict[str, object]:
    return {
        "type": "result",
        "id": f"{case}:{name}",
        "case": case,
        "claim": claim,
        "source": "10.1234/example",
        "locator": "Theorem 1",
        "quote": f"Exact quote for {name}.",
        "check": check,
        **extra,
    }


def _write_jsonl(path: Path, records: list[dict[str, object]]) -> None:
    path.write_text(
        "".join(json.dumps(rec) + "\n" for rec in records),
        encoding="utf-8",
    )


class MatchingAndFoldingTests(unittest.TestCase):
    def test_diacritic_case_alias_and_exact_id_matching_with_curated_priority(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            evidence_path = root / "evidence.jsonl"
            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(
                        id="krzyz-conjecture",
                        title="Krzyż Coefficient Conjecture",
                        aliases="krzyz-bound; bounded nonvanishing",
                        tier="landmark",
                    ),
                    _curated_row(
                        id="erdos-szekeres-cups",
                        title="Erdős–Szekeres Convex Polygon Problem",
                        aliases="happy-ending-problem",
                        tier="frontier",
                    ),
                ],
            )
            _write_csv(
                problems,
                PROBLEMS_HEADER,
                [
                    {
                        "id": "krzyz-conjecture",
                        "drift": "current",
                        "drift_hits": "0",
                    },
                    {
                        "id": "Catalog.KrzyzVariant",
                        "title": "Krzyz Variant in External Catalog",
                        "field": "math.CV",
                        "tier": "catalog",
                        "status": "settled",
                        "drift": "unchecked",
                        "drift_hits": "0",
                    },
                ],
            )
            _write_jsonl(evidence_path, [])

            self.assertEqual(fold_text("Erdős–Szekeres / Krzyż"), "erdos-szekeres / krzyz")

            # Diacritic-folded query matches both curated and catalog rows, ranking curated first.
            report = run_preflight(
                ["Krzyż"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertIsInstance(report, PreflightReport)
            self.assertEqual([m.id for m in report.matches], ["krzyz-conjecture", "Catalog.KrzyzVariant"])
            self.assertTrue(report.matches[0].is_curated)
            self.assertFalse(report.matches[1].is_curated)
            # Catalog-only settled row does NOT mark the curated report as settled.
            self.assertFalse(report.has_settled)

            # Exact alias lookup and diacritic-free query match Erdős–Szekeres.
            by_alias = run_preflight(
                ["happy-ending-problem"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual([m.id for m in by_alias.matches], ["erdos-szekeres-cups"])
            self.assertEqual(by_alias.matches[0].match_reason, "exact_alias")

            # --id performs exact ID/alias lookup only, ignoring substring matches.
            by_id = run_preflight(
                (),
                ids=["KRZYZ-CONJECTURE"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual([m.id for m in by_id.matches], ["krzyz-conjecture"])
            self.assertEqual(by_id.matches[0].match_reason, "exact_id")

            # Dataclasses are immutable.
            with self.assertRaises(dataclasses.FrozenInstanceError):
                report.has_settled = True  # type: ignore[misc]
            with self.assertRaises(dataclasses.FrozenInstanceError):
                report.matches[0].status = "settled"  # type: ignore[misc]

            with self.assertRaises(ValueError):
                run_preflight(["krzyz"], curated_path=curated, problems_path=problems, limit=-1)


class EvidenceAndArtifactsTests(unittest.TestCase):
    def test_attaches_scoped_evidence_flaws_obstructions_and_local_artifacts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            evidence_path = root / "evidence.jsonl"

            (root / "experiments" / "beta-experiment").mkdir(parents=True)
            (root / "experiments" / "beta-experiment" / "README.md").write_text(
                "# Beta Experiment Notes\n\nDetails.\n",
                encoding="utf-8",
            )
            (root / "TruthMines" / "BetaExperiment").mkdir(parents=True)
            (root / "TruthMines" / "BetaExperiment" / "Main.lean").write_text(
                "-- lean\n",
                encoding="utf-8",
            )
            (root / "TruthMines" / "StandaloneWidget.lean").write_text(
                "-- lean\n",
                encoding="utf-8",
            )
            (root / "frontier" / "notes").mkdir(parents=True)
            (root / "frontier" / "notes" / "beta-problem.md").write_text(
                "---\nstatus: active\n---\n\n"
                "# Beta Problem Note\n\n"
                "Intro text.\n\n"
                "## Verified obstructions for first-pass approaches\n\n"
                "- **First obstruction.** Fails on\n"
                "  arrowhead matrices.\n"
                "- **Second obstruction.** Vanishes identically.\n\n"
                "## Next Section\n\n"
                "- Not an obstruction bullet.\n",
                encoding="utf-8",
            )
            (root / "frontier" / "notes" / "orphan-hold.md").write_text(
                "# Orphan Hold Note\n\nNo obstructions section here.\n",
                encoding="utf-8",
            )

            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(
                        id="beta-problem",
                        title="Beta Problem",
                        status="bounded",
                        aliases="beta-experiment",
                    ),
                ],
            )
            _write_csv(
                problems,
                PROBLEMS_HEADER,
                [
                    {
                        "id": "beta-problem",
                        "drift": "moved",
                        "drift_hits": "2",
                        "drift_note": "2026-11-01: New preprint",
                        "truth_mines_path": "experiments/beta-experiment",
                    },
                ],
            )
            bad_bound = _evidence_record(
                "beta-problem",
                "bad-upper",
                claim="bound",
                quantity="c",
                direction="<=",
                value="1/2",
            )
            good_bound = _evidence_record(
                "beta-problem:n=10",
                "good-lower",
                claim="bound",
                quantity="c",
                direction=">=",
                value="3/4",
            )
            obs = _evidence_record(
                "beta-problem:naive-method",
                "method-fails",
                claim="obstruction",
            )
            flaw = _evidence_record(
                "beta-problem:checker-audit",
                "missing-replay",
                claim="flaw",
                supersedes=bad_bound["id"],
            )
            draft_flaw = _evidence_record(
                "beta-problem:draft",
                "unverified",
                claim="flaw",
                check="none",
                supersedes=good_bound["id"],
            )
            _write_jsonl(evidence_path, [bad_bound, good_bound, obs, flaw, draft_flaw])

            title, bullets = parse_frontier_note(root / "frontier" / "notes" / "beta-problem.md")
            self.assertEqual(title, "Beta Problem Note")
            self.assertEqual(
                bullets,
                (
                    "**First obstruction.** Fails on arrowhead matrices.",
                    "**Second obstruction.** Vanishes identically.",
                ),
            )

            report = run_preflight(
                ["beta-problem"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual(len(report.matches), 1)
            match = report.matches[0]
            self.assertIsInstance(match, ProblemMatch)
            self.assertEqual([r["id"] for r in match.checked_results], [good_bound["id"]])
            self.assertEqual([r["id"] for r in match.obstructions], [obs["id"]])
            self.assertEqual([r["id"] for r in match.flaws], [flaw["id"]])
            self.assertEqual(match.flawed_records, (bad_bound["id"],))

            artifact_paths = {(a.kind, a.path): a for a in match.local_artifacts}
            self.assertIn(("experiment", "experiments/beta-experiment"), artifact_paths)
            self.assertIn(("lean", "TruthMines/BetaExperiment"), artifact_paths)
            self.assertIn(("note", "frontier/notes/beta-problem.md"), artifact_paths)
            self.assertEqual(
                artifact_paths[("note", "frontier/notes/beta-problem.md")].obstructions,
                bullets,
            )
            for art in report.local_artifacts:
                self.assertIsInstance(art, LocalArtifact)
                self.assertFalse(art.path.startswith("/"))

            self.assertEqual(
                match.warnings,
                (
                    "has_local_experiment",
                    "has_frontier_note",
                    "has_obstructions",
                    "has_flaws",
                    "drift_moved",
                ),
            )
            self.assertFalse(match.already_settled)
            self.assertTrue(match.has_local_experiment)
            self.assertTrue(match.has_frontier_note)
            self.assertTrue(match.has_obstructions)
            self.assertTrue(match.has_flaws)
            self.assertTrue(match.drift_moved)
            self.assertFalse(report.has_settled)

            # Querying an uncatalogued prior-work note or standalone Lean file still surfaces local artifacts.
            orphan = run_preflight(
                ["orphan-hold"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual(orphan.matches, ())
            self.assertEqual([a.path for a in orphan.local_artifacts], ["frontier/notes/orphan-hold.md"])
            self.assertEqual(orphan.warnings, ("has_frontier_note",))
            self.assertFalse(orphan.has_settled)

            lean_only = run_preflight(
                ["standalone widget"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual([a.path for a in lean_only.local_artifacts], ["TruthMines/StandaloneWidget.lean"])
            self.assertEqual(lean_only.warnings, ("has_local_experiment",))

    def test_matches_note_body_parameters_and_surfaces_summary(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            evidence_path = root / "evidence.jsonl"
            (root / "frontier" / "notes").mkdir(parents=True)
            (root / "frontier" / "notes" / "steiner-design-existence.md").write_text(
                "---\n"
                "status: active\n"
                "summary: Existence at block size 8 and order 1576 is settled.\n"
                "---\n\n"
                "# Steiner design existence and regular actions\n\n"
                "Costa, Feng and Wang proved the existence of a $2$-$(1576,8,1)$ design.\n",
                encoding="utf-8",
            )
            _write_csv(curated, CURATED_HEADER, [])
            _write_csv(problems, PROBLEMS_HEADER, [])
            _write_jsonl(evidence_path, [])

            report = run_preflight(
                ["S(2, 8, 1576)"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual([a.path for a in report.local_artifacts], ["frontier/notes/steiner-design-existence.md"])
            self.assertEqual(report.local_artifacts[0].matched_by, "note_text")
            self.assertEqual(
                report.local_artifacts[0].summary,
                "Existence at block size 8 and order 1576 is settled.",
            )
            self.assertEqual(report.warnings, ("has_frontier_note",))
            md = format_markdown(report)
            self.assertIn("Existence at block size 8 and order 1576 is settled.", md)

            noisy = run_preflight(
                ["n = 2, k = 3"],
                curated_path=curated,
                problems_path=problems,
                evidence_path=evidence_path,
                repo_root=root,
            )
            self.assertEqual(noisy.local_artifacts, ())


class CliAndGateTests(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main(argv)
        return code, buf.getvalue()

    def test_fail_on_settled_exit_codes_and_markdown_json_rendering(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            evidence_path = root / "evidence.jsonl"
            (root / "experiments" / "wip-prob").mkdir(parents=True)
            (root / "frontier" / "notes").mkdir(parents=True)
            (root / "frontier" / "notes" / "open-prob.md").write_text(
                "# Open Prob Note\n\n## Verified obstructions\n- Dead end A.\n",
                encoding="utf-8",
            )
            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(id="settled-prob", title="Settled Problem", status="settled"),
                    _curated_row(id="wip-prob", title="Work In Progress", status="open"),
                    _curated_row(id="open-prob", title="Open Problem", status="open"),
                ],
            )
            _write_csv(problems, PROBLEMS_HEADER, [])
            _write_jsonl(evidence_path, [])

            base = [
                "--curated",
                str(curated),
                "--problems",
                str(problems),
                "--evidence",
                str(evidence_path),
                "--repo-root",
                str(root),
            ]

            code, out = self._run_cli(["settled-prob", *base])
            self.assertEqual(code, 0)
            self.assertIn("status=`settled`", out)
            self.assertIn("already_settled", out)

            code, _ = self._run_cli(["settled-prob", *base, "--fail-on-settled"])
            self.assertEqual(code, 2)

            code, wip_json = self._run_cli(["wip-prob", *base, "--json", "--fail-on-settled"])
            self.assertEqual(code, 0)
            wip_payload = json.loads(wip_json)
            self.assertFalse(wip_payload["has_settled"])
            self.assertEqual(wip_payload["warnings"], ["has_local_experiment"])

            code, json_out = self._run_cli(["open-prob", *base, "--json", "--fail-on-settled"])
            self.assertEqual(code, 0)
            payload = json.loads(json_out)
            self.assertFalse(payload["has_settled"])
            self.assertEqual(payload["warnings"], ["has_frontier_note", "has_obstructions"])
            self.assertEqual(payload["matches"][0]["id"], "open-prob")

            # Calling CLI with neither QUERY nor --id fails via argparse.
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as ctx:
                main(base)
            self.assertEqual(ctx.exception.code, 2)

    def test_live_repo_zero_network_cli_end_to_end(self) -> None:
        with patch("socket.create_connection", side_effect=AssertionError("preflight requested network")):
            code_ajt, md_ajt = self._run_cli(["alon-jaeger-tarsi"])
            self.assertEqual(code_ajt, 0)
            self.assertIn("`alon-jaeger-tarsi`", md_ajt)
            self.assertIn("alon-jaeger-tarsi:p79-nine-point-adaptive-box", md_ajt)
            self.assertIn("alon-jaeger-tarsi:p79-fourier-arrowhead", md_ajt)
            self.assertIn("frontier/notes/alon-jaeger-tarsi.md", md_ajt)
            self.assertIn("has_frontier_note", md_ajt)
            self.assertIn("has_obstructions", md_ajt)
            self.assertNotIn(str(HERE.parent), md_ajt)

            code_ajt_gate, _ = self._run_cli(["--id", "alon-jaeger-tarsi", "--fail-on-settled"])
            self.assertEqual(code_ajt_gate, 0)

            code_bip, json_bip = self._run_cli(["bipartite-strong-self-permanent", "--json"])
            self.assertEqual(code_bip, 0)
            self.assertNotIn(str(HERE.parent), json_bip)
            data = json.loads(json_bip)
            self.assertTrue(all(not art["path"].startswith("/") for art in data["local_artifacts"]))
            self.assertTrue(data["has_settled"])
            self.assertEqual([m["id"] for m in data["matches"]], ["bipartite-strong-self-permanent"])
            match = data["matches"][0]
            self.assertEqual(match["status"], "settled")
            self.assertIn("already_settled", match["warnings"])
            self.assertIn("has_local_experiment", match["warnings"])
            self.assertTrue(
                any(
                    art["path"] == "experiments/chollet-bipartite-correlations"
                    for art in match["local_artifacts"]
                )
            )

            code_bip_gate, _ = self._run_cli(["bipartite-strong-self-permanent", "--fail-on-settled"])
            self.assertEqual(code_bip_gate, 2)

            code_steiner, md_steiner = self._run_cli(["S(2, 8, 1576)"])
            self.assertEqual(code_steiner, 0)
            self.assertIn("frontier/notes/steiner-design-existence-and-regular-actions.md", md_steiner)
            self.assertIn("order 1576 is settled", md_steiner)

            code_rado, json_rado = self._run_cli(["Rado boundedness", "--json", "--fail-on-settled"])
            self.assertEqual(code_rado, 0)
            rado_data = json.loads(json_rado)
            self.assertFalse(rado_data["has_settled"])
            self.assertIn("has_local_experiment", rado_data["warnings"])

            report = run_preflight(["alon-jaeger-tarsi"])
            rendered = format_markdown(report)
            self.assertEqual(rendered.strip(), md_ajt.strip())

            code_payne, json_payne = self._run_cli(["payne-nodal-line-conjecture", "--json"])
            self.assertEqual(code_payne, 0)
            payne_data = json.loads(json_payne)
            payne_prior = [
                art for art in payne_data["local_artifacts"]
                if art["path"] == "frontier/notes/payne-nodal-line-conjecture.md"
            ]
            self.assertEqual(len(payne_prior), 1)
            self.assertEqual(len(payne_prior[0]["obstructions"]), 3)
            self.assertIn("has_frontier_note", payne_data["warnings"])
            self.assertIn("has_obstructions", payne_data["warnings"])


if __name__ == "__main__":
    unittest.main()
