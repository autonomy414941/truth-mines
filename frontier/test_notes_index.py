"""Tests for frontier/notes_index.py, frontier/__main__.py notes mode, and cross-problem preflight matching."""
from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import audit_curated
import notes_index
import preflight
from frontier.__main__ import main as cli_main


class NotesIndexTests(unittest.TestCase):
    def test_parses_frontmatter_related_obstructions_and_hypotheses(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            notes_dir = root / "frontier" / "notes"
            notes_dir.mkdir(parents=True)
            note_path = notes_dir / "derivation-analogue.md"
            note_path.write_text(
                "---\n"
                "status: hypothesis\n"
                "related: [abc-conjecture, beal-conjecture]\n"
                "summary: Testable structural lead on number-field derivation analogues.\n"
                "---\n\n"
                "# Number-Field Derivation Analogue\n\n"
                "Intro paragraph.\n\n"
                "## Verified obstructions\n"
                "- Elementary Leibniz derivative collapses on 4^k and 27^k.\n\n"
                "## Open hypotheses\n"
                "- Higher arithmetic jet spaces beyond order 1.\n",
                encoding="utf-8",
            )
            parsed = notes_index.parse_note(note_path, repo_root=root, strict=True)
            self.assertEqual(parsed.slug, "derivation-analogue")
            self.assertEqual(parsed.path, "frontier/notes/derivation-analogue.md")
            self.assertEqual(parsed.status, "hypothesis")
            self.assertEqual(parsed.related, ("abc-conjecture", "beal-conjecture"))
            self.assertEqual(parsed.title, "Number-Field Derivation Analogue")
            self.assertEqual(parsed.obstructions, ("Elementary Leibniz derivative collapses on 4^k and 27^k.",))
            self.assertEqual(parsed.hypotheses, ("Higher arithmetic jet spaces beyond order 1.",))
            self.assertEqual(notes_index.validate_notes(notes_dir, repo_root=root), [])

    def test_strict_validation_rejects_invalid_status_and_missing_title(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            notes_dir = root / "frontier" / "notes"
            notes_dir.mkdir(parents=True)
            (notes_dir / "bad-status.md").write_text(
                "---\nstatus: bogus\n---\n# Title\n",
                encoding="utf-8",
            )
            (notes_dir / "no-title.md").write_text(
                "---\nstatus: active\n---\nJust text without a level-1 heading.\n",
                encoding="utf-8",
            )
            errors = notes_index.validate_notes(notes_dir, repo_root=root)
            self.assertEqual(len(errors), 2)
            self.assertTrue(any("invalid status" in err for err in errors))
            self.assertTrue(any("missing level-1" in err for err in errors))

    def test_cli_default_shows_active_and_hypothesis_notes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            notes_dir = root / "frontier" / "notes"
            notes_dir.mkdir(parents=True)
            (notes_dir / "live-lead.md").write_text(
                "---\nstatus: hypothesis\nrelated: [abc-conjecture]\n---\n# Live Lead\n\nPromising direction.\n",
                encoding="utf-8",
            )
            (notes_dir / "active-front.md").write_text(
                "---\nstatus: active\n---\n# Active Front\n\nOngoing campaign.\n",
                encoding="utf-8",
            )
            (notes_dir / "dead-end.md").write_text(
                "---\nstatus: obstructed\n---\n# Dead End\n\nClosed route.\n",
                encoding="utf-8",
            )

            buf = io.StringIO()
            with (
                patch("sys.argv", ["frontier"]),
                patch("frontier.__main__.NOTES_DIR", notes_dir),
                patch("frontier.__main__.REPO_ROOT", root),
                redirect_stdout(buf),
            ):
                self.assertEqual(cli_main(), 0)
            out = buf.getvalue()
            self.assertIn("frontier/notes/active-front.md", out)
            self.assertIn("frontier/notes/live-lead.md", out)
            self.assertNotIn("frontier/notes/dead-end.md", out)

            buf_json = io.StringIO()
            with (
                patch("sys.argv", ["frontier", "--all", "--json"]),
                patch("frontier.__main__.NOTES_DIR", notes_dir),
                patch("frontier.__main__.REPO_ROOT", root),
                redirect_stdout(buf_json),
            ):
                self.assertEqual(cli_main(), 0)
            items = json.loads(buf_json.getvalue())
            self.assertEqual(len(items), 3)

    def test_preflight_surfaces_cross_problem_hypothesis_via_related_slug(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fdir = root / "frontier"
            (fdir / "notes").mkdir(parents=True)
            (fdir / "notes" / "derivation-analogue.md").write_text(
                "---\n"
                "status: hypothesis\n"
                "related: [beal-conjecture]\n"
                "---\n\n"
                "# Derivation Analogue\n\n"
                "## Verified obstructions\n"
                "- Order-1 Buium Wronskian reduces to LTE.\n\n"
                "## Open hypotheses\n"
                "- Higher jet spaces.\n",
                encoding="utf-8",
            )
            curated = fdir / "curated.csv"
            curated.write_text(
                "id,title,field,tier,status,verification,attention,boundary,evidence,evidence_date,verified_at,source_url,watch_query,aliases\r\n"
                "beal-conjecture,Beal Conjecture,math.NT,landmark,open,none,active,Open,Open,2026-01-01,2026-12-08,https://example.com,beal,\r\n",
                encoding="utf-8",
            )
            report = preflight.run_preflight(
                ["beal-conjecture"],
                curated_path=curated,
                problems_path=None,
                evidence_path=None,
                repo_root=root,
            )
            self.assertEqual(len(report.matches), 1)
            arts = report.matches[0].local_artifacts
            self.assertEqual(len(arts), 1)
            self.assertEqual(arts[0].path, "frontier/notes/derivation-analogue.md")
            self.assertEqual(arts[0].matched_by, "related")
            self.assertEqual(arts[0].status, "hypothesis")
            self.assertEqual(arts[0].hypotheses, ("Higher jet spaces.",))
            self.assertIn("has_frontier_note", report.warnings)
            self.assertIn("has_obstructions", report.warnings)

    def test_audit_curated_validates_live_notes_strictly(self) -> None:
        result = audit_curated.audit_curated()
        self.assertFalse(audit_curated.has_hard_hygiene_failures(result), result["hard_errors"])


if __name__ == "__main__":
    unittest.main()
