import dataclasses
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_prior_art import (  # noqa: E402
    ALL_VENUES,
    DEFAULT_LIMIT,
    PriorArtHit,
    PriorArtReport,
    VenueResult,
    format_markdown,
)
from check_records import (  # noqa: E402
    PriorWorkSummary,
    parse_prior_work_record,
    parse_prior_work_text,
    problems,
    question_problems,
    record_problems,
)


def report(**changes) -> PriorArtReport:
    base = PriorArtReport(
        checked_at="2026-11-30T12:00:00Z",
        upstream_repo="google-deepmind/formal-conjectures",
        queries=("name of the source",),
        declarations=(),
        constants=(),
        excluded_repos=(),
        status="none_found",
        venues=(VenueResult(venue="github_code", status="ok", queries_run=("name of the source",), hits=()),),
        limit=DEFAULT_LIMIT,
    )
    return dataclasses.replace(base, **changes)


class RecordTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.experiment = self.root / "experiments" / "some-search"
        self.experiment.mkdir(parents=True)

    def write(self, text: str) -> None:
        (self.experiment / "prior-work.md").write_text(text, encoding="utf-8")

    def test_accepts_a_finished_search_with_the_default_limit(self) -> None:
        self.write(format_markdown(report()))
        self.assertEqual(record_problems(self.experiment), [])

    def test_reports_an_experiment_without_a_record(self) -> None:
        (found,) = record_problems(self.experiment)
        self.assertIn("no prior-work.md", found)
        self.assertIn("tools/check_prior_art.py", found)

    def test_reports_a_search_cut_below_the_default_limit(self) -> None:
        self.write(format_markdown(report(limit=3)))
        (found,) = record_problems(self.experiment)
        self.assertIn("kept 3 results", found)

    def test_reports_a_search_that_did_not_finish(self) -> None:
        self.write(format_markdown(report(status="incomplete")))
        (found,) = record_problems(self.experiment)
        self.assertIn("incomplete", found)

    def test_reports_an_unfinished_venue_even_when_other_venues_found_hits(self) -> None:
        hit = PriorArtHit("github_code", "name of the source", "A proof", "https://example.org/proof")
        complete = VenueResult("github_code", "ok", ("name of the source",), (hit,))
        for status in ("error", "skipped"):
            with self.subTest(status=status):
                unfinished = VenueResult("lefttosolve", status, (), ())
                self.write(format_markdown(report(status="hits_found", venues=(complete, unfinished))))
                found = record_problems(self.experiment)
                self.assertEqual(len(found), 1)
                self.assertIn("lefttosolve", found[0])
                self.assertIn(status, found[0])

    def test_reports_a_record_without_venue_results(self) -> None:
        self.write(format_markdown(report(venues=())))
        found = record_problems(self.experiment)
        self.assertEqual(len(found), 1)
        self.assertIn("venue table", found[0])

    def test_reports_a_search_without_terms(self) -> None:
        self.write(format_markdown(report(queries=())))
        (found,) = record_problems(self.experiment)
        self.assertIn("no terms", found)

    def test_reports_a_record_that_the_tool_did_not_write(self) -> None:
        self.write("We looked around and found nothing.\n")
        (found,) = record_problems(self.experiment)
        self.assertIn("not a report", found)

    def test_reports_every_experiment_of_a_repository(self) -> None:
        (self.root / "experiments" / "another-search").mkdir()
        self.write(format_markdown(report()))
        (found,) = problems(self.root)
        self.assertIn("another-search", found)

    def test_parses_prior_work_summary_and_derived_properties(self) -> None:
        hit_a = PriorArtHit("github_code", "q", "A", "https://example.invalid/a")
        hit_b = PriorArtHit("hexagon", "q", "B", "https://hexagonmath.org/abs/b")
        hit_c = PriorArtHit("zenodo", "q", "C", "https://doi.org/10.5281/zenodo.1")
        md = format_markdown(
            report(
                status="hits_found",
                venues=(
                    VenueResult("github_code", "ok", ("q1", "q2"), (hit_a,)),
                    VenueResult("hexagon", "ok", ("q1",), (hit_b,)),
                    VenueResult("zenodo", "ok", ("q1",), (hit_c,)),
                ),
            )
        )
        self.write(md)

        summary = parse_prior_work_record(self.experiment / "prior-work.md")
        self.assertEqual(
            summary,
            PriorWorkSummary(
                checked_at="2026-11-30T12:00:00Z",
                overall_status="hits_found",
                limit=DEFAULT_LIMIT,
                terms_present=True,
                venues=(
                    ("github_code", "ok", 2, 1),
                    ("hexagon", "ok", 1, 1),
                    ("zenodo", "ok", 1, 1),
                ),
                malformed_rows=0,
            ),
        )
        assert summary is not None
        self.assertEqual(summary.venue_statuses, {"github_code": "ok", "hexagon": "ok", "zenodo": "ok"})
        self.assertEqual(summary.total_hits, 3)

        self.assertEqual(parse_prior_work_text(md.replace("\n", "\r\n")), summary)

    def test_parse_prior_work_handles_missing_non_report_empty_terms_and_malformed_rows(self) -> None:
        self.assertIsNone(parse_prior_work_record(self.experiment / "prior-work.md"))
        self.assertIsNone(parse_prior_work_text("Not a generated report.\n"))

        empty_terms = parse_prior_work_text(format_markdown(report(queries=(), declarations=(), constants=())))
        assert empty_terms is not None
        self.assertFalse(empty_terms.terms_present)

        decl_only = parse_prior_work_text(format_markdown(report(queries=(), declarations=("Foo.bar",))))
        assert decl_only is not None
        self.assertTrue(decl_only.terms_present)

        md = format_markdown(report())
        corrupted = md.replace(
            "| `github_code` | `ok` | 1 | 0 |  |",
            "| `github_code` | `ok` | 1 | 0 |  |\n| malformed row |",
        )
        parsed = parse_prior_work_text(corrupted)
        assert parsed is not None
        self.assertEqual(parsed.venues, (("github_code", "ok", 1, 0),))
        self.assertEqual(parsed.malformed_rows, 1)

    def test_enforces_optional_required_venues_while_preserving_legacy_default(self) -> None:
        legacy_venues = tuple(
            VenueResult(v, "ok", ("name of the source",), ())
            for v in ALL_VENUES
            if v not in ("hexagon", "zenodo")
        )
        self.write(format_markdown(report(venues=legacy_venues)))

        self.assertEqual(record_problems(self.experiment), [])
        self.assertEqual(problems(self.root), [])

        missing = record_problems(self.experiment, required_venues=("hexagon", "zenodo", "hexagon"))
        self.assertEqual(len(missing), 2)
        self.assertIn("hexagon", missing[0])
        self.assertIn("tools/check_prior_art.py", missing[0])
        self.assertIn("zenodo", missing[1])
        self.assertIn("tools/check_prior_art.py", missing[1])
        self.assertEqual(problems(self.root, required_venues=("hexagon", "zenodo")), missing)

        with_errored_required = legacy_venues + (
            VenueResult("hexagon", "ok", ("name of the source",), ()),
            VenueResult("zenodo", "error", ("name of the source",), (), error="HTTP 503"),
        )
        self.write(format_markdown(report(status="incomplete", venues=with_errored_required)))
        status_problems = record_problems(self.experiment, required_venues=ALL_VENUES)
        self.assertEqual(len(status_problems), 1)
        self.assertIn("venue zenodo reported error", status_problems[0])

        full_venues = tuple(VenueResult(v, "ok", ("name of the source",), ()) for v in ALL_VENUES)
        self.write(format_markdown(report(venues=full_venues)))
        self.assertEqual(record_problems(self.experiment, required_venues=ALL_VENUES), [])


class QuestionTest(unittest.TestCase):
    def setUp(self) -> None:
        self.file = Path(self.enterContext(tempfile.TemporaryDirectory())) / "Questions.lean"

    def test_accepts_an_open_question_with_search_keys(self) -> None:
        self.file.write_text('@[open_question, search_keys "source"]\ndef Q : Prop := True\n', encoding="utf-8")
        self.assertEqual(question_problems(self.file), [])

    def test_reports_an_open_question_without_search_keys(self) -> None:
        self.file.write_text("@[open_question]\ndef Q : Prop := True\n", encoding="utf-8")
        (found,) = question_problems(self.file)
        self.assertIn("open question Q has no search_keys", found)


if __name__ == "__main__":
    unittest.main()
