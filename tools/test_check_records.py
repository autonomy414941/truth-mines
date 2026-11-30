import dataclasses
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_prior_art import DEFAULT_LIMIT, PriorArtHit, PriorArtReport, VenueResult, format_markdown  # noqa: E402
from check_records import problems, question_problems, record_problems  # noqa: E402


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
