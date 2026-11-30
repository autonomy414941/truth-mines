import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build import aimed_issues, main, mentions, oma_status_overrides, read_csv
from tools.check_prior_art import PriorArtHit, PriorArtReport, VenueResult


KEY = "op_1239_subcubic_tree_counterexample31"
WITNESS = "https://github.com/rainwangphy/aftd-platform/blob/test/lean/AFTD/Kb/Tcs/Op1239SubcubicTreeCounterexample31.lean"
REGISTRY_LINK = "https://github.com/lefttosolve2/open-math-agents/pull/123"


def report(*venues):
    return PriorArtReport(
        checked_at="2026-11-30T16:00:00Z", upstream_repo="upstream", queries=(KEY,),
        declarations=(), constants=(), excluded_repos=(), status="hits_found", venues=venues,
    )


class MentionSearchTests(unittest.TestCase):
    def test_records_witness_when_another_source_is_unavailable(self):
        github = VenueResult("github_code", "ok", (KEY,), (PriorArtHit("github_code", KEY, "AFTD witness", WITNESS),))
        unavailable = VenueResult("lefttosolve", "error", (KEY,), (), "HTTP 429")
        with patch("tools.check_prior_art.run_prior_art_check", return_value=report(github, unavailable)):
            hits, coverage = mentions([KEY])

        self.assertEqual([row["link"] for row in hits], [WITNESS])
        self.assertEqual({row["venue"]: row["status"] for row in coverage}, {"github_code": "ok", "lefttosolve": "error"})

    def test_searches_again_after_github_refuses_for_its_rate_limit(self):
        refused = VenueResult("github_code", "error", (KEY,), (), "HTTP 403 (forbidden or rate-limited) for " + KEY)
        github = VenueResult("github_code", "ok", (KEY,), (PriorArtHit("github_code", KEY, "AFTD witness", WITNESS),))
        waits = []
        with patch("tools.check_prior_art.run_prior_art_check", side_effect=[report(refused), report(github)]):
            hits, coverage = mentions([KEY], sleep=waits.append)

        self.assertEqual([row["status"] for row in coverage], ["ok"])
        self.assertEqual(len(hits), 1)
        self.assertEqual(len(waits), 2)

    def test_keeps_previous_and_new_hits_from_a_partially_available_source(self):
        old_hit = PriorArtHit("lefttosolve", KEY, "Earlier result", REGISTRY_LINK)
        partial_hit = PriorArtHit("lefttosolve", KEY, "New result", REGISTRY_LINK + "4")
        previous = report(VenueResult("lefttosolve", "ok", (KEY,), (old_hit,)))
        partial = report(VenueResult("lefttosolve", "error", (KEY,), (partial_hit,), "HTTP 429"))
        recovered = report(VenueResult("lefttosolve", "ok", (KEY,), ()))

        with patch("tools.check_prior_art.run_prior_art_check", side_effect=[previous, partial, recovered]):
            original, _ = mentions([KEY])
            hits, coverage = mentions([KEY], original)
            refreshed, refreshed_coverage = mentions([KEY], hits)

        self.assertEqual({row["link"] for row in hits}, {old_hit.url, partial_hit.url})
        self.assertEqual(coverage[0]["status"], "error")
        self.assertEqual(refreshed, [])
        self.assertEqual(refreshed_coverage[0]["status"], "ok")

    def test_refreshes_search_and_missed_cases_using_the_existing_snapshot(self):
        github = VenueResult("github_code", "ok", (KEY,), (PriorArtHit("github_code", KEY, "AFTD witness", WITNESS),))
        unavailable = VenueResult("lefttosolve", "error", (KEY,), (), "HTTP 429")
        question = dict(question="Question", statement="An open question", in_library="Open", keys=[KEY])
        with TemporaryDirectory() as directory:
            out = Path(directory)
            snapshot = "snapshot,date,commit\nnow,2026-11-30,existing-commit\n"
            (out / "snapshot.csv").write_text(snapshot, encoding="utf-8")
            (out / "totals.csv").write_text("metric,value\nopen_now,100\n", encoding="utf-8")
            argv = ["build.py", "--mentions-only", "--out", directory, "--cache", directory]
            with (
                patch("sys.argv", argv),
                patch("sys.stdout", io.StringIO()),
                patch("build.git", return_value="https://github.com/example/library.git"),
                patch("build.questions", return_value=[question]),
                patch("tools.check_prior_art.run_prior_art_check", return_value=report(github, unavailable)),
            ):
                main()

            self.assertEqual((out / "snapshot.csv").read_text(encoding="utf-8"), snapshot)
            self.assertIn({"metric": "open_now", "value": "100"}, read_csv(out / "totals.csv"))
            self.assertEqual(read_csv(out / "ours.csv")[0]["search_coverage"], "Incomplete")
            self.assertTrue(any(row["shown"] == "Yes" and row["where"] == WITNESS
                                for row in read_csv(out / "recall.csv")))


class TargetEnrichmentTests(unittest.TestCase):
    def test_aimed_issues_matches_exact_problem_ids_without_prefix_collisions(self):
        fake_page = {
            "data": {
                "repository": {
                    "issues": {
                        "pageInfo": {"hasNextPage": False, "endCursor": None},
                        "nodes": [
                            {
                                "number": 8766,
                                "title": "OEIS A000224 partial search",
                                "url": "https://github.com/google-deepmind/formal-conjectures/issues/8766",
                                "state": "OPEN",
                                "body": "",
                            },
                            {
                                "number": 9001,
                                "title": "FormalConjectures/WrittenOnTheWallII/199.lean discussion",
                                "url": "https://github.com/google-deepmind/formal-conjectures/issues/9001",
                                "state": "OPEN",
                                "body": "",
                            },
                        ],
                    }
                }
            }
        }
        open_records = [
            {"declaration": "OeisA224.conjecture", "path": "FormalConjectures/OEIS/224.lean", "source": "OEIS", "category": "research open"},
            {"declaration": "OeisA22.conjecture", "path": "FormalConjectures/OEIS/22.lean", "source": "OEIS", "category": "research open"},
            {"declaration": "Wow199.conjecture", "path": "FormalConjectures/WrittenOnTheWallII/199.lean", "source": "WrittenOnTheWallII", "category": "research open"},
        ]
        fake_proc = type("P", (), {"stdout": __import__("json").dumps(fake_page)})()
        with patch("build.subprocess.run", return_value=fake_proc):
            counts = aimed_issues(open_records)

        self.assertEqual(counts["OeisA224.conjecture"], 1)
        self.assertEqual(counts["OeisA22.conjecture"], 0)
        self.assertEqual(counts["Wow199.conjecture"], 1)

    def test_oma_status_overrides_matches_oeis_and_arxiv_entries(self):
        entries = [
            {"id": "oeis-251758", "status": "solved", "title": "OEIS A251758", "summary": "Settled.", "sources": []},
            {"id": "arxiv-1405-4535", "status": "claimed", "title": "Golomb", "summary": "See 1405.4535.", "sources": []},
        ]
        open_records = [
            {"declaration": "OeisA251758.conjecture", "path": "FormalConjectures/OEIS/251758.lean", "source": "OEIS"},
            {"declaration": "OeisA25.conjecture", "path": "FormalConjectures/OEIS/25.lean", "source": "OEIS"},
            {"declaration": "Arxiv.golomb", "path": "FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean", "source": "Arxiv"},
        ]
        matched = oma_status_overrides(open_records, entries=entries)
        self.assertEqual(matched.get("OeisA251758.conjecture"), "solved")
        self.assertNotIn("OeisA25.conjecture", matched)
        self.assertEqual(matched.get("Arxiv.golomb"), "claimed")
