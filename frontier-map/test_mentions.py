import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build import (
    aimed_issues,
    load_oma_open_pr_names,
    load_oma_proof_names,
    main,
    mentions,
    oma_status_overrides,
    read_csv,
)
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

    def test_oma_status_overrides_matches_merged_proof_files_and_upgrades_claimed(self):
        entries = [
            {
                "id": "mo-235893",
                "status": "claimed",
                "title": "Mathoverflow235893.mathoverflow_235893",
                "summary": "Claimed externally.",
                "sources": [],
            },
        ]
        open_records = [
            {
                "declaration": "Mathoverflow235893.mathoverflow_235893",
                "path": "FormalConjectures/Mathoverflow/235893.lean",
                "source": "Mathoverflow",
            },
            {
                "declaration": "Arxiv.«1701.08900».second_moment",
                "path": "FormalConjectures/Arxiv/1701.08900/SecondMoment.lean",
                "source": "Arxiv",
            },
            {
                "declaration": "Arxiv.«2605.02731».dean_conjecture.variants.five",
                "path": "FormalConjectures/Arxiv/2605.02731/DeanCycles.lean",
                "source": "Arxiv",
            },
            {
                "declaration": "LennonPittel.lennon_pittel_conjecture",
                "path": "FormalConjectures/Paper/LennonPittelStableMatchings.lean",
                "source": "Paper",
            },
        ]
        with TemporaryDirectory() as tmp:
            oma_cache = Path(tmp)
            proofs_dir = oma_cache / "proofs"
            proofs_dir.mkdir()
            (proofs_dir / "Mathoverflow235893.mathoverflow_235893.lean").write_text("", encoding="utf-8")
            (proofs_dir / "Arxiv.1701.08900.second_moment.lean").write_text("", encoding="utf-8")
            (proofs_dir / "Arxiv.2605.02731.dean_conjecture.variants.five.lean").write_text("", encoding="utf-8")
            # Subgoal decomposition file must not falsely mark the parent conjecture solved.
            (proofs_dir / "LennonPittel.lennon_pittel_conjecture.R1.H1.lean").write_text("", encoding="utf-8")
            (proofs_dir / "README.md").write_text("", encoding="utf-8")

            proof_names = load_oma_proof_names(oma_cache=oma_cache)
            self.assertIn("Arxiv.1701.08900.second_moment", proof_names)
            self.assertNotIn("README", proof_names)

            matched = oma_status_overrides(open_records, entries=entries, oma_cache=oma_cache)
            self.assertEqual(matched.get("Mathoverflow235893.mathoverflow_235893"), "solved")
            self.assertEqual(matched.get("Arxiv.«1701.08900».second_moment"), "solved")
            self.assertEqual(matched.get("Arxiv.«2605.02731».dean_conjecture.variants.five"), "solved")
            self.assertNotIn("LennonPittel.lennon_pittel_conjecture", matched)

    def test_oma_status_overrides_matches_palomar_entries_without_false_positives(self):
        entries = [
            {
                "id": "paper-lennon-pittel",
                "status": "claimed",
                "title": "LennonPittel.lennon_pittel_conjecture",
                "summary": "",
                "sources": [],
            },
        ]
        palomar_entries = [
            {
                "id": "PALOMAR-2026-11-07-000001",
                "status": "registered",
                "title": "The Lennon-Pittel conjecture on random stable matchings",
                "formalization": {"theorem_names": ["LennonPittel.lennon_pittel_conjecture"]},
                "source": {"repository": "bocowgill/lennon-pittel"},
            },
            {
                "id": "PALOMAR-2026-11-08-000002",
                "status": "registered",
                "title": "Compact entry shape with guillemets stripped",
                "theorem_names": ["Arxiv.2501.03234.conjecture_4_4"],
            },
            {
                "id": "PALOMAR-2026-11-08-000003",
                "status": "registered",
                "title": "Near-miss name should not match shorter declaration",
                "formalization": {"theorem_names": ["Example.conjecture_extra"]},
            },
            {
                "id": "PALOMAR-2026-11-08-000004",
                "status": "withdrawn",
                "title": "Withdrawn entry must be ignored",
                "formalization": {"theorem_names": ["Example.withdrawn_conjecture"]},
            },
        ]
        open_records = [
            {
                "declaration": "LennonPittel.lennon_pittel_conjecture",
                "path": "FormalConjectures/Paper/LennonPittelStableMatchings.lean",
                "source": "Paper",
            },
            {
                "declaration": "Arxiv.«2501.03234».conjecture_4_4",
                "path": "FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean",
                "source": "Arxiv",
            },
            {
                "declaration": "Example.conjecture",
                "path": "FormalConjectures/Other/Example.lean",
                "source": "Other",
            },
            {
                "declaration": "Example.withdrawn_conjecture",
                "path": "FormalConjectures/Other/Withdrawn.lean",
                "source": "Other",
            },
        ]
        matched = oma_status_overrides(
            open_records,
            entries=entries,
            proof_names=(),
            palomar_entries=palomar_entries,
        )
        self.assertEqual(matched.get("LennonPittel.lennon_pittel_conjecture"), "solved")
        self.assertEqual(matched.get("Arxiv.«2501.03234».conjecture_4_4"), "solved")
        self.assertNotIn("Example.conjecture", matched)
        self.assertNotIn("Example.withdrawn_conjecture", matched)

    def test_load_oma_open_pr_names_extracts_proof_ids_and_skips_non_proofs(self):
        import json as _json

        page1 = {
            "data": {
                "repository": {
                    "pullRequests": {
                        "pageInfo": {"hasNextPage": True, "endCursor": "cursor-1"},
                        "nodes": [
                            {
                                "title": "EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo",
                                "headRefName": "oma/EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "proof: mo-268478",
                                "headRefName": "vault/proof-mo-268478",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "Add proofs/Arxiv.«2605.02731».dean_conjecture.lean",
                                "headRefName": "oma/dean",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "Formal proof for Hilbert 12",
                                "headRefName": "oma/wp-hilbert-s-12th-problem",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "Erdos1052.erdos_1052.R3.H2",
                                "headRefName": "oma/Erdos1052.erdos_1052.R3.H2",
                                "labels": {"nodes": []},
                            },
                            # Non-proof PRs that must be skipped:
                            {
                                "title": "mo-378802",
                                "headRefName": "stmt-mo-378802",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "arxiv-2506.09015",
                                "headRefName": "oma/stmt-arxiv-2506.09015",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "statement: graham-haggkvist-conjecture",
                                "headRefName": "statement/graham-haggkvist-conjecture",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "Problem proposal: wp-riemann-hypothesis",
                                "headRefName": "oma/wp-riemann-hypothesis",
                                "labels": {"nodes": [{"name": "problem-proposal"}]},
                            },
                            {
                                "title": "[infra] oma.sh submit: duplicate check",
                                "headRefName": "infra/submit-dup-check",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "Review verdicts: oeis-a135611 flagged",
                                "headRefName": "oma/review-verdicts",
                                "labels": {"nodes": []},
                            },
                        ],
                    }
                }
            }
        }
        page2 = {
            "data": {
                "repository": {
                    "pullRequests": {
                        "pageInfo": {"hasNextPage": False, "endCursor": None},
                        "nodes": [
                            {
                                "title": "Prove oeis-a278342",
                                "headRefName": "gemini/proof-oeis-a278342",
                                "labels": {"nodes": []},
                            },
                            {
                                "title": "disproof: arxiv-2611.32454",
                                "headRefName": "nolease/arxiv-2611.32454",
                                "labels": {"nodes": []},
                            },
                        ],
                    }
                }
            }
        }
        calls = []

        def fake_runner(cmd, **kwargs):
            calls.append(cmd)
            payload = page1 if len(calls) == 1 else page2
            return type("P", (), {"stdout": _json.dumps(payload)})()

        names = load_oma_open_pr_names(max_pages=5, per_page=50, runner=fake_runner)
        self.assertEqual(len(calls), 2)
        self.assertIn("EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo", names)
        self.assertIn("mo-268478", names)
        self.assertIn("Arxiv.2605.02731.dean_conjecture", names)
        self.assertIn("wp-hilbert-s-12th-problem", names)
        self.assertIn("oeis-a278342", names)
        self.assertIn("arxiv-2611.32454", names)
        self.assertIn("Erdos1052.erdos_1052.R3.H2", names)
        # Parent conjecture and non-proof PR targets must not appear.
        self.assertNotIn("Erdos1052.erdos_1052", names)
        self.assertNotIn("mo-378802", names)
        self.assertNotIn("arxiv-2506.09015", names)
        self.assertNotIn("graham-haggkvist-conjecture", names)
        self.assertNotIn("wp-riemann-hypothesis", names)
        self.assertNotIn("oeis-a135611", names)

    def test_load_oma_open_pr_names_returns_empty_set_on_api_failure(self):
        def failing_runner(cmd, **kwargs):
            raise RuntimeError("API unavailable")

        self.assertEqual(load_oma_open_pr_names(max_pages=3, runner=failing_runner), set())

    def test_oma_status_overrides_marks_open_prs_claimed_and_preserves_solved_precedence(self):
        entries = [
            {
                "id": "override-solved",
                "status": "solved",
                "title": "Example.solved_in_override",
                "summary": "",
                "sources": [],
            },
        ]
        open_records = [
            {
                "declaration": "EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo",
                "path": "FormalConjectures/Other/EllipticCurveRank.lean",
                "source": "Other",
            },
            {
                "declaration": "Arxiv.«2501.03234».conjecture_4_4",
                "path": "FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean",
                "source": "Arxiv",
            },
            {
                "declaration": "Example.solved_in_proofs",
                "path": "FormalConjectures/Other/SolvedInProofs.lean",
                "source": "Other",
            },
            {
                "declaration": "Example.solved_in_palomar",
                "path": "FormalConjectures/Other/SolvedInPalomar.lean",
                "source": "Other",
            },
            {
                "declaration": "Example.solved_in_override",
                "path": "FormalConjectures/Other/SolvedInOverride.lean",
                "source": "Other",
            },
            {
                "declaration": "Erdos1052.erdos_1052",
                "path": "FormalConjectures/ErdosProblems/1052.lean",
                "source": "ErdosProblems",
            },
        ]
        matched = oma_status_overrides(
            open_records,
            entries=entries,
            proof_names={"Example.solved_in_proofs"},
            palomar_entries=[
                {
                    "status": "registered",
                    "theorem_names": ["Example.solved_in_palomar"],
                }
            ],
            open_pr_names={
                "EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo",
                "Arxiv.2501.03234.conjecture_4_4",
                "Example.solved_in_proofs",
                "Example.solved_in_palomar",
                "Example.solved_in_override",
                "Erdos1052.erdos_1052.R3.H2",
            },
        )
        self.assertEqual(matched.get("EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo"), "claimed")
        self.assertEqual(matched.get("Arxiv.«2501.03234».conjecture_4_4"), "claimed")
        self.assertEqual(matched.get("Example.solved_in_proofs"), "solved")
        self.assertEqual(matched.get("Example.solved_in_palomar"), "solved")
        self.assertEqual(matched.get("Example.solved_in_override"), "solved")
        self.assertNotIn("Erdos1052.erdos_1052", matched)
