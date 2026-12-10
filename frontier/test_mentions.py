import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build import (
    OMA_SPARSE_PATHS,
    RATE_LIMIT_WAIT,
    aimed_issues,
    build_mentions_layer,
    erdos_problem_status,
    load_erdos_problem_statuses,
    load_oma_elsewhere_cleared,
    load_oma_open_pr_names,
    load_oma_placeholders,
    load_oma_proof_names,
    load_oma_settled_elsewhere,
    main,
    mentions,
    oma_status_overrides,
    parse_erdos_problems_yaml,
    read_csv,
    select_mention_keys,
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

    def test_non_github_rate_limit_does_not_trigger_rate_limit_wait(self):
        # Bug A regression: OpenAlex / DataCite / Zenodo HTTP 429 must never trigger GitHub RATE_LIMIT_WAIT retry storm.
        github_ok = VenueResult("github_code", "ok", (KEY,), ())
        openalex_429 = VenueResult("openalex", "error", (KEY,), (), "HTTP 429 (rate-limited) for " + KEY)
        arxiv_429 = VenueResult("arxiv", "error", (KEY,), (), "HTTP 429 (rate-limited) for " + KEY)
        waits = []
        calls = []

        def fake_check(**kwargs):
            calls.append(kwargs["queries"])
            return report(github_ok, openalex_429, arxiv_429)

        with patch("tools.check_prior_art.run_prior_art_check", side_effect=fake_check):
            _, coverage = mentions([KEY], sleep=waits.append)

        self.assertEqual(len(calls), 1)
        self.assertEqual(waits, [])
        self.assertNotIn(RATE_LIMIT_WAIT, waits)
        self.assertEqual({row["venue"]: row["status"] for row in coverage}, {"github_code": "ok", "openalex": "error", "arxiv": "error"})

    def test_select_mention_keys_prioritizes_unchecked_then_incomplete_then_oldest(self):
        all_keys = ["k_checked_new", "k_checked_old", "k_incomplete", "k_unchecked"]
        coverage_rows = [
            {"key": "k_checked_new", "venue": "github_code", "status": "ok", "checked_at": "2026-12-01T12:00:00Z"},
            {"key": "k_checked_old", "venue": "github_code", "status": "ok", "checked_at": "2026-11-01T12:00:00Z"},
            {"key": "k_incomplete", "venue": "github_code", "status": "ok", "checked_at": "2026-12-01T12:00:00Z"},
            {"key": "k_incomplete", "venue": "openalex", "status": "error", "checked_at": "2026-12-01T12:00:00Z"},
        ]
        self.assertEqual(select_mention_keys(all_keys, coverage_rows, limit=2), ["k_unchecked", "k_incomplete"])
        self.assertEqual(select_mention_keys(all_keys, coverage_rows, limit=3), ["k_unchecked", "k_incomplete", "k_checked_old"])

    def test_mentions_limit_preserves_unrefreshed_keys_in_mentions_and_coverage(self):
        with TemporaryDirectory() as directory:
            out = Path(directory)
            (out / "mentions.csv").write_text(
                "key,where,title,date,link,venue,checked_at\n"
                "k_keep,example/repo,Kept hit,2026-11-01,https://github.com/example/repo,github_code,2026-11-30T10:00:00Z\n",
                encoding="utf-8",
            )
            prev_coverage = {
                "k_keep": {"github_code": {"status": "ok", "checked_at": "2026-11-30T10:00:00Z"}}
            }
            questions_list = [
                {"question": "Q.keep", "statement": "Keep", "in_library": "Open", "keys": ["k_keep"]},
                {"question": "Q.new", "statement": "New", "in_library": "Open", "keys": [KEY]},
            ]
            github_new = VenueResult("github_code", "ok", (KEY,), (PriorArtHit("github_code", KEY, "Witness", WITNESS),))
            called_keys = []

            def fake_check(**kwargs):
                called_keys.extend(kwargs["queries"])
                return report(github_new)

            with (
                patch("build.git", return_value="https://github.com/example/library.git"),
                patch("tools.check_prior_art.run_prior_art_check", side_effect=fake_check),
            ):
                outside, saved_cov = build_mentions_layer(
                    out,
                    questions_list,
                    refresh=True,
                    mentions_limit=1,
                    previous_coverage_map=prev_coverage,
                )

            self.assertEqual(called_keys, [KEY])
            saved_mentions = read_csv(out / "mentions.csv")
            self.assertEqual(len(outside), len(saved_mentions))
            self.assertEqual({row["key"] for row in saved_mentions}, {"k_keep", KEY})
            self.assertEqual(set(saved_cov.keys()), {"k_keep", KEY})

    def test_stops_early_after_consecutive_github_rate_limits(self):
        keys = ["k1", "k2", "k3", "k4", "k5"]
        calls = []
        waits = []

        def fake_check(**kwargs):
            key = kwargs["queries"][0]
            calls.append(key)
            refused = VenueResult("github_code", "error", (key,), (), f"HTTP 403 (forbidden or rate-limited) for {key}")
            return PriorArtReport(
                checked_at="2026-12-10T15:00:00Z", upstream_repo="upstream", queries=(key,),
                declarations=(), constants=(), excluded_repos=(), status="incomplete", venues=(refused,),
            )

        with patch("tools.check_prior_art.run_prior_art_check", side_effect=fake_check):
            _, coverage = mentions(keys, sleep=waits.append, max_consecutive_rate_limits=3)

        self.assertEqual(calls, ["k1", "k2", "k3"])
        self.assertEqual({row["key"] for row in coverage}, {"k1", "k2", "k3"})
        self.assertEqual(waits.count(RATE_LIMIT_WAIT), 2)

    def test_mentions_budget_preserves_unvisited_keys_in_mentions_and_coverage(self):
        with TemporaryDirectory() as directory:
            out = Path(directory)
            (out / "mentions.csv").write_text(
                "key,where,title,date,link,venue,checked_at\n"
                "k_second,example/repo,Kept hit,2026-11-01,https://github.com/example/repo,github_code,2026-11-30T10:00:00Z\n",
                encoding="utf-8",
            )
            prev_coverage = {
                "k_second": {"github_code": {"status": "ok", "checked_at": "2026-11-30T10:00:00Z"}}
            }
            questions_list = [
                {"question": "Q.first", "statement": "First", "in_library": "Open", "keys": [KEY]},
                {"question": "Q.second", "statement": "Second", "in_library": "Open", "keys": ["k_second"]},
            ]
            called_keys = []
            ticks = iter([0.0, 0.0, 20.0, 20.0, 20.0])

            def fake_check(**kwargs):
                key = kwargs["queries"][0]
                called_keys.append(key)
                return report(VenueResult("github_code", "ok", (key,), (PriorArtHit("github_code", key, "Witness", WITNESS),)))

            with (
                patch("build.git", return_value="https://github.com/example/library.git"),
                patch("build.time.monotonic", side_effect=lambda: next(ticks, 20.0)),
                patch("tools.check_prior_art.run_prior_art_check", side_effect=fake_check),
            ):
                outside, saved_cov = build_mentions_layer(
                    out,
                    questions_list,
                    refresh=True,
                    mentions_budget=10,
                    previous_coverage_map=prev_coverage,
                )

            self.assertEqual(called_keys, [KEY])
            saved_mentions = read_csv(out / "mentions.csv")
            self.assertEqual(len(outside), len(saved_mentions))
            self.assertEqual({row["key"] for row in saved_mentions}, {KEY, "k_second"})
            self.assertEqual(set(saved_cov.keys()), {KEY, "k_second"})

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

    def test_refreshes_search_and_missed_cases_using_existing_meta(self):
        github = VenueResult("github_code", "ok", (KEY,), (PriorArtHit("github_code", KEY, "AFTD witness", WITNESS),))
        unavailable = VenueResult("lefttosolve", "error", (KEY,), (), "HTTP 429")
        question = dict(question="TruthMines.Demo.Question", statement="An open question", in_library="Open", keys=[KEY], path="TruthMines/Demo.lean")
        with TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / "data"
            out.mkdir()
            seed_meta = {
                "collections": [],
                "generated_at": "2026-11-30T10:00:00Z",
                "mode": "full",
                "recall": {"caught": 0, "total": 7, "cases": []},
                "recent_activity": {
                    "snapshot": {"then_date": "2026-11-01", "then_commit": "abc", "now_date": "2026-11-30", "now_commit": "existing-commit"},
                    "flips": [],
                    "formal_conjectures_areas": [],
                    "repositories": [],
                },
                "sources": {"metrics": {"collection_open": 100}, "venue_health": {}, "hexagon_works_by_field": {}, "kourovka_edition": {}, "mention_coverage": {}},
                "totals": {},
            }
            (out / "meta.json").write_text(json.dumps(seed_meta), encoding="utf-8")
            argv = ["--mentions-only", "--out", str(out), "--atlas-out", str(root / "atlas.html"), "--cache", str(root)]
            with (
                patch("sys.stdout", io.StringIO()),
                patch("build.git", return_value="https://github.com/example/library.git"),
                patch("build.questions", return_value=[question]),
                patch("tools.check_prior_art.run_prior_art_check", return_value=report(github, unavailable)),
            ):
                main(argv)

            updated_meta = json.loads((out / "meta.json").read_text(encoding="utf-8"))
            self.assertEqual(updated_meta["recent_activity"]["snapshot"]["now_commit"], "existing-commit")
            self.assertEqual(updated_meta["sources"]["metrics"]["collection_open"], 100)
            self.assertEqual(updated_meta["sources"]["mention_coverage"][KEY]["lefttosolve"]["status"], "error")
            self.assertTrue(
                any(case["shown"] and case["where"] == WITNESS for case in updated_meta["recall"]["cases"])
            )
            self.assertTrue((root / "atlas.html").is_file())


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

    def test_load_oma_settled_elsewhere_reads_top_and_subfiles_and_handles_missing_cache(self):
        import json as _json

        self.assertIn("/data/settled_elsewhere.json", OMA_SPARSE_PATHS)
        self.assertIn("/data/settled_elsewhere/", OMA_SPARSE_PATHS)
        self.assertEqual(load_oma_settled_elsewhere(oma_cache=None), set())

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertEqual(load_oma_settled_elsewhere(oma_cache=root / "missing"), set())

            oma_cache = root / "oma"
            settled_dir = oma_cache / "data" / "settled_elsewhere"
            settled_dir.mkdir(parents=True)
            (oma_cache / "data" / "settled_elsewhere.json").write_text(
                _json.dumps({"entries": {"Erdos173.erdos_173": {"reason": "Proved"}}}),
                encoding="utf-8",
            )
            (settled_dir / "registries.json").write_text(
                _json.dumps(
                    {
                        "entries": {
                            "Green64.green_64": {"reason": "Proved"},
                            "MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area": {"reason": "Proved"},
                        }
                    }
                ),
                encoding="utf-8",
            )
            (settled_dir / "not_open.json").write_text(
                _json.dumps({"entries": {"oeis-a004767": {"reason": "Not an open problem"}}}),
                encoding="utf-8",
            )
            (settled_dir / "libraries.json").write_text(
                _json.dumps({"entries": {"Arxiv.«2601.12345».conj": {"reason": "Formalized"}}}),
                encoding="utf-8",
            )
            (settled_dir / "malformed.json").write_text("{not valid json", encoding="utf-8")

            loaded = load_oma_settled_elsewhere(oma_cache=oma_cache)
            self.assertEqual(
                loaded,
                {
                    "Erdos173.erdos_173",
                    "Green64.green_64",
                    "MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area",
                    "oeis-a004767",
                    "Arxiv.2601.12345.conj",
                },
            )

            # elsewhere_cleared.json overturns false-positive solved-elsewhere reports (case-insensitively).
            (oma_cache / "data" / "elsewhere_cleared.json").write_text(
                _json.dumps({"about": "Cleared", "entries": {"green64.green_64": {"reason": "Not prior work"}}}),
                encoding="utf-8",
            )
            self.assertIn("/data/elsewhere_cleared.json", OMA_SPARSE_PATHS)
            self.assertIn("/data/placeholders.json", OMA_SPARSE_PATHS)
            self.assertIn("/data/statements.json", OMA_SPARSE_PATHS)
            self.assertIn("/data/extra2.json", OMA_SPARSE_PATHS)
            self.assertEqual(load_oma_elsewhere_cleared(oma_cache=oma_cache), {"green64.green_64"})
            cleared_loaded = load_oma_settled_elsewhere(oma_cache=oma_cache)
            self.assertNotIn("Green64.green_64", cleared_loaded)
            self.assertIn("Erdos173.erdos_173", cleared_loaded)

            # placeholders.json sets oma_override='placeholder' with lower precedence than claimed/solved.
            (oma_cache / "data" / "placeholders.json").write_text(
                _json.dumps({"BusyBeaver.BB_6": ["BusyBeaver.BB_6.answer"], "Erdos173.erdos_173": ["Erdos173.erdos_173.answer"]}),
                encoding="utf-8",
            )
            self.assertEqual(load_oma_placeholders(oma_cache=oma_cache), {"BusyBeaver.BB_6", "Erdos173.erdos_173"})
            matched_ph = oma_status_overrides(
                [
                    {"declaration": "BusyBeaver.BB_6", "path": "FormalConjectures/Other/BB.lean", "source": "Other"},
                    {"declaration": "Erdos173.erdos_173", "path": "FormalConjectures/ErdosProblems/173.lean", "source": "ErdosProblems"},
                    {"declaration": "Green64.green_64", "path": "FormalConjectures/GreensOpenProblems/64.lean", "source": "GreensOpenProblems"},
                ],
                entries=[],
                oma_cache=oma_cache,
            )
            self.assertEqual(matched_ph.get("BusyBeaver.BB_6"), "placeholder")
            self.assertEqual(matched_ph.get("Erdos173.erdos_173"), "solved")
            self.assertNotIn("Green64.green_64", matched_ph)

    def test_oma_status_overrides_matches_settled_elsewhere_and_preserves_solved_precedence(self):
        import json as _json

        open_records = [
            {
                "declaration": "Erdos173.erdos_173",
                "path": "FormalConjectures/ErdosProblems/173.lean",
                "source": "ErdosProblems",
            },
            {
                "declaration": "Green64.green_64",
                "path": "FormalConjectures/GreenOpenProblems/64.lean",
                "source": "GreenOpenProblems",
            },
            {
                "declaration": "MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area",
                "path": "FormalConjectures/Wikipedia/MovingSofa.lean",
                "source": "Wikipedia",
            },
            {
                "declaration": "Arxiv.«2601.12345».conj",
                "path": "FormalConjectures/Arxiv/2601.12345/Main.lean",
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
            settled_dir = oma_cache / "data" / "settled_elsewhere"
            settled_dir.mkdir(parents=True)
            (settled_dir / "registries.json").write_text(
                _json.dumps(
                    {
                        "entries": {
                            "Erdos173.erdos_173": {"reason": "Proved"},
                            "green64.green_64": {"reason": "Proved (case normalization check)"},
                            "MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area": {"reason": "Proved"},
                            "Arxiv.2601.12345.conj": {"reason": "Proved"},
                            "LennonPittel.lennon_pittel_conjecture.R1.H1": {"reason": "Subgoal only"},
                        }
                    }
                ),
                encoding="utf-8",
            )
            matched = oma_status_overrides(
                open_records,
                entries=[{"id": "erdos-173", "status": "claimed", "title": "Erdos173.erdos_173", "summary": "", "sources": []}],
                oma_cache=oma_cache,
                open_pr_names={"Erdos173.erdos_173"},
            )
            self.assertEqual(matched.get("Erdos173.erdos_173"), "solved")
            self.assertEqual(matched.get("Green64.green_64"), "solved")
            self.assertEqual(matched.get("MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area"), "solved")
            self.assertEqual(matched.get("Arxiv.«2601.12345».conj"), "solved")
            self.assertNotIn("LennonPittel.lennon_pittel_conjecture", matched)

    def test_parse_erdos_problems_yaml_and_status_mapping(self):
        sample_yaml = """
- number: "1"
  prize: "$500"
  formal_status:
    state: "Lean"
  status:
    state: "disproved (Lean)"
    last_update: "2026-09-03"
  formalized:
    state: "yes"
  forum:
    posts: 6
    proof_claims: 4

- number: "3"
  informal_status:
    state: "open"
  formal_status:
    state: "Lean"
    note: "Linked as formal proof.
      Not yet digested by a human reader."
  status:
    state: "open (Lean)"
  formalized:
    state: "yes"
  forum:
    posts: 2

- number: "4"
  status:
    state: "open"
  oeis: ["A002386",
    "A002387"]
  formalized:
    state: "yes"

  forum:
    posts: 6
    proof_claims: 3

- number: "601"
  status:
    state: "not provable"
  formalized:
    state: "yes"

- number: "623"
  status:
    state: "independent"
  formalized:
    state: "yes"

- number: "1168"
  status:
    state: "not disprovable"
  formalized:
    state: "yes"

- number: "857"
  status:
    state: "proved"
  formalized:
    state: "yes"

- number: "321"
  formal_status:
    state: "Lean"
  status:
    state: "solved (Lean)"
  formalized:
    state: "yes"

- number: "200"
  formal_status:
    state: "Lean"
  status:
    state: "proved (Lean)"
  formalized:
    state: "yes"

- number: "1020"
  status:
    state: "falsifiable"
  formalized:
    state: "yes"
  forum:
    proof_claims: 1

- number: "1021"
  formal_status:
    state: "Lean"
  status:
    state: "falsifiable (Lean)"
  formalized:
    state: "yes"

- number: "1022"
  status:
    state: "decidable (Lean)"
  formalized:
    state: "yes"

- number: "1023"
  formal_status:
    state: "Lean"
  status:
    state: "open"
  formalized:
    state: "yes"

- number: "1024"
  status: "open"
  formal_status: "Lean"
  formalized: "yes"

- number: "1025"
  formal_status:
    state: "unformalized"
  status:
    state: "open"
  formalized:
    state: "yes"
  forum:
    proof_claims: 0

- number: "5"
  status:
    state: "open"
  formalized:
    state: "no"
"""
        parsed = parse_erdos_problems_yaml(sample_yaml)
        self.assertEqual(
            set(parsed),
            {
                "1", "3", "4", "601", "623", "1168", "857", "321", "200",
                "1020", "1021", "1022", "1023", "1024", "1025", "5",
            },
        )
        self.assertEqual(parsed["1"]["status"], "disproved (Lean)")
        self.assertEqual(parsed["1"]["formal_status"], "Lean")
        self.assertEqual(parsed["1"]["formalized"], "yes")
        self.assertEqual(parsed["1"]["proof_claims"], 4)
        self.assertEqual(parsed["3"]["formal_status"], "Lean")
        self.assertEqual(parsed["4"]["proof_claims"], 3)
        self.assertEqual(parsed["1023"]["formal_status"], "Lean")
        self.assertEqual(parsed["1024"]["formal_status"], "Lean")
        self.assertEqual(parsed["1025"]["formal_status"], "unformalized")
        self.assertEqual(parsed["5"]["formalized"], "no")

        self.assertEqual(erdos_problem_status(parsed["1"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["3"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["4"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["601"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["623"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["1168"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["857"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["321"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["200"]), "solved")
        self.assertEqual(erdos_problem_status(parsed["1020"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["1021"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["1022"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["1023"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["1024"]), "claimed")
        self.assertEqual(erdos_problem_status(parsed["1025"]), "")
        self.assertEqual(erdos_problem_status(parsed["5"]), "")

    def test_load_erdos_problem_statuses_caches_and_falls_back_on_network_failure(self):
        yaml_text = (
            '- number: "321"\n'
            '  status:\n'
            '    state: "solved"\n'
            '- number: "10"\n'
            '  status:\n'
            '    state: "open"\n'
            '  forum:\n'
            '    proof_claims: 2\n'
            '- number: "5"\n'
            '  status:\n'
            '    state: "open"\n'
        )
        with TemporaryDirectory() as tmp:
            cache_file = Path(tmp) / "erdos-problems.yaml"
            statuses = load_erdos_problem_statuses(erdos_cache=cache_file, fetcher=lambda _u: yaml_text)
            self.assertEqual(statuses, {"321": "solved", "10": "claimed"})
            self.assertTrue(cache_file.is_file())

            def failing_fetcher(_url):
                raise OSError("network offline")

            cached = load_erdos_problem_statuses(erdos_cache=cache_file, fetcher=failing_fetcher)
            self.assertEqual(cached, {"321": "solved", "10": "claimed"})

            # Malformed/empty upstream payload must not overwrite a valid cache.
            fallback_empty = load_erdos_problem_statuses(erdos_cache=cache_file, fetcher=lambda _u: "<html>503</html>")
            self.assertEqual(fallback_empty, {"321": "solved", "10": "claimed"})

            no_cache = load_erdos_problem_statuses(erdos_cache=Path(tmp) / "missing.yaml", fetcher=failing_fetcher)
            self.assertEqual(no_cache, {})

    def test_oma_status_overrides_matches_erdos_main_decl_only_without_flagging_variants(self):
        open_records = [
            {
                "declaration": "Erdos321.erdos_321",
                "path": "FormalConjectures/ErdosProblems/321.lean",
                "source": "ErdosProblems",
            },
            {
                "declaration": "Erdos10.erdos_10",
                "path": "FormalConjectures/ErdosProblems/10.lean",
                "source": "ErdosProblems",
            },
            {
                "declaration": "Erdos1044.erdos_1044.variants.fixed_degree",
                "path": "FormalConjectures/ErdosProblems/1044.lean",
                "source": "ErdosProblems",
            },
            {
                "declaration": "Erdos1044.erdos_1044.parts.i",
                "path": "FormalConjectures/ErdosProblems/1044.lean",
                "source": "ErdosProblems",
            },
            {
                "declaration": "Erdos1044.erdos_1044.variants.settled_variant",
                "path": "FormalConjectures/ErdosProblems/1044.lean",
                "source": "ErdosProblems",
            },
        ]
        with patch("build._fetch_erdos_problems_yaml", side_effect=AssertionError("offline test must not hit network")):
            # Offline call without erdos_statuses does not hit network.
            self.assertEqual(oma_status_overrides(open_records, entries=[]), {})

            matched = oma_status_overrides(
                open_records,
                entries=[],
                open_pr_names={"Erdos321.erdos_321"},
                settled_names={"Erdos1044.erdos_1044.variants.settled_variant"},
                erdos_statuses={"321": "solved", "10": "claimed", "1044": "solved"},
            )
        self.assertEqual(matched.get("Erdos321.erdos_321"), "solved")
        self.assertEqual(matched.get("Erdos10.erdos_10"), "claimed")
        self.assertNotIn("Erdos1044.erdos_1044.variants.fixed_degree", matched)
        self.assertNotIn("Erdos1044.erdos_1044.parts.i", matched)
        self.assertEqual(matched.get("Erdos1044.erdos_1044.variants.settled_variant"), "solved")
