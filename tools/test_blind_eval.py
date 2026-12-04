import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blind_eval as be  # noqa: E402
import check_prior_art  # noqa: E402


def make_prior_work(
    *,
    status: str = "none_found",
    venue_status: str = "ok",
    limit: int = check_prior_art.DEFAULT_LIMIT,
    checked_at: str = "2026-12-03T12:00:00Z",
) -> str:
    report = check_prior_art.PriorArtReport(
        checked_at=checked_at,
        upstream_repo="google-deepmind/formal-conjectures",
        queries=("test problem",),
        declarations=(),
        constants=(),
        excluded_repos=(),
        status=status,
        venues=(
            check_prior_art.VenueResult("github_code", venue_status, ("test problem",), ()),
            check_prior_art.VenueResult("arxiv", "ok", ("test problem",), ()),
        ),
        limit=limit,
    )
    return check_prior_art.format_markdown(report)


def run_cli(argv: list[str]) -> tuple[int, str, str]:
    stdout = io.StringIO()
    stderr = io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        code = be.main(argv)
    return code, stdout.getvalue(), stderr.getvalue()


def build_sample_repo(root: Path) -> None:
    # 1. Exact normalized match across experiments/, TruthMines/, and papers/
    exp_alpha = root / "experiments" / "alpha-bound"
    exp_alpha.mkdir(parents=True)
    (exp_alpha / "README.md").write_text(
        "# Alpha constant upper bound\n\nWe prove alpha <= 3/4 via exact rational certificates.\n",
        encoding="utf-8",
    )
    (exp_alpha / "prior-work.md").write_text(make_prior_work(), encoding="utf-8")
    (exp_alpha / "verify_alpha.py").write_text("print('ok')\n", encoding="utf-8")
    (exp_alpha / "test_alpha.py").write_text("assert True\n", encoding="utf-8")

    lean_alpha = root / "TruthMines" / "AlphaBound"
    lean_alpha.mkdir(parents=True)
    (lean_alpha / "Main.lean").write_text(
        "import Mathlib.Data.Nat.Basic\n"
        "-- theorem not_counted : True := trivial\n"
        "/- lemma also_not_counted : True := trivial -/\n"
        'def note := "theorem string_not_counted"\n'
        "theorem alpha_main : True := trivial\n"
        "private lemma alpha_helper : True := trivial\n",
        encoding="utf-8",
    )
    # Non-topic top-level Lean file should be ignored as a unit.
    (root / "TruthMines" / "Frontier.lean").write_text("def frontierMarker := 1\n", encoding="utf-8")

    paper_alpha = root / "papers" / "alpha-bound"
    paper_alpha.mkdir(parents=True)
    (paper_alpha / "main.tex").write_text("\\title{Alpha Paper}\n", encoding="utf-8")

    # 2. Explicit README reference to TruthMines/<Topic> + assert line + incomplete prior-work + lean static issue
    exp_beta = root / "experiments" / "beta-search"
    exp_beta.mkdir(parents=True)
    (exp_beta / "README.md").write_text(
        "# Beta search\n\nCompanion scripts for `TruthMines/BetaTheory`.\n",
        encoding="utf-8",
    )
    (exp_beta / "prior-work.md").write_text(
        make_prior_work(status="incomplete", venue_status="error"), encoding="utf-8"
    )
    (exp_beta / "independent_beta.py").write_text("assert 1 == 1\n", encoding="utf-8")

    lean_beta = root / "TruthMines" / "BetaTheory"
    lean_beta.mkdir(parents=True)
    (lean_beta / "Proof.lean").write_text(
        "import Mathlib\n"
        "theorem beta_thm : True := by sorry\n",
        encoding="utf-8",
    )

    # 3. Prefix-linked paper: papers/hadwiger-covering-bounds -> experiments/hadwiger-covering
    exp_hadwiger = root / "experiments" / "hadwiger-covering"
    exp_hadwiger.mkdir(parents=True)
    (exp_hadwiger / "README.md").write_text(
        "# Hadwiger covering\n\nImproves covering numbers in dimension 4.\n",
        encoding="utf-8",
    )
    (exp_hadwiger / "prior-work.md").write_text(make_prior_work(), encoding="utf-8")
    (exp_hadwiger / "verify.py").write_text("print('verified')\n", encoding="utf-8")

    paper_hadwiger = root / "papers" / "hadwiger-covering-bounds"
    paper_hadwiger.mkdir(parents=True)
    (paper_hadwiger / "main.tex").write_text("\\title{Hadwiger Covering Bounds}\n", encoding="utf-8")

    # 4. Pure-Lean topic with no experiments/ folder
    lean_pure = root / "TruthMines" / "KuperbergQuadrilateral"
    lean_pure.mkdir(parents=True)
    (lean_pure / "MainBound.lean").write_text(
        "import Mathlib.Data.Real.Basic\n"
        "/-!\n"
        "# Circumscribed quadrilateral bound\n\n"
        "Every planar convex body fits inside a quadrilateral of area at most 141/100 times its area.\n"
        "-/\n"
        "theorem quad_bound : True := trivial\n",
        encoding="utf-8",
    )

    # 5. Unmatched standalone paper preserved so zero papers are lost
    paper_solo = root / "papers" / "standalone-monograph"
    paper_solo.mkdir(parents=True)
    (paper_solo / "main.tex").write_text(
        "\\title{Standalone Monograph on Bounds}\n"
        "\\begin{abstract}A self-contained proof of a classical inequality.\\end{abstract}\n",
        encoding="utf-8",
    )

    # 6. Additional unformalized experiment for shuffle/limit tests + explicit paper ref + curated co-ref
    exp_delta = root / "experiments" / "delta-certificate"
    exp_delta.mkdir(parents=True)
    (exp_delta / "README.md").write_text(
        "# Delta certificate\n\nCertifies a sharper lower bound for delta.\n",
        encoding="utf-8",
    )
    # No prior-work.md -> "missing"

    exp_eps = root / "experiments" / "epsilon-core"
    exp_eps.mkdir(parents=True)
    (exp_eps / "README.md").write_text(
        "# Epsilon core\n\nNumerical checks for epsilon.\n",
        encoding="utf-8",
    )
    lean_eps = root / "TruthMines" / "EpsFormal"
    lean_eps.mkdir(parents=True)
    (lean_eps / "Basic.lean").write_text("theorem eps_ok : True := trivial\n", encoding="utf-8")

    paper_combo = root / "papers" / "combined-density-notes"
    paper_combo.mkdir(parents=True)
    (paper_combo / "SUBMISSION.md").write_text(
        "- **Title**: Combined Density Notes\n"
        "- Links `experiments/delta-certificate`.\n",
        encoding="utf-8",
    )

    # Optional curated.csv providing field/tier/status metadata and an exp+Lean co-reference
    fm = root / "frontier-map"
    fm.mkdir()
    (fm / "curated.csv").write_text(
        "id,title,field,tier,status,verification,attention,boundary,evidence,evidence_date,verified_at,source_url,watch_query,aliases\n"
        "alpha-problem,Alpha,math.CO,landmark,bounded,lean,ours,b,See experiments/alpha-bound,2026-12-03,2026-12-03,https://example.invalid,q,a\n"
        "kuperberg-quad,Kuperberg,math.MG,frontier,bounded,lean,ours,b,See TruthMines/KuperbergQuadrilateral,2026-12-03,2026-12-03,https://example.invalid,q,a\n"
        "hadwiger-covering,Hadwiger,math.MG,landmark,open,none,ours,b,text,2026-12-03,2026-12-03,https://example.invalid,q,a\n"
        "epsilon-conjecture,Epsilon,math.NT,frontier,bounded,lean,ours,b,Combines experiments/epsilon-core and TruthMines/EpsFormal,2026-12-03,2026-12-03,https://example.invalid,q,a\n",
        encoding="utf-8",
    )


class PortfolioAndPacketTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        build_sample_repo(self.root)

    def test_collect_portfolio_links_companions_and_computes_live_profiles(self) -> None:
        units = {u.slug: u for u in be.collect_portfolio(self.root)}
        self.assertEqual(
            sorted(units),
            [
                "alpha-bound",
                "beta-search",
                "delta-certificate",
                "epsilon-core",
                "hadwiger-covering",
                "kuperberg-quadrilateral",
                "standalone-monograph",
            ],
        )

        alpha = units["alpha-bound"]
        self.assertEqual(alpha.experiment_path, "experiments/alpha-bound")
        self.assertEqual(alpha.lean_paths, ("TruthMines/AlphaBound",))
        self.assertEqual(alpha.paper_path, "papers/alpha-bound")
        self.assertEqual(alpha.catalog_field, "math.CO")
        self.assertEqual(alpha.catalog_tier, "landmark")
        self.assertEqual(alpha.catalog_status, "bounded")
        self.assertTrue(alpha.profile.has_lean)
        self.assertEqual(alpha.profile.lean_files, 1)
        self.assertEqual(alpha.profile.lean_theorems, 2)
        self.assertEqual(alpha.profile.lean_static_issues, ())
        self.assertEqual(alpha.profile.python_verifiers, 1)
        self.assertEqual(alpha.profile.verifier_assert_lines, 0)
        self.assertEqual(alpha.profile.test_files, 1)
        self.assertEqual(alpha.profile.prior_work_status, "complete")
        self.assertEqual(alpha.profile.prior_work_venues, ("github_code", "arxiv"))
        self.assertEqual(alpha.profile.prior_work_date, "2026-12-03")
        self.assertTrue(alpha.profile.has_paper)

        beta = units["beta-search"]
        self.assertEqual(beta.lean_paths, ("TruthMines/BetaTheory",))
        self.assertEqual(beta.profile.prior_work_status, "incomplete")
        self.assertEqual(beta.profile.verifier_assert_lines, 1)
        self.assertGreaterEqual(len(beta.profile.lean_static_issues), 2)

        hadwiger = units["hadwiger-covering"]
        self.assertEqual(hadwiger.paper_path, "papers/hadwiger-covering-bounds")
        self.assertTrue(hadwiger.profile.has_paper)

        pure_lean = units["kuperberg-quadrilateral"]
        self.assertIsNone(pure_lean.experiment_path)
        self.assertEqual(pure_lean.lean_paths, ("TruthMines/KuperbergQuadrilateral",))
        self.assertEqual(pure_lean.title, "Circumscribed quadrilateral bound")
        self.assertIn("141/100", pure_lean.claim_summary)
        self.assertEqual(pure_lean.catalog_field, "math.MG")
        self.assertEqual(pure_lean.catalog_tier, "frontier")

        solo = units["standalone-monograph"]
        self.assertEqual(solo.paper_path, "papers/standalone-monograph")
        self.assertEqual(solo.title, "Standalone Monograph on Bounds")
        self.assertIn("classical inequality", solo.claim_summary)
        self.assertTrue(solo.profile.has_paper)

        delta = units["delta-certificate"]
        self.assertEqual(delta.profile.prior_work_status, "missing")
        self.assertEqual(delta.paper_path, "papers/combined-density-notes")

        eps = units["epsilon-core"]
        self.assertEqual(eps.lean_paths, ("TruthMines/EpsFormal",))
        self.assertEqual(eps.catalog_field, "math.NT")

    def test_inventory_cli_reports_accurate_summary_counts(self) -> None:
        code, out, err = run_cli(["inventory", "--root", str(self.root), "--format", "json"])
        self.assertEqual(code, 0, err)
        payload = json.loads(out)
        self.assertEqual(
            payload["summary"],
            {
                "total_results": 7,
                "lean_backed": 4,
                "paper_backed": 4,
                "assert_free_python_verifiers": 2,
                "complete_prior_work": 2,
            },
        )

        code_md, out_md, _ = run_cli(["inventory", "--root", str(self.root)])
        self.assertEqual(code_md, 0)
        self.assertIn("Total results: 7", out_md)
        self.assertIn("`kuperberg-quadrilateral`", out_md)

    def test_packet_blind_strips_tier_status_and_shuffles_deterministically(self) -> None:
        code1, out1, _ = run_cli(
            ["packet", "--root", str(self.root), "--blind", "--seed", "7", "--format", "json"]
        )
        code2, out2, _ = run_cli(
            ["packet", "--root", str(self.root), "--blind", "--seed", "7", "--format", "json"]
        )
        code3, out3, _ = run_cli(
            ["packet", "--root", str(self.root), "--blind", "--seed", "99", "--format", "json"]
        )
        self.assertEqual((code1, code2, code3), (0, 0, 0))

        p1 = json.loads(out1)
        p2 = json.loads(out2)
        p3 = json.loads(out3)
        slugs1 = [item["slug"] for item in p1["items"]]
        slugs2 = [item["slug"] for item in p2["items"]]
        slugs3 = [item["slug"] for item in p3["items"]]

        self.assertEqual(slugs1, slugs2)
        self.assertNotEqual(slugs1, slugs3)
        for item in p1["items"]:
            self.assertNotIn("catalog_tier", item)
            self.assertNotIn("catalog_status", item)
        self.assertIn("rubric", p1)
        self.assertIn("expected_schema", p1)

        # Markdown blind output also hides tier/status labels.
        code_md, out_md, _ = run_cli(["packet", "--root", str(self.root), "--blind", "--seed", "7"])
        self.assertEqual(code_md, 0)
        self.assertNotIn("tier=`landmark`", out_md)
        self.assertNotIn("status=`bounded`", out_md)
        self.assertIn("field=`math.CO`", out_md)

    def test_packet_no_blind_limit_and_only_unformalized(self) -> None:
        code, out, _ = run_cli(
            [
                "packet",
                "--root",
                str(self.root),
                "--no-blind",
                "--only-unformalized",
                "--limit",
                "2",
                "--format",
                "json",
            ]
        )
        self.assertEqual(code, 0)
        payload = json.loads(out)
        self.assertFalse(payload["blind"])
        self.assertEqual([i["slug"] for i in payload["items"]], ["delta-certificate", "hadwiger-covering"])
        self.assertEqual(payload["items"][1]["catalog_tier"], "landmark")
        self.assertEqual(payload["items"][1]["catalog_status"], "open")

        code_bad, _, err_bad = run_cli(["packet", "--root", str(self.root), "--limit", "0"])
        self.assertEqual(code_bad, 2)
        self.assertIn("--limit", err_bad)


class AggregateScorecardsTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def write_json(self, name: str, data: object) -> Path:
        path = self.root / name
        path.write_text(json.dumps(data), encoding="utf-8")
        return path

    def test_aggregates_borda_spread_means_and_deterministic_modal_tiebreak(self) -> None:
        sc1 = self.write_json(
            "judge_a.json",
            {
                "judge": "model-a",
                "rankings": [
                    {
                        "slug": "alpha",
                        "rank": 1,
                        "stature": 5,
                        "completeness": 4,
                        "verification": 5,
                        "next_action": "palomar",
                        "weakness": "Needs manuscript polish.",
                    },
                    {
                        "slug": "beta",
                        "rank": 2,
                        "stature": 4,
                        "completeness": 3,
                        "verification": 4,
                        "next_action": "lean",
                        "weakness": "Not yet in Lean.",
                    },
                    {
                        "slug": "gamma",
                        "rank": 3,
                        "next_action": "hold",
                    },
                ],
            },
        )
        sc2 = self.write_json(
            "judge_b.json",
            {
                "judge": "model-b",
                "rankings": [
                    {
                        "slug": "beta",
                        "rank": 1,
                        "stature": 5,
                        "completeness": 5,
                        "verification": 4,
                        "next_action": "hexagon",
                        "weakness": "Needs wider prior-art check.",
                    },
                    {
                        "slug": "alpha",
                        "rank": 3,
                        "stature": 3,
                        "completeness": 4,
                        "verification": 5,
                        "next_action": "palomar",
                        "weakness": "Narrow margin.",
                    },
                    {
                        "slug": "gamma",
                        "rank": 2,
                        "stature": 3,
                        "next_action": "paper",
                    },
                ],
            },
        )

        code, out, err = run_cli(["aggregate", str(sc1), str(sc2), "--format", "json"])
        self.assertEqual(code, 0, err)
        payload = json.loads(out)
        rows = payload["consensus"]
        self.assertEqual([r["slug"] for r in rows], ["beta", "alpha", "gamma"])

        # pool_size = 3:
        # beta: ranks (2, 1) -> borda = (4-2) + (4-1) = 5, mean=1.5, spread=1, actions {lean:1, hexagon:1} -> "hexagon"
        beta = rows[0]
        self.assertEqual(beta["borda_points"], 5)
        self.assertAlmostEqual(beta["mean_rank"], 1.5)
        self.assertEqual(beta["rank_spread"], 1)
        self.assertEqual(beta["judges_ranked"], 2)
        self.assertAlmostEqual(beta["mean_stature"], 4.5)
        self.assertAlmostEqual(beta["mean_completeness"], 4.0)
        self.assertAlmostEqual(beta["mean_verification"], 4.0)
        self.assertEqual(beta["modal_next_action"], "hexagon")
        self.assertEqual(beta["judge_ranks"], {"model-a": 2, "model-b": 1})
        self.assertEqual(beta["weaknesses"], ["Not yet in Lean.", "Needs wider prior-art check."])

        # alpha: ranks (1, 3) -> borda = 3 + 1 = 4, spread=2, modal="palomar"
        alpha = rows[1]
        self.assertEqual(alpha["borda_points"], 4)
        self.assertEqual(alpha["rank_spread"], 2)
        self.assertEqual(alpha["modal_next_action"], "palomar")

        # gamma: ranks (3, 2) -> borda = 1 + 2 = 3, optional scores None except stature=3.0
        gamma = rows[2]
        self.assertEqual(gamma["borda_points"], 3)
        self.assertAlmostEqual(gamma["mean_stature"], 3.0)
        self.assertIsNone(gamma["mean_completeness"])
        self.assertEqual(gamma["modal_next_action"], "hold")

        code_md, out_md, _ = run_cli(["aggregate", str(sc1), str(sc2)])
        self.assertEqual(code_md, 0)
        self.assertIn("`beta`", out_md)
        self.assertIn("model-a=2, model-b=1", out_md)

    def test_rejects_invalid_scorecards_and_duplicate_judges(self) -> None:
        cases = [
            ("empty_judge.json", {"judge": "", "rankings": [{"slug": "a", "rank": 1}]}),
            ("empty_rankings.json", {"judge": "j1", "rankings": []}),
            (
                "dup_slug.json",
                {
                    "judge": "j1",
                    "rankings": [{"slug": "a", "rank": 1}, {"slug": "a", "rank": 2}],
                },
            ),
            ("zero_rank.json", {"judge": "j1", "rankings": [{"slug": "a", "rank": 0}]}),
            ("bool_rank.json", {"judge": "j1", "rankings": [{"slug": "a", "rank": True}]}),
            (
                "score_out_of_range.json",
                {"judge": "j1", "rankings": [{"slug": "a", "rank": 1, "stature": 6}]},
            ),
            (
                "bool_score.json",
                {"judge": "j1", "rankings": [{"slug": "a", "rank": 1, "verification": False}]},
            ),
        ]
        for filename, data in cases:
            with self.subTest(case=filename):
                path = self.write_json(filename, data)
                code, _, err = run_cli(["aggregate", str(path)])
                self.assertEqual(code, 2, f"expected exit 2 for {filename}")
                self.assertIn("Error:", err)

        dup1 = self.write_json("d1.json", {"judge": "same", "rankings": [{"slug": "a", "rank": 1}]})
        dup2 = self.write_json("d2.json", {"judge": "same", "rankings": [{"slug": "a", "rank": 1}]})
        code_dup, _, err_dup = run_cli(["aggregate", str(dup1), str(dup2)])
        self.assertEqual(code_dup, 2)
        self.assertIn("Duplicate judge", err_dup)


if __name__ == "__main__":
    unittest.main()
