import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import search_arsenal as sa  # noqa: E402


def run_cli(argv: list[str]) -> tuple[int, str, str]:
    stdout = io.StringIO()
    stderr = io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        code = sa.main(argv)
    return code, stdout.getvalue(), stderr.getvalue()


def build_synthetic_repo(root: Path) -> None:
    # 1. Clean Lean package with nested comments, strings, all declaration kinds, and docstrings
    null_pkg = root / "TruthMines" / "NullstellensatzLab"
    null_pkg.mkdir(parents=True)
    (null_pkg / "Basic.lean").write_text(
        "import Mathlib.Combinatorics.Nullstellensatz\n"
        "import Mathlib.Data.Rat.Defs\n\n"
        "/-!\n"
        "# Combinatorial Nullstellensatz Toolkit\n\n"
        "Computable Alon-Tarsi coefficient engine with exact rational bounds and zero sorry or native_decide.\n"
        "-/\n\n"
        "-- theorem comment_only_decl : True := by sorry\n"
        "/- outer comment\n"
        "   /- nested comment with @[megatheorem] and axiom bad : False -/\n"
        "   lemma nested_ignored : True := by native_decide\n"
        "-/\n\n"
        "namespace TruthMines.NullstellensatzLab\n\n"
        '/-- A string literal mentioning "sorry", `native_decide`, and `axiom` is harmless. -/\n'
        'def docNote : String := "theorem fake_in_string : True := by sorry"\n\n'
        "def rawNote : String := r#\"@[megatheorem] axiom raw_fake : False\"#\n\n"
        "def quoteChar : Char := '\"'\n\n"
        "/-- Recursively computes graph polynomial coefficients. -/\n"
        "@[simp]\n"
        "def coeffRec (n : Nat) : Int\n"
        "  | 0 => 1\n"
        "  | k + 1 => coeffRec k\n\n"
        "/-- Main Alon-Tarsi nonvanishing theorem. -/\n"
        "theorem exists_ne_of_coeffRec (n : Nat) (h : coeffRec n ≠ 0) : True := by\n"
        "  decide\n\n"
        "private lemma internal_helper : True := trivial\n\n"
        "lemma public_helper (x : Rat) : x = x := rfl\n\n"
        "abbrev CoeffTable := List Rat\n\n"
        "structure Witness where\n"
        "  degree : Nat\n\n"
        "inductive SignValue : Type\n"
        "  | pos\n"
        "  | neg\n\n"
        "class HasCertificate (α : Type) where\n"
        "  check : α → Bool\n\n"
        "instance instWitnessCert : HasCertificate Witness where\n"
        "  check _ := true\n\n"
        "instance : Inhabited SignValue where\n"
        "  default := .pos\n\n"
        "def sorryAxCheck : Nat := 0\n"
        "def collectAxioms : Nat := 1\n\n"
        "end TruthMines.NullstellensatzLab\n",
        encoding="utf-8",
    )

    # 2. Clean Lean package relying on README.md fallback (no /-! module doc)
    sdp_pkg = root / "TruthMines" / "KroneckerCert"
    sdp_pkg.mkdir(parents=True)
    (sdp_pkg / "README.md").write_text(
        "# Pure-kernel Kronecker SDP certificate checker\n\n"
        "Provides positive semidefinite Gram matrix bounds.\n",
        encoding="utf-8",
    )
    (sdp_pkg / "Core.lean").write_text(
        "namespace TruthMines.KroneckerCert\n\n"
        "theorem psd_gram_bound (n : Nat) : n = n := by\n"
        "  decide +kernel\n\n"
        "end TruthMines.KroneckerCert\n",
        encoding="utf-8",
    )

    # 3. Axiomatic / incomplete Lean files covering all 5 hygiene flags
    bad_pkg = root / "TruthMines" / "FlaggedExamples"
    bad_pkg.mkdir(parents=True)
    (bad_pkg / "Challenge.lean").write_text(
        "/-! Open challenge stub with sorry. -/\n"
        "theorem open_challenge_stub : True := by\n"
        "  sorry\n",
        encoding="utf-8",
    )
    (bad_pkg / "RawAxiom.lean").write_text(
        "axiom external_oracle : Prop\n"
        "theorem derived_from_oracle : True := trivial\n",
        encoding="utf-8",
    )
    (bad_pkg / "NativeDecide.lean").write_text(
        "theorem fast_native : 1 + 1 = 2 := by\n"
        "  native_decide\n",
        encoding="utf-8",
    )
    (bad_pkg / "Mega.lean").write_text(
        '@[megatheorem "Main Paper Thm 1.1"]\n'
        "theorem mega_result : True := trivial\n",
        encoding="utf-8",
    )
    (bad_pkg / "MegaCor.lean").write_text(
        "@[\n"
        "  simp,\n"
        "  megatheorem_corollary\n"
        "]\n"
        "theorem mega_cor : True := trivial\n",
        encoding="utf-8",
    )

    # 4. Experiment verifiers (including nested verifier, README fallback, excluded test_ and helper)
    exp_null = root / "experiments" / "online-colouring"
    exp_null.mkdir(parents=True)
    (exp_null / "verify_colouring.py").write_text(
        '"""Verify Alon-Tarsi Nullstellensatz certificates with exact rational arithmetic.\n\n'
        'Checks graph edge colourings independently.\n"""\n'
        "from fractions import Fraction\n\n"
        "def _private_helper():\n"
        "    return 1\n\n"
        "def check_polynomial_coeff(n):\n"
        "    return Fraction(n, 1)\n\n"
        "def verify_all():\n"
        "    return check_polynomial_coeff(2)\n",
        encoding="utf-8",
    )
    (exp_null / "test_colouring.py").write_text(
        '"""Unit test that must NOT be indexed as a verifier."""\n'
        "def test_ok():\n"
        "    pass\n",
        encoding="utf-8",
    )
    (exp_null / "search_helper.py").write_text(
        '"""Search driver that must NOT be indexed as a verifier."""\n'
        "def run_search():\n"
        "    pass\n",
        encoding="utf-8",
    )

    exp_nested = root / "experiments" / "oriented-chirotope"
    (exp_nested / "independent").mkdir(parents=True)
    (exp_nested / "README.md").write_text(
        "# Oriented matroid chirotope verifier\n\nChecks realization space obstructions.\n",
        encoding="utf-8",
    )
    (exp_nested / "independent" / "check_signs.py").write_text(
        "def verify_chirotope_signs(signs):\n"
        "    return bool(signs)\n",
        encoding="utf-8",
    )


def build_synthetic_paperlib(root: Path, *, nested_paperlib_dir: bool = True) -> None:
    base = root / "PaperLib" if nested_paperlib_dir else root
    pkg = base / "ConvexPapers"
    pkg.mkdir(parents=True)
    (pkg / "CleanLemma.lean").write_text(
        "/-! Elementary convex hull lemma proved completely in Lean. -/\n"
        "namespace PaperLib.ConvexPapers\n"
        "theorem clean_convex_lemma : True := trivial\n"
        "end PaperLib.ConvexPapers\n",
        encoding="utf-8",
    )
    (pkg / "AssumedPaper.lean").write_text(
        "/-! Paper theorem assumed via megatheorem attribute. -/\n"
        "namespace PaperLib.ConvexPapers\n"
        "@[megatheorem]\n"
        "theorem paper_megatheorem : True := by sorry\n"
        "end PaperLib.ConvexPapers\n",
        encoding="utf-8",
    )
    (pkg / "AssumedCor.lean").write_text(
        "namespace PaperLib.ConvexPapers\n"
        "@[megatheorem_corollary]\n"
        "theorem paper_mega_cor : True := trivial\n"
        "end PaperLib.ConvexPapers\n",
        encoding="utf-8",
    )


class SearchArsenalLeanExtractionTests(unittest.TestCase):
    def test_extracts_public_declarations_docstrings_and_ignores_comments_and_strings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build_synthetic_repo(root)
            index = sa.build_arsenal_index(root, include_private=False, workers=1)

            self.assertEqual(index.lean_files, 7)
            self.assertEqual(index.verifier_files, 2)
            self.assertEqual(index.paperlib_files, 0)

            basic_items = [
                it for it in index.items if it.path == "TruthMines/NullstellensatzLab/Basic.lean"
            ]
            by_name = {it.name: it for it in basic_items}

            # Module item uses /-! doc and is axiom-clean despite comment/string mentions
            mod = by_name["TruthMines.NullstellensatzLab.Basic"]
            self.assertEqual(mod.kind, "lean-module")
            self.assertIsNone(mod.decl_kind)
            self.assertTrue(mod.axiom_clean)
            self.assertEqual(mod.axiom_flags, ())
            self.assertIn("Combinatorial Nullstellensatz Toolkit", mod.summary)
            self.assertIn("nullstellensatz", mod.tags)
            self.assertIn("exact-rational", mod.tags)
            self.assertIn("decide-kernel", mod.tags)

            # Comments and strings must NOT leak declarations
            for forbidden in (
                "comment_only_decl",
                "nested_ignored",
                "fake_in_string",
                "raw_fake",
                "TruthMines.NullstellensatzLab.internal_helper",
            ):
                self.assertNotIn(forbidden, by_name)

            # All 8 public DeclKinds extracted with namespace qualification
            expected_kinds = {
                "TruthMines.NullstellensatzLab.coeffRec": "def",
                "TruthMines.NullstellensatzLab.exists_ne_of_coeffRec": "theorem",
                "TruthMines.NullstellensatzLab.public_helper": "lemma",
                "TruthMines.NullstellensatzLab.CoeffTable": "abbrev",
                "TruthMines.NullstellensatzLab.Witness": "structure",
                "TruthMines.NullstellensatzLab.SignValue": "inductive",
                "TruthMines.NullstellensatzLab.HasCertificate": "class",
                "TruthMines.NullstellensatzLab.instWitnessCert": "instance",
            }
            for full_name, decl_kind in expected_kinds.items():
                self.assertIn(full_name, by_name)
                item = by_name[full_name]
                self.assertEqual(item.kind, "lean-decl")
                self.assertEqual(item.decl_kind, decl_kind)
                self.assertTrue(item.axiom_clean)

            # Anonymous instance gets synthesized line-stamped name
            anon_instances = [
                it
                for it in basic_items
                if it.decl_kind == "instance" and "instance@L" in it.name
            ]
            self.assertEqual(len(anon_instances), 1)

            # Preceding /-- docstrings attach across @[simp] and multi-line comments
            coeff_item = by_name["TruthMines.NullstellensatzLab.coeffRec"]
            self.assertEqual(
                coeff_item.summary, "Recursively computes graph polynomial coefficients."
            )
            self.assertEqual(coeff_item.signature, "def coeffRec (n : Nat) : Int")

            thm_item = by_name["TruthMines.NullstellensatzLab.exists_ne_of_coeffRec"]
            self.assertEqual(thm_item.summary, "Main Alon-Tarsi nonvanishing theorem.")
            self.assertEqual(
                thm_item.signature,
                "theorem exists_ne_of_coeffRec (n : Nat) (h : coeffRec n ≠ 0) : True",
            )
            self.assertIn("decide-kernel", thm_item.tags)

            # README.md fallback summary when module has no /-! doc
            sdp_mod = next(
                it
                for it in index.items
                if it.name == "TruthMines.KroneckerCert.Core" and it.kind == "lean-module"
            )
            self.assertIn("Pure-kernel Kronecker SDP certificate checker", sdp_mod.summary)
            self.assertIn("sdp-flag-algebra", sdp_mod.tags)
            self.assertIn("decide-kernel", sdp_mod.tags)

    def test_private_declarations_controlled_by_include_private(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build_synthetic_repo(root)

            idx_public = sa.build_arsenal_index(root, include_private=False, workers=1)
            self.assertEqual(
                sa.search_arsenal(idx_public, "internal_helper", include_private=True),
                (),
            )

            idx_all = sa.build_arsenal_index(root, include_private=True, workers=1)
            # Hidden when search_arsenal uses default include_private=False
            self.assertEqual(
                sa.search_arsenal(idx_all, "internal_helper", include_private=False),
                (),
            )
            # Visible when include_private=True
            hits = sa.search_arsenal(idx_all, "internal_helper", include_private=True)
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0].item.name, "TruthMines.NullstellensatzLab.internal_helper")
            self.assertTrue(hits[0].item.signature.startswith("private lemma"))

    def test_nested_namespaces_root_escape_indented_mutual_and_signature_cap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "TruthMines" / "ScopeLab"
            pkg.mkdir(parents=True)
            long_binders = " ".join(f"(arg_{i} : Nat)" for i in range(30))
            (pkg / "Scopes.lean").write_text(
                "namespace Outer.Inner\n"
                "section LocalSec\n"
                "theorem inside_both : True := trivial\n"
                "theorem _root_.global_escaped : True := trivial\n"
                "end LocalSec\n"
                "mutual\n"
                "  def mutual_even : Nat → Bool\n"
                "    | 0 => true\n"
                "    | n + 1 => mutual_odd n\n"
                "  def mutual_odd : Nat → Bool\n"
                "    | 0 => false\n"
                "    | n + 1 => mutual_even n\n"
                "end\n"
                "end Inner\n"
                "theorem in_outer_only : True := trivial\n"
                "end Outer\n"
                f"theorem long_signature {long_binders} : True := trivial\n",
                encoding="utf-8",
            )

            index = sa.build_arsenal_index(root, workers=1)
            by_name = {it.name: it for it in index.items if it.kind == "lean-decl"}

            self.assertIn("Outer.Inner.inside_both", by_name)
            self.assertIn("global_escaped", by_name)
            self.assertIn("Outer.Inner.mutual_even", by_name)
            self.assertIn("Outer.Inner.mutual_odd", by_name)
            self.assertIn("Outer.in_outer_only", by_name)
            self.assertIn("long_signature", by_name)

            long_sig = by_name["long_signature"].signature
            self.assertLessEqual(len(long_sig), sa.MAX_SIGNATURE_CHARS)
            self.assertTrue(long_sig.endswith("..."))


class SearchArsenalAxiomHygieneTests(unittest.TestCase):
    def test_flags_all_axiomatic_constructs_and_filters_by_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build_synthetic_repo(root)
            index = sa.build_arsenal_index(root, workers=1)

            expected_flags = {
                "open_challenge_stub": ("sorry",),
                "derived_from_oracle": ("axiom",),
                "fast_native": ("native_decide",),
                "mega_result": ("@[megatheorem]",),
                "mega_cor": ("@[megatheorem_corollary]",),
            }

            for symbol, flags in expected_flags.items():
                # Blocked by default
                default_hits = sa.search_arsenal(index, symbol)
                self.assertEqual(default_hits, (), f"{symbol} should be excluded by default")

                # Re-included with include_axiomatic=True and exact flags recorded on decl and module
                inc_hits = sa.search_arsenal(index, symbol, include_axiomatic=True)
                self.assertGreaterEqual(len(inc_hits), 1)
                self.assertTrue(all(not h.item.axiom_clean for h in inc_hits))
                self.assertTrue(all(h.item.axiom_flags == flags for h in inc_hits))

                decl_hits = sa.search_arsenal(
                    index, symbol, kind="lean-decl", include_axiomatic=True
                )
                self.assertEqual(len(decl_hits), 1, f"{symbol} decl should appear when axiomatic enabled")
                self.assertEqual(decl_hits[0].item.name, symbol)
                self.assertFalse(decl_hits[0].item.axiom_clean)
                self.assertEqual(decl_hits[0].item.axiom_flags, flags)

    def test_paperlib_nested_and_flat_layouts_and_megatheorem_gating(self) -> None:
        for nested in (True, False):
            with self.subTest(nested_paperlib_dir=nested):
                with tempfile.TemporaryDirectory() as tmp:
                    tmp_path = Path(tmp)
                    repo_root = tmp_path / "repo"
                    paperlib_root = tmp_path / "formal_papers"
                    build_synthetic_repo(repo_root)
                    build_synthetic_paperlib(paperlib_root, nested_paperlib_dir=nested)

                    index = sa.build_arsenal_index(
                        repo_root, paperlib_root=paperlib_root, workers=1
                    )
                    self.assertEqual(index.paperlib_files, 3)

                    # Clean PaperLib lemma is searchable by default under source="paper-lib"
                    clean_hits = sa.search_arsenal(
                        index, "clean_convex_lemma", kind="lean-decl", source="paper-lib"
                    )
                    self.assertEqual(len(clean_hits), 1)
                    self.assertTrue(clean_hits[0].item.axiom_clean)
                    self.assertEqual(clean_hits[0].item.package, "ConvexPapers")
                    self.assertIn("convex-hull", clean_hits[0].item.tags)

                    # Megatheorem & megatheorem_corollary are excluded by default
                    self.assertEqual(
                        sa.search_arsenal(index, "paper_megatheorem", source="paper-lib"),
                        (),
                    )
                    self.assertEqual(
                        sa.search_arsenal(index, "paper_mega_cor", source="paper-lib"),
                        (),
                    )

                    # Re-included with include_axiomatic=True
                    mega_hits = sa.search_arsenal(
                        index,
                        "paper_megatheorem",
                        kind="lean-decl",
                        source="paper-lib",
                        include_axiomatic=True,
                    )
                    self.assertEqual(len(mega_hits), 1)
                    self.assertFalse(mega_hits[0].item.axiom_clean)
                    self.assertIn("@[megatheorem]", mega_hits[0].item.axiom_flags)
                    self.assertIn("sorry", mega_hits[0].item.axiom_flags)

                    cor_hits = sa.search_arsenal(
                        index,
                        "paper_mega_cor",
                        kind="lean-decl",
                        source="paper-lib",
                        include_axiomatic=True,
                    )
                    self.assertEqual(len(cor_hits), 1)
                    self.assertEqual(cor_hits[0].item.axiom_flags, ("@[megatheorem_corollary]",))


class SearchArsenalVerifierTests(unittest.TestCase):
    def test_indexes_verifiers_and_excludes_tests_and_helpers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build_synthetic_repo(root)
            index = sa.build_arsenal_index(root, workers=1)

            verifiers = [it for it in index.items if it.kind == "verifier"]
            names = [it.name for it in verifiers]
            self.assertEqual(
                names,
                [
                    "online-colouring/verify_colouring.py",
                    "oriented-chirotope/independent/check_signs.py",
                ],
            )

            v_null = verifiers[0]
            self.assertEqual(v_null.package, "online-colouring")
            self.assertEqual(v_null.signature, "def check_polynomial_coeff, verify_all")
            self.assertIn("Alon-Tarsi Nullstellensatz", v_null.summary)
            self.assertIn("nullstellensatz", v_null.tags)
            self.assertIn("exact-rational", v_null.tags)
            self.assertTrue(v_null.axiom_clean)

            # Nested verifier falls back to experiment README.md for summary
            v_matroid = verifiers[1]
            self.assertEqual(v_matroid.package, "oriented-chirotope")
            self.assertEqual(v_matroid.signature, "def verify_chirotope_signs")
            self.assertIn("Oriented matroid chirotope verifier", v_matroid.summary)
            self.assertIn("oriented-matroid", v_matroid.tags)


class SearchArsenalRankingTests(unittest.TestCase):
    def test_ranking_hierarchy_and_deterministic_tie_breaking(self) -> None:
        def make_item(
            name: str,
            *,
            package: str = "Pkg",
            path: str = "TruthMines/Pkg/A.lean",
            line: int = 10,
            tags: tuple[str, ...] = (),
            signature: str = "theorem t : True",
            summary: str = "Generic summary.",
        ) -> sa.ArsenalItem:
            return sa.ArsenalItem(
                source="truth-mines",
                kind="lean-decl",
                package=package,
                name=name,
                decl_kind="theorem",
                signature=signature,
                path=path,
                line=line,
                tags=tags,
                summary=summary,
                axiom_clean=True,
                axiom_flags=(),
            )

        items = (
            make_item("Ns.z_summary", summary="Uses spectral bounds everywhere."),
            make_item("Ns.y_sig", signature="theorem y_sig (spectral : Nat) : True"),
            make_item("Ns.x_tag", tags=("spectral",)),
            make_item("Ns.spectral_helper"),
            make_item("Ns.spectral"),
            make_item("spectral"),
            # Tie-breaking pair with identical match tier
            make_item("Ns.tie_b", path="TruthMines/Pkg/B.lean", line=20, summary="unique_needle"),
            make_item("Ns.tie_a", path="TruthMines/Pkg/A.lean", line=5, summary="unique_needle"),
        )
        index = sa.ArsenalIndex(items=items, lean_files=1, verifier_files=0, paperlib_files=0)

        hits = sa.search_arsenal(index, "spectral")
        ranked_names = [h.item.name for h in hits]
        self.assertEqual(
            ranked_names,
            [
                "spectral",  # exact full name
                "Ns.spectral",  # exact symbol basename
                "Ns.spectral_helper",  # name substring
                "Ns.x_tag",  # tag match
                "Ns.y_sig",  # signature match
                "Ns.z_summary",  # summary match
            ],
        )
        for earlier, later in zip(hits, hits[1:]):
            self.assertGreater(earlier.score, later.score)

        # Deterministic tie-breaking by (source, package, path, line, name)
        tie_hits = sa.search_arsenal(index, "unique_needle")
        self.assertEqual([h.item.name for h in tie_hits], ["Ns.tie_a", "Ns.tie_b"])
        self.assertEqual(tie_hits[0].score, tie_hits[1].score)

    def test_camelcase_snakecase_and_multiterm_queries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build_synthetic_repo(root)
            index = sa.build_arsenal_index(root, workers=1)

            camel_hits = sa.search_arsenal(index, "coeffRec")
            snake_hits = sa.search_arsenal(index, "coeff_rec")
            self.assertEqual(
                camel_hits[0].item.name, "TruthMines.NullstellensatzLab.coeffRec"
            )
            self.assertEqual(
                snake_hits[0].item.name, "TruthMines.NullstellensatzLab.coeffRec"
            )

            # Multi-term AND query matches items containing all terms
            multi_hits = sa.search_arsenal(index, "nullstellensatz, rational")
            self.assertTrue(len(multi_hits) >= 2)
            for hit in multi_hits:
                self.assertEqual(hit.matched_terms, ("nullstellensatz", "rational"))

            # Non-matching second term yields no hits
            self.assertEqual(sa.search_arsenal(index, "nullstellensatz nonexistent_xyz"), ())

            # Empty query with filters returns all matching items deterministically
            filtered = sa.search_arsenal(
                index,
                "",
                kind="lean-decl",
                package="kroneckercert",
                tag="sdp-flag-algebra",
            )
            self.assertEqual([h.item.name for h in filtered], ["TruthMines.KroneckerCert.psd_gram_bound"])
            self.assertEqual(filtered[0].score, 0.0)
            self.assertEqual(filtered[0].matched_terms, ())


class SearchArsenalCliTests(unittest.TestCase):
    def test_cli_search_catalog_tags_all_formats(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            repo_root = tmp_path / "repo"
            paperlib_root = tmp_path / "papers"
            build_synthetic_repo(repo_root)
            build_synthetic_paperlib(paperlib_root, nested_paperlib_dir=True)

            # search --format json
            rc, out, err = run_cli(
                [
                    "search",
                    "nullstellensatz",
                    "--repo-root",
                    str(repo_root),
                    "--paperlib",
                    str(paperlib_root),
                    "--format",
                    "json",
                ]
            )
            self.assertEqual(rc, 0, err)
            payload = json.loads(out)
            self.assertEqual(payload["query"], "nullstellensatz")
            self.assertGreater(payload["total_hits"], 0)
            self.assertTrue(all(h["item"]["axiom_clean"] for h in payload["hits"]))
            self.assertEqual(payload["index_stats"]["paperlib_files"], 3)

            # search --format text and --format markdown
            rc_txt, out_txt, _ = run_cli(
                ["search", "coeffRec", "--repo-root", str(repo_root), "--format", "text"]
            )
            self.assertEqual(rc_txt, 0)
            self.assertIn("TruthMines.NullstellensatzLab.coeffRec", out_txt)

            rc_md, out_md, _ = run_cli(
                [
                    "search",
                    "mega_result",
                    "--repo-root",
                    str(repo_root),
                    "--include-axiomatic",
                    "--format",
                    "markdown",
                ]
            )
            self.assertEqual(rc_md, 0)
            self.assertIn("`@[megatheorem]`", out_md)
            self.assertIn("mega_result", out_md)

            # catalog --format markdown & json (axiomatic excluded unless requested)
            rc_cat_md, out_cat_md, _ = run_cli(
                [
                    "catalog",
                    "--repo-root",
                    str(repo_root),
                    "--paperlib",
                    str(paperlib_root),
                    "--format",
                    "markdown",
                ]
            )
            self.assertEqual(rc_cat_md, 0)
            self.assertIn("NullstellensatzLab", out_cat_md)
            self.assertIn("ConvexPapers", out_cat_md)
            self.assertNotIn("FlaggedExamples", out_cat_md)

            rc_cat_json, out_cat_json, _ = run_cli(
                [
                    "catalog",
                    "--repo-root",
                    str(repo_root),
                    "--include-axiomatic",
                    "--format",
                    "json",
                ]
            )
            self.assertEqual(rc_cat_json, 0)
            cat_data = json.loads(out_cat_json)
            pkg_names = {entry["package"] for entry in cat_data["packages"]}
            self.assertIn("FlaggedExamples", pkg_names)

            # tags --format text & json
            rc_tags_txt, out_tags_txt, _ = run_cli(
                ["tags", "--repo-root", str(repo_root), "--format", "text"]
            )
            self.assertEqual(rc_tags_txt, 0)
            self.assertIn("nullstellensatz", out_tags_txt)

            rc_tags_json, out_tags_json, _ = run_cli(
                ["tags", "--repo-root", str(repo_root), "--format", "json"]
            )
            self.assertEqual(rc_tags_json, 0)
            tag_rows = {row["tag"]: row for row in json.loads(out_tags_json)["tags"]}
            self.assertIn("nullstellensatz", tag_rows)
            self.assertGreater(tag_rows["nullstellensatz"]["total"], 0)
            self.assertIn("oriented-matroid", tag_rows)

    def test_cli_boundary_validation_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "does-not-exist"
            rc, _out, err = run_cli(["search", "--repo-root", str(missing)])
            self.assertEqual(rc, 2)
            self.assertIn("does not exist", err)

            rc_pl, _out, err_pl = run_cli(
                ["catalog", "--repo-root", tmp, "--paperlib", str(missing)]
            )
            self.assertEqual(rc_pl, 2)
            self.assertIn("paperlib", err_pl)

            rc_lim, _out, err_lim = run_cli(
                ["search", "--repo-root", tmp, "--limit", "0"]
            )
            self.assertEqual(rc_lim, 2)
            self.assertIn("--limit", err_lim)


class SearchArsenalLiveRepoSmokeTests(unittest.TestCase):
    def test_live_truth_mines_repo_smoke(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        rc, out, err = run_cli(
            [
                "search",
                "nullstellensatz",
                "--repo-root",
                str(repo_root),
                "--limit",
                "5",
                "--format",
                "json",
            ]
        )
        self.assertEqual(rc, 0, err)
        payload = json.loads(out)
        self.assertGreater(payload["index_stats"]["lean_files"], 0)
        self.assertGreater(payload["index_stats"]["verifier_files"], 0)
        self.assertGreater(payload["total_hits"], 0)
        self.assertEqual(
            payload["hits"][0]["item"]["name"],
            "TruthMines.OnlineListEdgeColouring.Nullstellensatz",
        )
        self.assertTrue(all(h["item"]["axiom_clean"] for h in payload["hits"]))


if __name__ == "__main__":
    unittest.main()
