#!/usr/bin/env python3
"""Unit tests for tools/lean_targets.py."""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import lean_targets  # noqa: E402


class _RepoTestCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo"
        self.out = Path(tmp.name) / "out"
        self.root.mkdir()
        self.out.mkdir()

    def write(self, rel_path: str, text: str) -> str:
        path = self.root / rel_path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(textwrap.dedent(text), encoding="utf-8")
        return rel_path

    def module(self, rel_path: str, *imports: str, body: str = "theorem t : True := trivial\n") -> str:
        header = "".join(f"import {module}\n" for module in imports)
        return self.write(rel_path, header + "\n" + body)

    def select(self, changed: list[str], deleted: list[str] | None = None, **kwargs: bool) -> lean_targets.LeanTargets:
        return lean_targets.select_targets(self.root, changed, deleted or [], **kwargs)


class SharedLibraryFixture(_RepoTestCase):
    """Core.Shared <- Alpha.Uses <- Beta.Chain <- Gamma.Deep, plus unrelated leaves."""

    def setUp(self) -> None:
        super().setUp()
        self.shared = self.module("TruthMines/Core/Shared.lean", "Mathlib.Data.Nat.Basic")
        self.helper = self.module("TruthMines/Core/Helper.lean", "Mathlib.Order.Basic")
        self.uses = self.module("TruthMines/Alpha/Uses.lean", "TruthMines.Core.Shared")
        self.sibling = self.module("TruthMines/Alpha/Sibling.lean", "TruthMines.Core.Shared", "TruthMines.Core.Helper")
        self.chain = self.module("TruthMines/Beta/Chain.lean", "TruthMines.Alpha.Uses")
        self.deep = self.module("TruthMines/Gamma/Deep/Leaf.lean", "TruthMines.Beta.Chain", "Mathlib.Logic.Basic")
        self.root_file = self.module("TruthMines/RootLevel.lean", "TruthMines.Alpha.Sibling")
        self.unrelated = self.module("TruthMines/Delta/Alone.lean", "TruthMines.Core.Helper")
        self.leaf = self.module("TruthMines/Epsilon/Leaf.lean", "Mathlib.Tactic.Ring")


class SelectionTests(SharedLibraryFixture):
    def test_leaf_edit_selects_no_downstream_modules(self) -> None:
        targets = self.select([self.leaf])
        self.assertEqual(targets.changed, (self.leaf,))
        self.assertEqual(targets.downstream, ())
        self.assertEqual(targets.build_groups(), [("TruthMines/Epsilon", ["TruthMines.Epsilon.Leaf"])])
        self.assertEqual(targets.upstream.local_files, 1)
        self.assertEqual(targets.upstream.cache_imports, ("Mathlib.Tactic.Ring",))
        self.assertEqual(targets.upstream.missing, ())

    def test_shared_edit_selects_direct_and_multi_hop_dependents(self) -> None:
        targets = self.select([self.shared])
        self.assertEqual(targets.changed, (self.shared,))
        self.assertEqual(
            targets.downstream,
            tuple(sorted([self.uses, self.sibling, self.chain, self.deep, self.root_file])),
        )
        self.assertNotIn(self.unrelated, targets.downstream)
        self.assertNotIn(self.helper, targets.downstream)
        self.assertEqual(
            targets.build_groups(),
            [
                ("TruthMines/Core", ["TruthMines.Core.Shared"]),
                ("downstream TruthMines/Alpha", ["TruthMines.Alpha.Sibling", "TruthMines.Alpha.Uses"]),
                ("downstream TruthMines/Beta", ["TruthMines.Beta.Chain"]),
                ("downstream TruthMines/Gamma", ["TruthMines.Gamma.Deep.Leaf"]),
                ("downstream TruthMines (root)", ["TruthMines.RootLevel"]),
            ],
        )
        # The upstream walk covers the dependencies of downstream modules too.
        self.assertEqual(targets.upstream.local_files, 7)
        self.assertEqual(
            targets.upstream.cache_imports,
            ("Mathlib.Data.Nat.Basic", "Mathlib.Logic.Basic", "Mathlib.Order.Basic"),
        )

    def test_changed_dependents_stay_changed_and_are_not_repeated_downstream(self) -> None:
        targets = self.select([self.shared, self.chain])
        self.assertEqual(targets.changed, tuple(sorted([self.shared, self.chain])))
        self.assertIn(self.deep, targets.downstream)
        self.assertNotIn(self.chain, targets.downstream)
        self.assertEqual(len(targets.files), len(set(targets.files)))
        labels = [label for label, _ in targets.build_groups()]
        self.assertEqual(labels[:2], ["TruthMines/Beta", "TruthMines/Core"])
        self.assertTrue(all(label.startswith("downstream ") for label in labels[2:]))

    def test_middle_edit_selects_only_modules_above_it(self) -> None:
        targets = self.select([self.chain])
        self.assertEqual(targets.downstream, (self.deep,))

    def test_deleted_module_still_imported_selects_and_reports_its_importers(self) -> None:
        (self.root / self.uses).unlink()
        targets = self.select([], [self.uses])
        self.assertEqual(targets.changed, ())
        self.assertEqual(targets.deleted_modules, ("TruthMines.Alpha.Uses",))
        self.assertEqual(targets.downstream, (self.chain, self.deep))
        self.assertEqual(
            targets.upstream.missing,
            ("TruthMines/Beta/Chain.lean: imports deleted or renamed module `TruthMines.Alpha.Uses`",),
        )

    def test_renamed_module_selects_importers_of_old_and_new_names(self) -> None:
        renamed = self.module("TruthMines/Alpha/Renamed.lean", "TruthMines.Core.Shared")
        (self.root / self.uses).unlink()
        consumer = self.module("TruthMines/Zeta/Consumer.lean", "TruthMines.Alpha.Renamed")
        targets = self.select([renamed], [self.uses])
        self.assertEqual(targets.changed, (renamed,))
        self.assertEqual(targets.downstream, (self.chain, self.deep, consumer))
        self.assertEqual(len(targets.upstream.missing), 1)
        self.assertIn("TruthMines.Alpha.Uses", targets.upstream.missing[0])

    def test_deleted_module_nobody_imports_selects_nothing(self) -> None:
        (self.root / self.leaf).unlink()
        targets = self.select([], [self.leaf])
        self.assertEqual(targets.files, ())
        self.assertEqual(targets.upstream.missing, ())

    def test_non_lean_only_diff_selects_nothing(self) -> None:
        self.write("README.md", "docs\n")
        self.write("certificates/demo/verify.py", "print('ok')\n")
        targets = self.select(["README.md", "certificates/demo/verify.py"], ["docs/old.md"])
        self.assertEqual(targets.files, ())
        self.assertFalse(targets.smoke_only)
        self.assertEqual(targets.build_groups(), [])

    def test_lakefile_tools_and_missing_paths_are_not_lean_targets(self) -> None:
        self.write("lakefile.lean", "import Lake\n")
        self.write("tools/audit_env.lean", "import Lean\n")
        targets = self.select(["lakefile.lean", "tools/audit_env.lean", "TruthMines/Gone/Missing.lean"])
        self.assertEqual(targets.files, ())

    def test_lean_files_outside_truth_mines_are_verified_but_not_built(self) -> None:
        check = self.module("certificates/demo/Check.lean", "TruthMines.Core.Shared")
        targets = self.select([check])
        self.assertEqual(targets.changed, (check,))
        self.assertEqual(targets.downstream, ())
        self.assertEqual(targets.build_groups(), [])
        self.assertEqual(targets.upstream.local_files, 2)

    def test_missing_and_malformed_local_imports_are_reported(self) -> None:
        broken = self.module("TruthMines/Alpha/Broken.lean", "TruthMines.Core.Absent", "TruthMines..Bad")
        targets = self.select([broken])
        self.assertEqual(
            targets.upstream.missing,
            (
                "TruthMines/Alpha/Broken.lean: malformed local import `TruthMines..Bad`",
                "TruthMines/Alpha/Broken.lean: missing local import `TruthMines.Core.Absent` "
                "(expected `TruthMines/Core/Absent.lean`)",
            ),
        )

    def test_import_cycles_terminate(self) -> None:
        self.module("TruthMines/Cycle/A.lean", "TruthMines.Cycle.B")
        self.module("TruthMines/Cycle/B.lean", "TruthMines.Cycle.A")
        targets = self.select(["TruthMines/Cycle/A.lean"])
        self.assertEqual(targets.downstream, ("TruthMines/Cycle/B.lean",))

    def test_results_packages_use_results_pkg_name_and_build_groups(self) -> None:
        self.assertEqual(
            lean_targets.package_name("TruthMines/Results/PkgA/Statement.lean"),
            "Results/PkgA",
        )
        self.assertEqual(
            lean_targets.package_name("TruthMines/Results/PkgB/Solution.lean"),
            "Results/PkgB",
        )
        stmt_a = self.module("TruthMines/Results/PkgA/Statement.lean", "TruthMines.Core.Shared")
        sol_a = self.module("TruthMines/Results/PkgA/Solution.lean", "TruthMines.Results.PkgA.Statement")
        stmt_b = self.module("TruthMines/Results/PkgB/Statement.lean", "TruthMines.Results.PkgA.Statement")
        sol_b = self.module("TruthMines/Results/PkgB/Solution.lean", "TruthMines.Results.PkgB.Statement")

        graph = lean_targets.local_import_graph(self.root)
        shared = lean_targets.shared_modules(graph)
        # Cross-package Results/PkgA -> Results/PkgB import marks PkgA/Statement as shared,
        # while intra-package PkgB/Solution -> PkgB/Statement does not mark PkgB/Statement shared.
        self.assertIn(stmt_a, shared)
        self.assertNotIn(sol_a, shared)
        self.assertNotIn(stmt_b, shared)
        self.assertNotIn(sol_b, shared)

        targets = self.select([stmt_a, sol_a, stmt_b, sol_b])
        self.assertEqual(
            targets.build_groups(),
            [
                ("TruthMines/Results/PkgA", ["TruthMines.Results.PkgA.Solution", "TruthMines.Results.PkgA.Statement"]),
                ("TruthMines/Results/PkgB", ["TruthMines.Results.PkgB.Solution", "TruthMines.Results.PkgB.Statement"]),
            ],
        )


class SmokeTests(_RepoTestCase):
    def setUp(self) -> None:
        super().setUp()
        self.smoke = self.module("TruthMines/Core/NumberTheory/ModPow.lean", "Lean", body="namespace TruthMines.Core\n")
        self.user = self.module("TruthMines/Topic/Main.lean", "TruthMines.Core.NumberTheory.ModPow", "Mathlib.Data.Real.Basic")

    def test_config_only_change_builds_smoke_target_alone_with_a_cache_probe(self) -> None:
        targets = self.select(["lean-toolchain", "lake-manifest.json"], lean_config_changed=True)
        self.assertTrue(targets.smoke_only)
        self.assertEqual(targets.changed, ("TruthMines/Core/NumberTheory/ModPow.lean",))
        self.assertEqual(targets.downstream, ())
        self.assertEqual(targets.build_groups(), [("TruthMines/Core", ["TruthMines.Core.NumberTheory.ModPow"])])
        self.assertEqual(targets.upstream.cache_imports, ("Mathlib.Init",))

    def test_config_change_with_lean_changes_builds_changes_and_dependents(self) -> None:
        targets = self.select(["lakefile.toml", self.smoke], lean_config_changed=True)
        self.assertFalse(targets.smoke_only)
        self.assertEqual(targets.changed, (self.smoke,))
        self.assertEqual(targets.downstream, (self.user,))
        self.assertEqual(
            targets.build_groups(),
            [
                ("TruthMines/Core", ["TruthMines.Core.NumberTheory.ModPow"]),
                ("downstream TruthMines/Topic", ["TruthMines.Topic.Main"]),
            ],
        )
        self.assertEqual(targets.upstream.cache_imports, ("Mathlib.Data.Real.Basic",))

    def test_unchanged_config_selects_no_smoke_target(self) -> None:
        self.assertEqual(self.select(["README.md"]).files, ())

    def test_config_change_without_smoke_target_selects_nothing(self) -> None:
        (self.root / self.smoke).unlink()
        targets = self.select(["lean-toolchain"], lean_config_changed=True)
        self.assertFalse(targets.smoke_only)
        self.assertEqual(targets.files, ())


class HeaderParsingTests(_RepoTestCase):
    def setUp(self) -> None:
        super().setUp()
        self.shared = self.module("TruthMines/Core/Shared.lean")
        self.other = self.module("TruthMines/Core/Other.lean")

    def downstream_of_shared(self) -> tuple[str, ...]:
        return self.select([self.shared]).downstream

    def test_imports_inside_comments_are_not_edges(self) -> None:
        self.write(
            "TruthMines/Topic/Commented.lean",
            """\
            /-! Module doc mentioning
            import TruthMines.Core.Shared
            -/
            -- import TruthMines.Core.Shared
            /- outer /- nested -/ import TruthMines.Core.Shared -/
            import TruthMines.Core.Other -- import TruthMines.Core.Shared
            """,
        )
        self.assertEqual(self.downstream_of_shared(), ())
        self.assertEqual(self.select([self.other]).downstream, ("TruthMines/Topic/Commented.lean",))

    def test_imports_after_the_header_are_ignored(self) -> None:
        self.write(
            "TruthMines/Topic/Late.lean",
            """\
            import Mathlib.Logic.Basic

            theorem t : True := trivial

            import TruthMines.Core.Shared
            """,
        )
        self.assertEqual(self.downstream_of_shared(), ())

    def test_module_keyword_modifiers_and_inline_comments_are_parsed(self) -> None:
        for name, header in {
            "Module": "module\n\npublic import TruthMines.Core.Shared\n",
            "Meta": "meta import all TruthMines.Core.Shared\n",
            "Private": "private import Mathlib.Order.Basic\nprivate import TruthMines.Core.Shared\n",
            "SameLine": "import Mathlib.Logic.Basic import TruthMines.Core.Shared\n",
            "BlockBetween": "import Mathlib.Logic.Basic /- note -/ import TruthMines.Core.Shared\n",
            "Prelude": "prelude\nimport TruthMines.Core.Shared\n",
        }.items():
            self.write(f"TruthMines/Topic/{name}.lean", header + "\ntheorem t : True := trivial\n")
        self.assertEqual(
            self.downstream_of_shared(),
            tuple(
                f"TruthMines/Topic/{name}.lean"
                for name in sorted(["Module", "Meta", "Private", "SameLine", "BlockBetween", "Prelude"])
            ),
        )

    def test_non_truth_mines_imports_are_classified_not_followed(self) -> None:
        user = self.write(
            "TruthMines/Topic/Mixed.lean",
            """\
            import Lean
            import Std.Data.HashMap
            import Mathlib.Tactic.Ring
            import Batteries.Data.List.Basic
            import SixVsSeven.Check0
            import TruthMinesExtra.Thing
            import TruthMines.Core.Shared
            """,
        )
        targets = self.select([user])
        self.assertEqual(targets.downstream, ())
        self.assertEqual(targets.upstream.local_files, 2)
        self.assertEqual(targets.upstream.cache_imports, ("Batteries.Data.List.Basic", "Mathlib.Tactic.Ring"))
        self.assertTrue(targets.upstream.needs_six_vs_seven)
        self.assertEqual(targets.upstream.missing, ())


class CommandLineTests(_RepoTestCase):
    def git(self, *args: str) -> str:
        return subprocess.run(
            ["git", "-c", "commit.gpgsign=false", *args], cwd=self.root, check=True, capture_output=True, text=True
        ).stdout.strip()

    def test_cli_reads_git_diff_renames_writes_plan_and_fails_on_dangling_imports(self) -> None:
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "ci@example.invalid")
        self.git("config", "user.name", "CI")
        self.module("TruthMines/Core/Shared.lean", "Mathlib.Data.Nat.Basic")
        self.module("TruthMines/Core/Old.lean", "Mathlib.Order.Basic")
        self.module("TruthMines/Alpha/Uses.lean", "TruthMines.Core.Shared")
        self.module("TruthMines/Beta/Stale.lean", "TruthMines.Core.Old")
        self.module("TruthMines/Gamma/Leaf.lean")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")
        base = self.git("rev-parse", "HEAD")

        self.write("TruthMines/Core/Shared.lean", "import Mathlib.Data.Nat.Basic\n\ntheorem changed : True := trivial\n")
        self.git("mv", "TruthMines/Core/Old.lean", "TruthMines/Core/New.lean")
        self.write("README.md", "docs\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "change")

        plan_path, output_path = self.out / "plan.json", self.out / "github_output.txt"
        stdout, stderr = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            code = lean_targets.main(
                ["--base", base, "--root", str(self.root), "--plan-out", str(plan_path), "--github-output", str(output_path)]
            )

        self.assertEqual(code, 1)
        plan = json.loads(plan_path.read_text(encoding="utf-8"))
        self.assertEqual(plan["changed"], ["TruthMines/Core/New.lean", "TruthMines/Core/Shared.lean"])
        self.assertEqual(plan["downstream"], ["TruthMines/Alpha/Uses.lean", "TruthMines/Beta/Stale.lean"])
        self.assertEqual(plan["deleted_modules"], ["TruthMines.Core.Old"])
        self.assertFalse(plan["smoke_only"])
        self.assertEqual(
            plan["build_groups"],
            [
                {"label": "TruthMines/Core", "modules": ["TruthMines.Core.New", "TruthMines.Core.Shared"]},
                {"label": "downstream TruthMines/Alpha", "modules": ["TruthMines.Alpha.Uses"]},
                {"label": "downstream TruthMines/Beta", "modules": ["TruthMines.Beta.Stale"]},
            ],
        )
        self.assertEqual(
            output_path.read_text(encoding="utf-8"),
            "has_targets=true\nchanged_count=2\ndownstream_count=2\ndag_mode=false\nhas_foundation=false\nshard_count=1\nshards=[0]\n",
        )
        self.assertIn("Lean targets: 2 changed, 2 downstream", stdout.getvalue())
        self.assertIn("downstream TruthMines/Beta (1 module(s))", stdout.getvalue())
        self.assertIn("TruthMines/Beta/Stale.lean: imports deleted or renamed module `TruthMines.Core.Old`", stderr.getvalue())

        self.write("TruthMines/Beta/Stale.lean", "import TruthMines.Core.New\n")
        self.git("commit", "-q", "-am", "fix importer")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(lean_targets.main(["--base", base, "--root", str(self.root)]), 0)

    def test_cli_reports_no_targets_for_an_empty_diff(self) -> None:
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "ci@example.invalid")
        self.git("config", "user.name", "CI")
        self.module("TruthMines/Core/NumberTheory/ModPow.lean", "Lean")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")
        output_path = self.out / "github_output.txt"
        with contextlib.redirect_stdout(io.StringIO()):
            code = lean_targets.main(["--base", "HEAD", "--root", str(self.root), "--github-output", str(output_path)])
            smoke_code = lean_targets.main(["--base", "HEAD", "--root", str(self.root), "--lean-config-changed"])
        self.assertEqual(code, 0)
        self.assertEqual(smoke_code, 0)
        self.assertIn("has_targets=false\n", output_path.read_text(encoding="utf-8"))
        self.assertIn("shard_count=1\nshards=[0]\n", output_path.read_text(encoding="utf-8"))


class ShardingTests(_RepoTestCase):
    def test_small_diff_stays_single_shard(self) -> None:
        self.module("TruthMines/Core/Shared.lean")
        self.module("TruthMines/Alpha/A.lean", "TruthMines.Core.Shared")
        self.module("TruthMines/Beta/B.lean", "TruthMines.Core.Shared")
        targets = self.select(["TruthMines/Core/Shared.lean"])
        self.assertEqual(lean_targets.plan_shard_count(self.root, targets), 1)

    def test_large_multi_package_diff_partitions_disjointly_and_preserves_all_changed(self) -> None:
        self.module("TruthMines/Core/Shared.lean")
        self.write("Standalone.lean", "theorem t : True := trivial\n")
        for pkg_idx in range(4):
            pkg = f"Pkg{pkg_idx}"
            for file_idx in range(12):
                body = "import TruthMines.Core.Shared\n" + ("-- decide +kernel\n" if file_idx % 2 == 0 else "")
                self.write(f"TruthMines/{pkg}/F{file_idx}.lean", body)

        targets = self.select(["TruthMines/Core/Shared.lean", "Standalone.lean"])
        shard_count = lean_targets.plan_shard_count(self.root, targets, max_shards=4)
        self.assertGreater(shard_count, 1)
        self.assertLessEqual(shard_count, 4)

        seen_changed: list[str] = []
        seen_downstream: list[str] = []
        for idx in range(shard_count):
            shard = lean_targets.select_shard(self.root, targets, idx, shard_count)
            seen_changed.extend(shard.changed)
            seen_downstream.extend(shard.downstream)
            self.assertEqual(shard.to_json()["all_changed"], list(targets.changed))
            if idx == 0:
                self.assertIn("Standalone.lean", shard.changed)
            else:
                self.assertNotIn("Standalone.lean", shard.changed)

        self.assertEqual(sorted(seen_changed), list(targets.changed))
        self.assertEqual(len(seen_changed), len(set(seen_changed)))
        self.assertEqual(sorted(seen_downstream), list(targets.downstream))
        self.assertEqual(len(seen_downstream), len(set(seen_downstream)))

    def test_out_of_range_active_shard_is_cleanly_empty(self) -> None:
        self.module("TruthMines/Core/Shared.lean")
        self.module("TruthMines/Alpha/A.lean", "TruthMines.Core.Shared")
        targets = self.select(["TruthMines/Core/Shared.lean"])
        # Only 2 build groups, requested 4 shards -> shards 2 and 3 are empty.
        empty_shard = lean_targets.select_shard(self.root, targets, 3, 4)
        self.assertEqual(empty_shard.changed, ())
        self.assertEqual(empty_shard.downstream, ())
        self.assertEqual(empty_shard.files, ())
        self.assertEqual(empty_shard.to_json()["all_changed"], ["TruthMines/Core/Shared.lean"])


class DagShardingTests(_RepoTestCase):
    def _assert_dag_invariants(
        self,
        graph: dict[str, list[str]],
        dag: lean_targets.DagSplit,
        expected_u: set[str],
    ) -> None:
        foundation = set(dag.foundation)
        join = set(dag.join)
        shard_sets = [set(s) for s in dag.shards]
        self.assertGreaterEqual(len(shard_sets), 2)
        for s in shard_sets:
            self.assertTrue(s)
        all_nodes = list(dag.foundation) + [p for s in dag.shards for p in s] + list(dag.join)
        self.assertEqual(len(all_nodes), len(set(all_nodes)))
        self.assertEqual(set(all_nodes), expected_u)

        stage_of: dict[str, tuple[int, int]] = {}
        for p in foundation:
            stage_of[p] = (0, 0)
        for idx, s in enumerate(shard_sets):
            for p in s:
                stage_of[p] = (1, idx)
        for p in join:
            stage_of[p] = (2, 0)

        for src in expected_u:
            src_stage, src_bin = stage_of[src]
            for mod in graph.get(src, ()):
                dep = lean_targets.module_path(mod)
                if dep not in expected_u or dep == src:
                    continue
                dep_stage, dep_bin = stage_of[dep]
                self.assertLessEqual(
                    dep_stage,
                    src_stage,
                    f"cross-stage inversion: {src} (stage {src_stage}) imports {dep} (stage {dep_stage})",
                )
                if src_stage == 1 and dep_stage == 1:
                    self.assertEqual(
                        dep_bin,
                        src_bin,
                        f"cross-shard edge: {src} (shard {src_bin}) imports {dep} (shard {dep_bin})",
                    )

    def test_heavy_single_package_splits_into_three_stages_and_preserves_chains(self) -> None:
        base_clean = self.module("TruthMines/Heavy/BaseClean.lean")
        base_dk = self.module(
            "TruthMines/Heavy/BaseDk.lean",
            "TruthMines.Heavy.BaseClean",
            body="theorem b : True := by decide +kernel\n",
        )
        shard_mods: list[str] = []
        changed = [base_clean, base_dk]
        for idx in range(24):
            rel = self.module(
                f"TruthMines/Heavy/Shard{idx:02d}.lean",
                "TruthMines.Heavy.BaseDk",
                body="theorem t1 : True := by decide +kernel\ntheorem t2 : True := by decide +kernel\n",
            )
            changed.append(rel)
            shard_mods.append(f"TruthMines.Heavy.Shard{idx:02d}")
        c0 = self.module(
            "TruthMines/Heavy/Chain0.lean",
            "TruthMines.Heavy.BaseDk",
            body="theorem c0 : True := by decide +kernel\n",
        )
        c1 = self.module(
            "TruthMines/Heavy/Chain1.lean",
            "TruthMines.Heavy.Chain0",
            body="theorem c1 : True := by decide +kernel\n",
        )
        c2 = self.module(
            "TruthMines/Heavy/Chain2.lean",
            "TruthMines.Heavy.Chain1",
            body="theorem c2 : True := by decide +kernel\n",
        )
        main_file = self.module("TruthMines/Heavy/Main.lean", *shard_mods, "TruthMines.Heavy.Chain2")
        changed.extend([c0, c1, c2, main_file])

        targets = self.select(changed)
        graph = lean_targets.local_import_graph(self.root)
        dag = lean_targets.plan_dag_split(self.root, targets, max_shards=8, graph=graph)
        self.assertIsNotNone(dag)
        assert dag is not None
        self._assert_dag_invariants(graph, dag, set(changed))
        self.assertIn(base_clean, dag.foundation)
        self.assertIn(base_dk, dag.foundation)
        self.assertIn(main_file, dag.join)

        chain_shards = {
            idx for idx, s in enumerate(dag.shards) if {c0, c1, c2} & set(s)
        }
        self.assertEqual(len(chain_shards), 1)
        shard_with_chain = set(dag.shards[next(iter(chain_shards))])
        self.assertTrue({c0, c1, c2} <= shard_with_chain)

        f_plan = lean_targets.build_stage_plan(self.root, targets, stage="foundation", shard_count=len(dag.shards))
        self.assertFalse(f_plan["run_verify"])
        f_groups = f_plan["build_groups"]
        assert isinstance(f_groups, list)
        self.assertEqual(len(f_groups), 2)
        self.assertEqual(f_groups[0]["decide_kernel_files"], 0)
        self.assertEqual(f_groups[0]["modules"], ["TruthMines.Heavy.BaseClean"])
        self.assertGreater(f_groups[1]["decide_kernel_files"], 0)
        self.assertEqual(f_groups[1]["modules"], ["TruthMines.Heavy.BaseDk"])

    def test_pure_linear_chain_falls_back_to_single_stage(self) -> None:
        files: list[str] = []
        for idx in range(40):
            imports = (f"TruthMines.Chain.L{idx - 1:02d}",) if idx > 0 else ()
            files.append(
                self.module(
                    f"TruthMines/Chain/L{idx:02d}.lean",
                    *imports,
                    body="theorem t : True := by decide +kernel\n",
                )
            )
        targets = self.select(files)
        self.assertIsNone(lean_targets.plan_dag_split(self.root, targets, max_shards=8))

    def test_balanced_multi_package_diff_stays_single_stage(self) -> None:
        self.module("TruthMines/Core/Shared.lean")
        for pkg_idx in range(4):
            pkg = f"Pkg{pkg_idx}"
            for file_idx in range(12):
                body = "import TruthMines.Core.Shared\n" + ("-- decide +kernel\n" if file_idx % 2 == 0 else "")
                self.write(f"TruthMines/{pkg}/F{file_idx}.lean", body)
        targets = self.select(["TruthMines/Core/Shared.lean"])
        self.assertIsNone(lean_targets.plan_dag_split(self.root, targets, max_shards=4))

    def test_core_edit_with_heavy_downstream_and_standalone_file_triggers_dag(self) -> None:
        core = self.module("TruthMines/Core/Shared.lean")
        base = self.module("TruthMines/Big/Base.lean", "TruthMines.Core.Shared")
        shard_mods: list[str] = []
        for idx in range(30):
            self.module(
                f"TruthMines/Big/S{idx:02d}.lean",
                "TruthMines.Big.Base",
                body="theorem t : True := by decide +kernel\n",
            )
            shard_mods.append(f"TruthMines.Big.S{idx:02d}")
        self.module("TruthMines/Big/Main.lean", *shard_mods)
        self.module("TruthMines/SmallA/A.lean", "TruthMines.Core.Shared")
        self.module("TruthMines/SmallB/B.lean", "TruthMines.Core.Shared")
        standalone = self.module("certificates/demo/Check.lean", "TruthMines.Core.Shared")

        targets = self.select([core, standalone])
        graph = lean_targets.local_import_graph(self.root)
        dag = lean_targets.plan_dag_split(self.root, targets, max_shards=8, graph=graph)
        self.assertIsNotNone(dag)
        assert dag is not None
        expected_u = {p for p in targets.files if lean_targets.module_name(p) is not None}
        self._assert_dag_invariants(graph, dag, expected_u)
        self.assertIn(core, dag.foundation)
        self.assertIn(base, dag.foundation)

        join_plan = lean_targets.build_stage_plan(self.root, targets, stage="join", shard_count=len(dag.shards))
        self.assertTrue(join_plan["run_verify"])
        self.assertEqual(join_plan["changed"], list(targets.changed))
        self.assertEqual(join_plan["downstream"], list(targets.downstream))
        self.assertIn(standalone, join_plan["changed"])

    def test_aggregator_only_edit_over_uncached_dk_shards_triggers_dag(self) -> None:
        self.module("TruthMines/Core/Shared.lean")
        self.module("TruthMines/Heavy/Base.lean", "TruthMines.Core.Shared")
        shard_mods: list[str] = []
        for idx in range(30):
            self.module(
                f"TruthMines/Heavy/S{idx:02d}.lean",
                "TruthMines.Heavy.Base",
                body="theorem t : True := by decide +kernel\n",
            )
            shard_mods.append(f"TruthMines.Heavy.S{idx:02d}")
        mid_agg = self.module("TruthMines/Heavy/MidAgg.lean", *shard_mods)
        main_file = self.module("TruthMines/Heavy/Main.lean", "TruthMines.Heavy.MidAgg")

        targets = self.select([main_file])
        graph = lean_targets.local_import_graph(self.root)
        old_threshold = lean_targets.HEAVY_PACKAGE_INTERNAL_THRESHOLD
        try:
            lean_targets.HEAVY_PACKAGE_INTERNAL_THRESHOLD = 5
            cached = lean_targets.cached_modules(graph, root=self.root)
            self.assertIn("TruthMines/Heavy/Base.lean", cached)
            self.assertNotIn("TruthMines/Heavy/S00.lean", cached)
            self.assertNotIn(mid_agg, cached)

            dag = lean_targets.plan_dag_split(self.root, targets, max_shards=8, graph=graph)
            self.assertIsNotNone(dag)
            assert dag is not None
            self.assertIn(mid_agg, dag.join)
            self.assertIn(main_file, dag.join)
            join_plan = lean_targets.build_stage_plan(self.root, targets, stage="join", shard_count=len(dag.shards))
            join_mods = [m for grp in join_plan["build_groups"] for m in grp["modules"]]  # type: ignore[index]
            self.assertIn("TruthMines.Heavy.MidAgg", join_mods)
            self.assertIn("TruthMines.Heavy.Main", join_mods)
        finally:
            lean_targets.HEAVY_PACKAGE_INTERNAL_THRESHOLD = old_threshold

    def test_empty_foundation_dag_skips_foundation_archive(self) -> None:
        shard_mods: list[str] = []
        changed: list[str] = []
        for idx in range(30):
            rel = self.module(
                f"TruthMines/Flat/S{idx:02d}.lean",
                body="theorem t : True := by decide +kernel\n",
            )
            changed.append(rel)
            shard_mods.append(f"TruthMines.Flat.S{idx:02d}")
        main_file = self.module("TruthMines/Flat/Main.lean", *shard_mods)
        changed.append(main_file)

        targets = self.select(changed)
        dag = lean_targets.plan_dag_split(self.root, targets, max_shards=8)
        self.assertIsNotNone(dag)
        assert dag is not None
        self.assertEqual(dag.foundation, ())
        self.assertEqual(dag.join, (main_file,))

        shard_plan = lean_targets.build_stage_plan(
            self.root, targets, stage="shard", shard_index=0, shard_count=len(dag.shards)
        )
        self.assertEqual(shard_plan["expected_archives"], [])
        self.assertEqual(shard_plan["restore_modules"], [])

        join_plan = lean_targets.build_stage_plan(self.root, targets, stage="join", shard_count=len(dag.shards))
        self.assertEqual(
            join_plan["expected_archives"],
            [f"shard-{i}.zip" for i in range(len(dag.shards))],
        )

    def test_cli_dag_planning_and_stage_execution_and_shard_count_mismatch(self) -> None:
        def git(*args: str) -> str:
            return subprocess.run(
                ["git", "-c", "commit.gpgsign=false", *args],
                cwd=self.root,
                check=True,
                capture_output=True,
                text=True,
            ).stdout.strip()

        git("init", "-q", "-b", "main")
        git("config", "user.email", "ci@example.invalid")
        git("config", "user.name", "CI")
        self.module("TruthMines/Core/Shared.lean")
        git("add", "-A")
        git("commit", "-q", "-m", "base")
        base = git("rev-parse", "HEAD")

        self.module("TruthMines/Big/Base.lean", "TruthMines.Core.Shared")
        shard_mods: list[str] = []
        for idx in range(30):
            self.module(
                f"TruthMines/Big/S{idx:02d}.lean",
                "TruthMines.Big.Base",
                body="theorem t : True := by decide +kernel\n",
            )
            shard_mods.append(f"TruthMines.Big.S{idx:02d}")
        self.module("TruthMines/Big/Main.lean", *shard_mods)
        git("add", "-A")
        git("commit", "-q", "-m", "add heavy package")

        plan_out = self.out / "plan.json"
        gh_out = self.out / "gh_plan.txt"
        with contextlib.redirect_stdout(io.StringIO()):
            rc = lean_targets.main(
                ["--base", base, "--root", str(self.root), "--plan-out", str(plan_out), "--github-output", str(gh_out)]
            )
        self.assertEqual(rc, 0)
        outputs = dict(line.split("=", 1) for line in gh_out.read_text(encoding="utf-8").splitlines())
        self.assertEqual(outputs["dag_mode"], "true")
        self.assertEqual(outputs["has_foundation"], "true")
        shard_count = int(outputs["shard_count"])
        self.assertGreaterEqual(shard_count, 2)

        f_plan_path, f_gh = self.out / "f.json", self.out / "f.txt"
        with contextlib.redirect_stdout(io.StringIO()):
            rc_f = lean_targets.main(
                [
                    "--base", base, "--root", str(self.root), "--stage", "foundation",
                    "--shard-count", str(shard_count), "--plan-out", str(f_plan_path), "--github-output", str(f_gh),
                ]
            )
        self.assertEqual(rc_f, 0)
        self.assertIn("run_verify=false\n", f_gh.read_text(encoding="utf-8"))
        f_plan = json.loads(f_plan_path.read_text(encoding="utf-8"))
        self.assertEqual(f_plan["export_modules"], ["TruthMines/Big/Base.lean"])

        s_plan_path, s_gh = self.out / "s0.json", self.out / "s0.txt"
        with contextlib.redirect_stdout(io.StringIO()):
            rc_s = lean_targets.main(
                [
                    "--base", base, "--root", str(self.root), "--stage", "shard",
                    "--shard-index", "0", "--shard-count", str(shard_count),
                    "--plan-out", str(s_plan_path), "--github-output", str(s_gh),
                ]
            )
        self.assertEqual(rc_s, 0)
        self.assertIn("run_verify=false\n", s_gh.read_text(encoding="utf-8"))
        s_plan = json.loads(s_plan_path.read_text(encoding="utf-8"))
        self.assertEqual(s_plan["expected_archives"], ["foundation.zip"])
        self.assertTrue(s_plan["export_modules"])

        j_plan_path, j_gh = self.out / "j.json", self.out / "j.txt"
        with contextlib.redirect_stdout(io.StringIO()):
            rc_j = lean_targets.main(
                [
                    "--base", base, "--root", str(self.root), "--stage", "join",
                    "--shard-count", str(shard_count), "--plan-out", str(j_plan_path), "--github-output", str(j_gh),
                ]
            )
        self.assertEqual(rc_j, 0)
        self.assertIn("run_verify=true\n", j_gh.read_text(encoding="utf-8"))
        j_plan = json.loads(j_plan_path.read_text(encoding="utf-8"))
        self.assertEqual(
            j_plan["expected_archives"],
            ["foundation.zip"] + [f"shard-{i}.zip" for i in range(shard_count)],
        )

        # Fail-closed on shard_count mismatch.
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            rc_bad = lean_targets.main(
                ["--base", base, "--root", str(self.root), "--stage", "join", "--shard-count", str(shard_count + 1)]
            )
        self.assertEqual(rc_bad, 1)
        self.assertIn("shard_count mismatch", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
