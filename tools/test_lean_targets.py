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
            "has_targets=true\nchanged_count=2\ndownstream_count=2\nshard_count=1\nshards=[0]\n",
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


if __name__ == "__main__":
    unittest.main()
