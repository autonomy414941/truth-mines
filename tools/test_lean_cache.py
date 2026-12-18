"""Exercise cache behavior without invoking Lean or Lake."""

import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest
from unittest import mock
from zipfile import ZipFile

if __package__:
    from . import lean_cache as cache
else:
    import lean_cache as cache


class CacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.store = self.root / ".lake/lean-cache"
        self.build = self.root / cache.BUILD
        self.helper = "TruthMines/Core/Helper.lean"
        self.base = "TruthMines/Core/Base.lean"
        self.mid = "TruthMines/Topic/Mid.lean"
        self.topic_root = "TruthMines/Topic.lean"
        self.leaf = "TruthMines/Topic/Leaf.lean"
        self.other = "TruthMines/Other.lean"
        for path, text in {
            self.helper: "import Mathlib.Init",
            self.base: "import TruthMines.Core.Helper",
            self.mid: "import TruthMines.Core.Base",
            self.topic_root: "import TruthMines.Topic.Mid",
            self.leaf: "import TruthMines.Topic.Mid",
            self.other: "import TruthMines.Core.Base",
        }.items():
            source = self.root / path
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(text + "\n")
            for rel in cache.artifacts(path):
                dest = self.build / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(rel.as_posix().encode())
                Path(str(dest) + ".hash").write_text("stale")
        self.graph = cache.targets.local_import_graph(self.root)

    def snapshot(self):
        count = cache.stage(self.root, self.store, self.graph)
        shutil.rmtree(self.build)
        return count

    def restore(self, *selected, warm=False):
        return cache.restore(self.root, self.store, cache.targets.local_import_graph(self.root), list(selected), warm)

    def test_key_isolates_each_config_and_platform_but_reuses_private_package_edits(self):
        def key(platform="Linux-X64"):
            return cache.cache_key(self.root, platform, self.graph)
        prefix, exact = key()
        self.assertTrue(exact.startswith(prefix))
        self.assertNotEqual(key("Linux-ARM64")[0], prefix)
        for name in ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"):
            with self.subTest(name=name):
                path = self.root / name
                path.write_bytes(b"")
                first = key()[0]
                self.assertNotEqual(first, prefix)
                path.write_bytes(b"changed")
                self.assertNotIn(key()[0], (first, prefix))
                path.unlink()
        (self.root / self.leaf).write_text("-- edited")
        self.assertEqual(key(), (prefix, exact))
        (self.root / self.mid).write_text("import TruthMines.Core.Base\n-- edited\n")
        self.assertEqual(key(), (prefix, exact))
        (self.root / self.helper).write_text("import Mathlib.Init\n-- edited\n")
        self.assertEqual(key()[0], prefix)
        self.assertNotEqual(key()[1], exact)
        (self.root / self.base).write_text("-- edited")
        self.assertEqual(key()[0], prefix)
        self.assertNotEqual(key()[1], exact)

    def test_warm_only_cross_package_shared_modules_and_restore_all_required_outputs(self):
        plan = cache.warm_plan(self.root, self.graph)
        self.assertEqual(plan.files, (self.base, self.helper))
        self.assertEqual(plan.upstream.cache_imports, ("Mathlib.Init",))
        self.assertEqual(self.snapshot(), 2)
        for path in self.graph:
            os.utime(self.root / path, (2000000000, 2000000000))
        self.assertEqual(self.restore(*plan.files, warm=True), 2)
        self.assertEqual(
            {p.relative_to(self.build).as_posix() for p in self.build.rglob("*") if p.is_file()},
            {f"lib/lean/TruthMines/{name}.{suffix}" for name in ("Core/Base", "Core/Helper")
             for suffix in ("olean", "ilean", "trace", "olean.server", "olean.private", "ir", "ir.sig")}
            | {f"ir/TruthMines/{name}.{suffix}" for name in ("Core/Base", "Core/Helper") for suffix in ("c", "bc")},
        )

    def test_never_restore_selected_or_unrelated_modules(self):
        self.snapshot()
        self.assertEqual(self.restore(self.mid, self.leaf), 2)
        self.assertTrue((self.build / "lib/lean/TruthMines/Core/Base.olean").exists())
        self.assertTrue((self.build / "lib/lean/TruthMines/Core/Helper.olean").exists())
        self.assertFalse((self.build / "lib/lean/TruthMines/Topic/Mid.olean").exists())
        shutil.rmtree(self.build)
        self.assertEqual(self.restore(self.other), 2)
        self.assertEqual(self.restore(self.helper, self.base, self.mid, self.leaf), 0)

    def test_older_snapshot_invalidates_transitive_importers_even_with_old_mtime(self):
        self.snapshot()
        source = self.root / self.helper
        source.write_text("import Mathlib.Init\n-- upstream changed\n")
        os.utime(source, (1, 1))
        self.assertEqual(self.restore(self.leaf), 0)
        source.unlink()
        self.assertEqual(self.restore(self.leaf), 0)
        self.assertFalse(self.build.exists())

    def test_incomplete_bundle_and_unexpected_members_are_ignored(self):
        (self.build / "ir/TruthMines/Core/Base.c").unlink()
        self.assertEqual(self.snapshot(), 1)
        with ZipFile(self.store / (self.helper + ".zip"), "a") as archive:
            archive.writestr("../escape", "bad")
        self.assertEqual(self.restore(self.leaf), 0)
        self.assertFalse(self.build.exists())

    def test_miss_corrupt_and_low_space(self):
        self.assertEqual(self.restore(self.leaf), 0)
        self.snapshot()
        manifest = self.store / "sources.json"
        original = manifest.read_bytes()
        manifest.write_bytes(b"{")
        self.assertEqual(self.restore(self.leaf), 0)
        manifest.write_bytes(original)
        with mock.patch.object(cache.shutil, "disk_usage", return_value=mock.Mock(free=cache.RESERVE)):
            self.assertEqual(self.restore(self.leaf), 0)
        (self.store / (self.base + ".zip")).write_bytes(b"truncated")
        self.assertEqual(self.restore(self.leaf), 1)

    def test_budgets_preserve_whole_high_fanout_modules(self):
        size = sum((self.build / p).stat().st_size for p in cache.artifacts(self.base))
        with mock.patch.object(cache, "MAX_EXPANDED", size):
            self.assertEqual(self.snapshot(), 1)
        self.assertTrue((self.store / (self.base + ".zip")).exists())
        self.assertEqual(self.restore(self.leaf), 1)
        shutil.rmtree(self.store)
        with mock.patch.object(cache, "MAX_ARCHIVE", 1):
            self.assertEqual(self.snapshot(), 0)
        self.assertFalse(list(self.store.rglob("*.zip")))

    def test_heavy_shared_importing_package_internals_are_cached_and_shared_prioritized(self):
        # Add two heavy packages with 3 internal deps each (threshold=3):
        # HeavyShared imports Core.Base; HeavyIsolated does not import any shared module.
        for pkg, extra_import in (("HeavyShared", "import TruthMines.Core.Base\n"), ("HeavyIsolated", "")):
            for idx in range(3):
                path = f"TruthMines/{pkg}/Int{idx}.lean"
                text = extra_import if idx == 0 else f"import TruthMines.{pkg}.Int{idx - 1}\n"
                source = self.root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text(text + "theorem ok : True := trivial\n")
                for rel in cache.artifacts(path):
                    dest = self.build / rel
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(rel.as_posix().encode())
            leaf = self.root / f"TruthMines/{pkg}/Main.lean"
            leaf.write_text(f"import TruthMines.{pkg}.Int2\n")
        graph = cache.targets.local_import_graph(self.root)
        with mock.patch.object(cache, "HEAVY_PACKAGE_INTERNAL_THRESHOLD", 3):
            cached = cache.cached_modules(graph)
            self.assertIn("TruthMines/HeavyShared/Int0.lean", cached)
            self.assertIn("TruthMines/HeavyShared/Int2.lean", cached)
            self.assertNotIn("TruthMines/HeavyShared/Main.lean", cached)
            self.assertNotIn("TruthMines/HeavyIsolated/Int0.lean", cached)
            self.assertEqual(cache.stage(self.root, self.store, graph), 5)
            # When expanded budget fits only 2 modules, cross-package shared modules win over heavy internals.
            shutil.rmtree(self.store)
            shared_size = sum(
                sum((self.build / p).stat().st_size for p in cache.artifacts(m))
                for m in (self.base, self.helper)
            )
            with mock.patch.object(cache, "MAX_EXPANDED", shared_size):
                self.assertEqual(cache.stage(self.root, self.store, graph), 2)
            self.assertTrue((self.store / (self.base + ".zip")).exists())
            self.assertTrue((self.store / (self.helper + ".zip")).exists())
            self.assertFalse((self.store / "TruthMines/HeavyShared/Int0.lean.zip").exists())

    def test_extra_invalid_blocks_other_shard_changed_modules_and_their_downstream(self):
        self.snapshot()
        # Even if self.helper is unchanged vs snapshot, passing it in extra_invalid excludes it and self.base.
        self.assertEqual(self.restore(self.leaf, warm=False), 2)
        shutil.rmtree(self.build)
        self.assertEqual(
            cache.restore(
                self.root,
                self.store,
                cache.targets.local_import_graph(self.root),
                [self.leaf],
                False,
                extra_invalid=[self.helper],
            ),
            0,
        )


class WorkflowTest(unittest.TestCase):
    def test_only_successful_main_push_can_publish(self):
        # Keep the tools suite stdlib-only, including on fresh release hosts.
        ci = (Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml").read_text()
        verify, warm = ci.split("\n  warm-lean:\n")
        gate = "github.event_name == 'push' && github.ref == 'refs/heads/main'"
        self.assertNotIn("actions/cache/save@", verify)
        self.assertNotIn("actions/cache@", ci)
        self.assertIn(gate, warm.split("runs-on:")[0])
        self.assertIn("needs.static-checks.result == 'success'", warm)
        self.assertIn("needs.lean-verify.result == 'success'", warm)
        self.assertIn("needs.lean-verify.result == 'skipped'", warm)
        self.assertIn(f"if: success() && {gate} && steps.stage.outputs.ready == 'true'", warm)
        self.assertEqual(warm.count("actions/cache/save@"), 1)
        self.assertIn('restore-keys: ${{ steps.cache_key.outputs.prefix }}', verify)
        self.assertIn('key: ${{ steps.cache_key.outputs.key }}', verify)
        self.assertIn("path: .lake/lean-cache", verify)
        self.assertIn("path: .lake/lean-cache", warm)
        self.assertIn("*restore", warm)
        self.assertIn('["--compiled", "--require-compiled"]', verify)
        self.assertLess(verify.index('"$GITHUB_REF" = refs/heads/main'), verify.index("git checkout --detach"))
        for action in re.findall(r"uses: (\S+)", ci):
            self.assertRegex(action, r"@[0-9a-f]{40}$")

    def test_fork_pr_cannot_modify_lean_config(self):
        ci = (Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml").read_text()
        static, lean_verify = ci.split("\n  lean-verify:\n")
        self.assertIn("HEAD_REPO_FULL_NAME: ${{ github.event.pull_request.head.repo.full_name }}", static)
        self.assertIn("REPO_FULL_NAME: ${{ github.repository }}", static)
        for cfg in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            self.assertIn(cfg, static)
        self.assertIn("fork pull requests may not modify Lean configuration files", static)
        self.assertIn("needs: static-checks", lean_verify)

    def test_lean_verify_shards_with_matrix_and_runs_tool_tests_on_shard_zero(self):
        ci = (Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml").read_text()
        static, rest = ci.split("\n  lean-verify:\n")
        lean_verify = rest.split("\n  heavy-certificates:\n")[0]
        self.assertIn("lean_shards:", static)
        self.assertIn("lean_shard_count:", static)
        self.assertIn("fail-fast: false", lean_verify)
        self.assertIn("shard: ${{ fromJson(needs.static-checks.outputs.lean_shards) }}", lean_verify)
        self.assertIn('--shard-index "$SHARD_INDEX" --shard-count "$SHARD_COUNT"', lean_verify)
        self.assertIn("needs.static-checks.outputs.run_real_lean_tool_tests == 'true' && matrix.shard == 0", lean_verify)
