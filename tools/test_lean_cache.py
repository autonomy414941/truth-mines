"""Exercise cache behavior without invoking Lean or Lake."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
from zipfile import ZipFile, ZipInfo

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

    def test_heavy_package_excludes_decide_kernel_and_downstream_but_keeps_shared_and_clean_internals(self):
        # A shared module with decide +kernel MUST stay cached and MUST NOT poison heavy packages.
        (self.root / self.helper).write_text("import Mathlib.Init\ntheorem h : True := by decide +kernel\n")
        files = {
            "TruthMines/HeavyDk/Clean0.lean": "import TruthMines.Core.Base\ntheorem c0 : True := trivial\n",
            "TruthMines/HeavyDk/Clean1.lean": "import TruthMines.HeavyDk.Clean0\ntheorem c1 : True := trivial\n",
            "TruthMines/HeavyDk/DkShard.lean": "import TruthMines.HeavyDk.Clean1\ntheorem d : True := by decide +kernel\n",
            "TruthMines/HeavyDk/DkAgg.lean": "import TruthMines.HeavyDk.DkShard\ntheorem a : True := trivial\n",
            "TruthMines/HeavyDk/Main.lean": "import TruthMines.HeavyDk.DkAgg\ntheorem m : True := trivial\n",
        }
        for path, text in files.items():
            source = self.root / path
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(text)
            for rel in cache.artifacts(path):
                dest = self.build / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(rel.as_posix().encode())
        graph = cache.targets.local_import_graph(self.root)
        with mock.patch.object(cache, "HEAVY_PACKAGE_INTERNAL_THRESHOLD", 3):
            cached = cache.cached_modules(graph, root=self.root)
            self.assertIn(self.helper, cached)
            self.assertIn(self.base, cached)
            self.assertIn("TruthMines/HeavyDk/Clean0.lean", cached)
            self.assertIn("TruthMines/HeavyDk/Clean1.lean", cached)
            self.assertNotIn("TruthMines/HeavyDk/DkShard.lean", cached)
            self.assertNotIn("TruthMines/HeavyDk/DkAgg.lean", cached)
            self.assertNotIn("TruthMines/HeavyDk/Main.lean", cached)
            plan = cache.warm_plan(self.root, graph)
            self.assertEqual(
                set(plan.files),
                {self.helper, self.base, "TruthMines/HeavyDk/Clean0.lean", "TruthMines/HeavyDk/Clean1.lean"},
            )


class BundleTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo"
        self.out = Path(tmp.name) / "bundles"
        self.root.mkdir()
        self.out.mkdir()
        self.build = self.root / cache.BUILD
        self.mod_a = "TruthMines/Pkg/A.lean"
        self.mod_b = "TruthMines/Pkg/B.lean"
        self.mod_c = "TruthMines/Pkg/C.lean"
        for path, text in {
            self.mod_a: "theorem a : True := trivial\n",
            self.mod_b: "import TruthMines.Pkg.A\ntheorem b : True := trivial\n",
            self.mod_c: "import TruthMines.Pkg.A\ntheorem c : True := trivial\n",
        }.items():
            src = self.root / path
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(text, encoding="utf-8")
            for rel in cache.artifacts(path):
                dest = self.build / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(f"data:{rel.as_posix()}".encode())
                Path(str(dest) + ".hash").write_text("sidecar")

    def test_export_and_import_roundtrip_excludes_hash_and_deletes_archives(self):
        f_zip = self.out / "foundation.zip"
        s0_zip = self.out / "shard-0.zip"
        s1_zip = self.out / "shard-1.zip"
        self.assertEqual(cache.export_bundle(self.root, f_zip, [self.mod_a]), 1)
        self.assertEqual(cache.export_bundle(self.root, s0_zip, [self.mod_b]), 1)
        self.assertEqual(cache.export_bundle(self.root, s1_zip, [self.mod_c]), 1)
        with ZipFile(f_zip) as zf:
            self.assertFalse(any(name.endswith(".hash") for name in zf.namelist()))

        shutil.rmtree(self.build)
        imported = cache.import_bundle(
            self.root,
            self.out,
            [self.mod_a, self.mod_b, self.mod_c],
            ["foundation.zip", "shard-0.zip", "shard-1.zip"],
        )
        self.assertEqual(imported, 3)
        self.assertEqual(list(self.out.iterdir()), [])
        for mod in (self.mod_a, self.mod_b, self.mod_c):
            for rel in cache.artifacts(mod):
                self.assertEqual((self.build / rel).read_bytes(), f"data:{rel.as_posix()}".encode())
                self.assertFalse(Path(str(self.build / rel) + ".hash").exists())

    def test_export_fails_closed_on_missing_required_output(self):
        (self.build / "ir/TruthMines/Pkg/A.c").unlink()
        with self.assertRaisesRegex(RuntimeError, "missing required Lake outputs"):
            cache.export_bundle(self.root, self.out / "foundation.zip", [self.mod_a])

    def test_import_rejects_archive_mismatch_sha_mismatch_duplicates_and_missing_modules(self):
        f_zip = self.out / "foundation.zip"
        cache.export_bundle(self.root, f_zip, [self.mod_a])

        # Extra unexpected archive
        (self.out / "extra.zip").write_bytes(b"unused")
        with self.assertRaisesRegex(RuntimeError, "archive set mismatch"):
            cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])
        (self.out / "extra.zip").unlink()

        # Missing expected archive
        with self.assertRaisesRegex(RuntimeError, "archive set mismatch"):
            cache.import_bundle(self.root, self.out, [self.mod_a, self.mod_b], ["foundation.zip", "shard-0.zip"])

        # Duplicate module across two archives
        shutil.copy2(f_zip, self.out / "shard-0.zip")
        with self.assertRaisesRegex(RuntimeError, "duplicate module"):
            cache.import_bundle(self.root, self.out, [self.mod_a, self.mod_b], ["foundation.zip", "shard-0.zip"])
        (self.out / "shard-0.zip").unlink(missing_ok=True)

        # Missing module after all archives processed
        cache.export_bundle(self.root, f_zip, [self.mod_a])
        with self.assertRaisesRegex(RuntimeError, "missing expected modules"):
            cache.import_bundle(self.root, self.out, [self.mod_a, self.mod_b], ["foundation.zip"])

        # Source SHA-256 mismatch
        cache.export_bundle(self.root, f_zip, [self.mod_a])
        (self.root / self.mod_a).write_text("theorem a_modified : True := trivial\n", encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
            cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])

    def test_import_rejects_traversal_symlink_hash_unexpected_member_and_low_space(self):
        def make_clean() -> Path:
            p = self.out / "foundation.zip"
            if p.exists():
                p.unlink()
            cache.export_bundle(self.root, p, [self.mod_a])
            return p

        # Path traversal
        z = make_clean()
        with ZipFile(z, "a") as zf:
            zf.writestr("../escape", "bad")
        with self.assertRaisesRegex(RuntimeError, "path traversal"):
            cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])

        # Symlink ZipInfo
        z = make_clean()
        with ZipFile(z, "a") as zf:
            info = ZipInfo("lib/lean/TruthMines/Pkg/A.olean")
            info.external_attr = 0o120777 << 16
            zf.writestr(info, "/etc/passwd")
        with self.assertRaisesRegex(RuntimeError, "non-regular zip member"):
            cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])

        # .hash sidecar injected
        z = make_clean()
        with ZipFile(z, "a") as zf:
            zf.writestr("lib/lean/TruthMines/Pkg/A.olean.hash", "forged")
        with self.assertRaisesRegex(RuntimeError, "disallowed member path"):
            cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])

        # Unexpected member outside allowlist
        z = make_clean()
        with ZipFile(z, "a") as zf:
            zf.writestr("lib/lean/TruthMines/Pkg/B.olean", "rogue")
        with self.assertRaisesRegex(RuntimeError, "not in allowlist"):
            cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])

        # Low disk space
        make_clean()
        with mock.patch.object(cache.shutil, "disk_usage", return_value=mock.Mock(free=cache.RESERVE)):
            with self.assertRaisesRegex(RuntimeError, "insufficient disk space"):
                cache.import_bundle(self.root, self.out, [self.mod_a], ["foundation.zip"])

    def test_cli_export_and_import_bundle_roundtrip(self):
        plan_path = self.out / "plan.json"
        in_dir = self.out / "in"
        in_dir.mkdir()
        plan_path.write_text(
            json.dumps(
                {
                    "export_modules": [self.mod_a],
                    "restore_modules": [self.mod_a],
                    "expected_archives": ["foundation.zip"],
                }
            ),
            encoding="utf-8",
        )
        script = Path(__file__).resolve().with_name("lean_cache.py")
        subprocess.run(
            [sys.executable, "-E", "-B", str(script), "export-bundle", "--plan", str(plan_path), "--out", str(in_dir / "foundation.zip")],
            cwd=self.root,
            check=True,
            capture_output=True,
            text=True,
        )
        shutil.rmtree(self.build)
        subprocess.run(
            [sys.executable, "-E", "-B", str(script), "import-bundle", "--plan", str(plan_path), "--in", str(in_dir)],
            cwd=self.root,
            check=True,
            capture_output=True,
            text=True,
        )
        self.assertTrue((self.build / "lib/lean/TruthMines/Pkg/A.olean").is_file())
        self.assertEqual(list(in_dir.iterdir()), [])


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
        static, after_static = ci.split("\n  lean-foundation:\n")
        lean_foundation, rest = after_static.split("\n  lean-verify:\n")
        lean_verify, rest2 = rest.split("\n  lean-join:\n")
        lean_join = rest2.split("\n  heavy-certificates:\n")[0]
        self.assertIn("HEAD_REPO_FULL_NAME: ${{ github.event.pull_request.head.repo.full_name }}", static)
        self.assertIn("REPO_FULL_NAME: ${{ github.repository }}", static)
        for cfg in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            self.assertIn(cfg, static)
        self.assertIn("fork pull requests may not modify Lean configuration files", static)
        self.assertIn("needs: static-checks", lean_foundation)
        self.assertIn("needs: [static-checks, lean-foundation]", lean_verify)
        self.assertIn("needs: [static-checks, lean-foundation, lean-verify]", lean_join)

    def test_lean_verify_shards_with_matrix_and_runs_tool_tests_on_shard_zero(self):
        ci = (Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml").read_text()
        static, rest = ci.split("\n  lean-verify:\n")
        lean_verify = rest.split("\n  lean-join:\n")[0]
        self.assertIn("lean_shards:", static)
        self.assertIn("lean_shard_count:", static)
        self.assertIn("dag_mode:", static)
        self.assertIn("has_foundation:", static)
        self.assertIn("fail-fast: false", lean_verify)
        self.assertIn("shard: ${{ fromJson(needs.static-checks.outputs.lean_shards) }}", lean_verify)
        self.assertIn('--shard-index "$SHARD_INDEX" --shard-count "$SHARD_COUNT"', lean_verify)
        self.assertIn("needs.static-checks.outputs.run_real_lean_tool_tests == 'true' && matrix.shard == 0", lean_verify)

    def test_three_stage_dag_workflow_contracts(self):
        ci_path = Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml"
        ci = ci_path.read_text(encoding="utf-8")
        try:
            import yaml  # type: ignore[import-not-found]
        except ImportError:
            yaml = None
        if yaml is not None:
            parsed = yaml.safe_load(ci)
            self.assertEqual(
                list(parsed["jobs"]),
                [
                    "static-checks",
                    "lean-foundation",
                    "lean-verify",
                    "lean-join",
                    "heavy-certificates",
                    "ci-gate",
                    "warm-lean",
                ],
            )
            for job_name in ("lean-foundation", "lean-verify", "lean-join"):
                self.assertEqual(parsed["jobs"][job_name]["permissions"], {"contents": "read"})

        self.assertIn("actions/upload-artifact@", ci)
        self.assertIn("actions/download-artifact@", ci)
        self.assertNotIn("actions: write", ci)
        self.assertIn("retention-days: 1", ci)
        self.assertIn("overwrite: true", ci)
        self.assertIn("if-no-files-found: error", ci)
        self.assertIn("compression-level: 0", ci)
        self.assertIn('"build", "--no-build", *restored', ci)
        self.assertIn("restored DAG artifacts failed lake build --no-build freshness check", ci)
        self.assertIn("checked-out HEAD $head_sha does not match static-checks head_sha $EXPECTED_HEAD_SHA", ci)
        self.assertIn("Verify guard: cgroup_scope=", ci)

        _, ci_gate_and_warm = ci.split("\n  ci-gate:\n")
        ci_gate, warm = ci_gate_and_warm.split("\n  warm-lean:\n")
        self.assertIn("needs: [static-checks, lean-foundation, lean-verify, lean-join, heavy-certificates]", ci_gate)
        self.assertIn("LEAN_FOUNDATION_RESULT", ci_gate)
        self.assertIn("LEAN_JOIN_RESULT", ci_gate)
        self.assertIn("needs: [static-checks, lean-foundation, lean-verify, lean-join]", warm)
        self.assertIn("needs.lean-foundation.result == 'success'", warm)
        self.assertIn("needs.lean-join.result == 'success'", warm)
