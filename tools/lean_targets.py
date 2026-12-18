#!/usr/bin/env python3
"""Select the Lean files that CI builds and verifies for a git diff.

A change to a shared module (for example `TruthMines/Core/*`) can break modules
that the diff never touches. From the diff between a base commit and `HEAD`,
this tool selects two sets of files:

- changed: the Lean files that the diff adds, copies, modifies, or renames,
  except `lakefile.lean` and files under `tools/`.
- downstream: every other `TruthMines/**/*.lean` module that imports, directly
  or through other modules, a changed module or a module that the diff deletes
  or renames away.

CI builds both sets with `lake build` and audits both with
`tools/verify_lean.py --compiled`. Downstream modules are audited as well as
built because the macros, elaborators, and tactics of a changed module run
while Lean elaborates every module that imports it. They can change what those
modules prove, or which axioms they use, without changing their source.

The tool also walks the upstream imports of every selected file. It collects
the Mathlib cache modules to fetch, and it reports local imports that resolve
to no file, including imports of deleted or renamed modules. When the diff
changes the Lean configuration but no Lean file, it selects
`TruthMines/Core/NumberTheory/ModPow.lean` alone as a smoke target.

Usage, from the repository root:

    python3 tools/lean_targets.py --base BASE_SHA [--lean-config-changed]
        [--plan-out PATH] [--github-output PATH]

The command exits with code 0 when the selection succeeds and code 1 when a
selected file imports a local module that has no file.
"""

from __future__ import annotations

import argparse
import collections
import dataclasses
import json
import math
import subprocess
import sys
from collections.abc import Iterable, Sequence
from pathlib import Path, PurePosixPath

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

# The submission gate owns the Lean header parser; reuse it so both gates agree.
from check_submission import _extract_lean_header_imports_from_lines  # noqa: E402

LOCAL_ROOT = "TruthMines"
SMOKE_FILE = "TruthMines/Core/NumberTheory/ModPow.lean"
SMOKE_CACHE_IMPORT = "Mathlib.Init"
SIX_VS_SEVEN_ROOT = "SixVsSeven"
DOWNSTREAM_PREFIX = "downstream "
DEFAULT_MAX_SHARDS = 8
SHARD_TARGET_WEIGHT = 35
DECIDE_KERNEL_WEIGHT = 2
HEAVY_PACKAGE_INTERNAL_THRESHOLD = 50
# Import roots served by `lake exe cache get` from the Mathlib cache.
MATHLIB_CACHE_ROOTS = frozenset(
    {
        "Mathlib", "Batteries", "BatteriesRecycling", "Aesop", "Cli", "ImportGraph", "LeanSearchClient",
        "Plausible", "Qq", "ProofWidgets", "Archive", "Counterexamples", "Wanted", "MathlibTest",
        "Requests", "OpenAIClient", "Reap", "Canonical", "Duper", "Auto", "PremiseSelection", "Hammer",
    }
)


def header_imports(path: Path) -> list[str]:
    """Return the modules that a Lean file imports in its header, skipping comments."""
    with path.open(encoding="utf-8", errors="replace") as fh:
        return [module for _, module in _extract_lean_header_imports_from_lines(fh)]


def is_verifiable_lean(rel_path: str) -> bool:
    """Return whether CI builds or verifies a changed path as a Lean source file."""
    return rel_path.endswith(".lean") and rel_path != "lakefile.lean" and not rel_path.startswith("tools/")


def module_name(rel_path: str) -> str | None:
    """Return the module of a `TruthMines/**/*.lean` path, or None for any other path."""
    path = PurePosixPath(rel_path)
    if path.suffix != ".lean" or len(path.parts) < 2 or path.parts[0] != LOCAL_ROOT:
        return None
    return ".".join(path.with_suffix("").parts)


def module_path(module: str) -> str | None:
    """Return the file of a local `TruthMines` module, or None when the name is malformed."""
    parts = module.split(".")
    if parts[0] != LOCAL_ROOT or any(not part or "/" in part or "\\" in part for part in parts):
        return None
    return "/".join(parts) + ".lean"


def package_name(rel_path: str) -> str:
    """Return the top-level package under `TruthMines/` for a local Lean file."""
    parts = PurePosixPath(rel_path).with_suffix("").parts
    return parts[1] if len(parts) > 1 else parts[0]


def local_imports(graph: dict[str, list[str]], files: Iterable[str]) -> set[str]:
    """Find local dependencies transitively imported by `files` inside `graph`."""
    pending = list(files)
    found: set[str] = set()
    while pending:
        for mod in graph.get(pending.pop(), []):
            path = module_path(mod)
            if path in graph and path not in found:
                found.add(path)
                pending.append(path)
    return found


def shared_modules(graph: dict[str, list[str]]) -> set[str]:
    """Find local modules imported across top-level packages and their local dependencies."""
    cross_roots: list[str] = []
    seen: set[str] = set()
    for src, mods in graph.items():
        src_pkg = package_name(src)
        for mod in mods:
            dst = module_path(mod)
            if dst in graph and dst not in seen and package_name(dst) != src_pkg:
                seen.add(dst)
                cross_roots.append(dst)
    return seen | local_imports(graph, cross_roots)


def heavy_package_internal_modules(
    graph: dict[str, list[str]],
    *,
    shared: set[str] | None = None,
    threshold: int = HEAVY_PACKAGE_INTERNAL_THRESHOLD,
) -> set[str]:
    """Find internal dependencies of large packages (`>= threshold`) that import shared modules."""
    if shared is None:
        shared = shared_modules(graph)
    imported = {
        dst
        for mods in graph.values()
        for mod in mods
        if (dst := module_path(mod)) in graph
    }
    by_pkg_internal: dict[str, list[str]] = collections.defaultdict(list)
    by_pkg_all: dict[str, list[str]] = collections.defaultdict(list)
    for path in graph:
        pkg = package_name(path)
        by_pkg_all[pkg].append(path)
        if path not in shared and path in imported:
            by_pkg_internal[pkg].append(path)
    selected: set[str] = set()
    for pkg, mods in by_pkg_internal.items():
        if len(mods) < threshold:
            continue
        if any(
            (dst := module_path(mod)) in shared
            for path in by_pkg_all[pkg]
            for mod in graph.get(path, ())
        ):
            selected.update(mods)
            selected.update(local_imports(graph, mods) - shared)
    return selected


def cached_modules(
    graph: dict[str, list[str]],
    *,
    threshold: int = HEAVY_PACKAGE_INTERNAL_THRESHOLD,
) -> set[str]:
    """Find all local modules eligible for the main Lean build cache."""
    shared = shared_modules(graph)
    return shared | heavy_package_internal_modules(graph, shared=shared, threshold=threshold)


def local_import_graph(root: Path) -> dict[str, list[str]]:
    """Map each `TruthMines/**/*.lean` file under `root` to the local modules it imports."""
    graph: dict[str, list[str]] = {}
    local_dir = root / LOCAL_ROOT
    if not local_dir.is_dir():
        return graph
    for path in sorted(local_dir.rglob("*.lean")):
        if path.is_file():
            graph[path.relative_to(root).as_posix()] = [
                module for module in header_imports(path) if module.split(".")[0] == LOCAL_ROOT
            ]
    return graph


def downstream_files(graph: dict[str, list[str]], seed_modules: Iterable[str]) -> set[str]:
    """Return the files in `graph` that import a seed module, directly or through other files."""
    importers: dict[str, set[str]] = collections.defaultdict(set)
    for rel_path, imports in graph.items():
        for module in imports:
            importers[module].add(rel_path)
    found: set[str] = set()
    queue = collections.deque(seed_modules)
    while queue:
        for rel_path in importers.get(queue.popleft(), ()):
            if rel_path not in found:
                found.add(rel_path)
                if (module := module_name(rel_path)) is not None:
                    queue.append(module)
    return found


@dataclasses.dataclass(frozen=True)
class UpstreamImports:
    """What the upstream import closure of the selected files needs before Lake can build it."""

    local_files: int
    cache_imports: tuple[str, ...]
    needs_six_vs_seven: bool
    missing: tuple[str, ...]


def upstream_imports(root: Path, rel_paths: Iterable[str], deleted_modules: Iterable[str] = ()) -> UpstreamImports:
    """Walk the local imports of `rel_paths` and classify every import in their closure."""
    deleted = set(deleted_modules)
    queue = collections.deque(rel_paths)
    visited: set[str] = set()
    cache_imports: set[str] = set()
    missing: set[str] = set()
    needs_six_vs_seven = False
    while queue:
        rel_path = queue.popleft()
        if rel_path in visited or not (root / rel_path).is_file():
            continue
        visited.add(rel_path)
        for module in header_imports(root / rel_path):
            top = module.split(".")[0]
            if top == LOCAL_ROOT:
                dep = module_path(module)
                if dep is None:
                    missing.add(f"{rel_path}: malformed local import `{module}`")
                elif module in deleted:
                    missing.add(f"{rel_path}: imports deleted or renamed module `{module}`")
                elif not (root / dep).is_file():
                    missing.add(f"{rel_path}: missing local import `{module}` (expected `{dep}`)")
                elif dep not in visited:
                    queue.append(dep)
            elif top == SIX_VS_SEVEN_ROOT:
                needs_six_vs_seven = True
            elif top in MATHLIB_CACHE_ROOTS:
                cache_imports.add(module)
    return UpstreamImports(len(visited), tuple(sorted(cache_imports)), needs_six_vs_seven, tuple(sorted(missing)))


def build_groups(rel_paths: Iterable[str], prefix: str = "") -> list[tuple[str, list[str]]]:
    """Group `TruthMines` files into sequential `lake build` batches, one per top-level package.

    Top-level packages are ordered lexicographically and files directly under `TruthMines/`
    come last. Building one package at a time avoids concurrent memory spikes
    across unrelated heavy kernel-reduction packages.
    """
    groups: dict[str, list[str]] = collections.defaultdict(list)
    for rel_path in sorted(set(rel_paths)):
        if (module := module_name(rel_path)) is None:
            continue
        parts = PurePosixPath(rel_path).parts
        groups["/" if len(parts) == 2 else parts[1]].append(module)
    root_modules = groups.pop("/", [])
    ordered = [(f"TruthMines/{package}", groups[package]) for package in sorted(groups)]
    if root_modules:
        ordered.append(("TruthMines (root)", root_modules))
    return [(prefix + label, modules) for label, modules in ordered]


@dataclasses.dataclass(frozen=True)
class LeanTargets:
    """The Lean files that CI builds and verifies for one diff."""

    changed: tuple[str, ...]
    downstream: tuple[str, ...]
    deleted_modules: tuple[str, ...]
    smoke_only: bool
    upstream: UpstreamImports
    all_changed: tuple[str, ...] = ()

    @property
    def files(self) -> tuple[str, ...]:
        return self.changed + self.downstream

    def build_groups(self) -> list[tuple[str, list[str]]]:
        """Changed packages first, so a broken change fails before its dependents build."""
        return build_groups(self.changed) + build_groups(self.downstream, DOWNSTREAM_PREFIX)

    def to_json(self) -> dict[str, object]:
        return {
            "changed": list(self.changed),
            "downstream": list(self.downstream),
            "all_changed": list(self.all_changed or self.changed),
            "deleted_modules": list(self.deleted_modules),
            "smoke_only": self.smoke_only,
            "build_groups": [{"label": label, "modules": modules} for label, modules in self.build_groups()],
            "upstream_local_files": self.upstream.local_files,
            "cache_imports": list(self.upstream.cache_imports),
            "needs_six_vs_seven": self.upstream.needs_six_vs_seven,
            "missing_imports": list(self.upstream.missing),
        }


def _count_decide_kernel(path: Path) -> int:
    if not path.is_file():
        return 0
    return path.read_bytes().count(b"decide +kernel")


def _group_weights(root: Path, graph: dict[str, list[str]], targets: LeanTargets) -> dict[str, int]:
    selected = set(targets.files)
    cached = cached_modules(graph)
    file_weights: dict[str, int] = {}

    def file_weight(rel_path: str) -> int:
        if rel_path not in file_weights:
            file_weights[rel_path] = 1 + DECIDE_KERNEL_WEIGHT * _count_decide_kernel(root / rel_path)
        return file_weights[rel_path]

    weights: dict[str, int] = {}
    for label, modules in targets.build_groups():
        group_files = [p for m in modules if (p := module_path(m)) is not None]
        closure = set(group_files) | local_imports(graph, group_files)
        uncached = (closure - cached) | (closure & selected)
        weights[label] = max(1, sum(file_weight(p) for p in uncached))
    return weights


def _assign_groups_to_shards(
    groups: list[tuple[str, list[str]]],
    weights: dict[str, int],
    shard_count: int,
) -> list[list[tuple[str, list[str]]]]:
    order = {label: idx for idx, (label, _) in enumerate(groups)}
    bins: list[tuple[int, int, list[tuple[str, list[str]]]]] = [(0, idx, []) for idx in range(shard_count)]
    for group in sorted(groups, key=lambda g: (-weights[g[0]], g[0])):
        best = min(range(shard_count), key=lambda i: (bins[i][0], bins[i][1]))
        load, idx, assigned = bins[best]
        assigned.append(group)
        bins[best] = (load + weights[group[0]], idx, assigned)
    return [sorted(assigned, key=lambda g: order[g[0]]) for _, _, assigned in bins]


def plan_shard_count(
    root: Path,
    targets: LeanTargets,
    *,
    max_shards: int = DEFAULT_MAX_SHARDS,
) -> int:
    """Choose the number of parallel CI shards (1..max_shards) for `targets`."""
    if max_shards < 1:
        raise ValueError(f"max_shards must be >= 1, got {max_shards}")
    groups = targets.build_groups()
    if max_shards == 1 or len(groups) <= 1:
        return 1
    weights = _group_weights(root, local_import_graph(root), targets)
    total_weight = sum(weights.values())
    return min(max_shards, len(groups), max(1, math.ceil(total_weight / SHARD_TARGET_WEIGHT)))


def select_shard(
    root: Path,
    targets: LeanTargets,
    shard_index: int,
    shard_count: int,
) -> LeanTargets:
    """Return the disjoint sub-selection assigned to shard `shard_index` of `shard_count`."""
    if shard_count < 1:
        raise ValueError(f"shard_count must be >= 1, got {shard_count}")
    if not 0 <= shard_index < shard_count:
        raise ValueError(f"shard_index {shard_index} out of range for shard_count {shard_count}")
    if shard_count == 1:
        return targets

    empty_upstream = UpstreamImports(0, (), False, ())
    groups = targets.build_groups()
    if not groups:
        if shard_index == 0:
            return targets
        return LeanTargets((), (), targets.deleted_modules, False, empty_upstream, all_changed=targets.changed)

    active_shards = min(shard_count, len(groups))
    if shard_index >= active_shards:
        return LeanTargets((), (), targets.deleted_modules, False, empty_upstream, all_changed=targets.changed)

    weights = _group_weights(root, local_import_graph(root), targets)
    assigned = _assign_groups_to_shards(groups, weights, active_shards)[shard_index]
    assigned_changed_files = {
        p
        for label, mods in assigned
        if not label.startswith(DOWNSTREAM_PREFIX)
        for m in mods
        if (p := module_path(m)) is not None
    }
    assigned_downstream_files = {
        p
        for label, mods in assigned
        if label.startswith(DOWNSTREAM_PREFIX)
        for m in mods
        if (p := module_path(m)) is not None
    }
    shard_changed = [
        p
        for p in targets.changed
        if p in assigned_changed_files or (shard_index == 0 and module_name(p) is None)
    ]
    shard_downstream = [p for p in targets.downstream if p in assigned_downstream_files]
    shard_upstream = upstream_imports(root, shard_changed + shard_downstream, targets.deleted_modules)
    shard_smoke = targets.smoke_only and shard_index == 0
    if shard_smoke and not shard_upstream.cache_imports:
        shard_upstream = dataclasses.replace(shard_upstream, cache_imports=(SMOKE_CACHE_IMPORT,))
    return LeanTargets(
        tuple(shard_changed),
        tuple(shard_downstream),
        targets.deleted_modules,
        shard_smoke,
        shard_upstream,
        all_changed=targets.changed,
    )


def select_targets(
    root: Path,
    changed_paths: Iterable[str],
    deleted_paths: Iterable[str] = (),
    *,
    lean_config_changed: bool = False,
) -> LeanTargets:
    """Select the changed and downstream Lean files for a diff of a checkout at `root`.

    `changed_paths` are the paths that the diff adds, copies, modifies, or renames
    to; `deleted_paths` are the paths that it deletes or renames away.
    """
    changed = sorted({p for p in changed_paths if is_verifiable_lean(p) and (root / p).is_file()})
    deleted_modules = sorted({m for p in deleted_paths if (m := module_name(p)) is not None})
    smoke_only = not changed and lean_config_changed and (root / SMOKE_FILE).is_file()
    downstream: list[str] = []
    if smoke_only:
        changed = [SMOKE_FILE]
    else:
        changed_modules = {m for p in changed if (m := module_name(p)) is not None}
        seeds = changed_modules | set(deleted_modules)
        if seeds:
            downstream = sorted(downstream_files(local_import_graph(root), seeds) - set(changed))
    upstream = upstream_imports(root, changed + downstream, deleted_modules)
    if smoke_only and not upstream.cache_imports:
        upstream = dataclasses.replace(upstream, cache_imports=(SMOKE_CACHE_IMPORT,))
    return LeanTargets(tuple(changed), tuple(downstream), tuple(deleted_modules), smoke_only, upstream)


def git_diff_paths(root: Path, base: str, diff_filter: str) -> list[str]:
    """Return the paths of `git diff base HEAD` with rename detection off, filtered by status."""
    out = subprocess.run(
        ["git", "diff", "-z", "--name-only", "--no-renames", f"--diff-filter={diff_filter}", base, "HEAD"],
        cwd=root,
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    return [p for p in out.split("\0") if p]


def format_summary(targets: LeanTargets) -> str:
    up = targets.upstream
    groups = targets.build_groups()
    lines = [
        f"Lean targets: {len(targets.changed)} changed, {len(targets.downstream)} downstream "
        f"(smoke_only={targets.smoke_only}, deleted_modules={len(targets.deleted_modules)})",
        f"Upstream closure: {up.local_files} local file(s), {len(up.cache_imports)} Mathlib cache import(s), "
        f"six_vs_seven={up.needs_six_vs_seven}",
    ]
    other = [p for p in targets.changed if module_name(p) is None]
    if other:
        lines.append(f"Changed Lean files outside TruthMines (verified, not built): {len(other)}")
        lines += [f"    {p}" for p in other]
    lines.append(f"Build groups: {len(groups)}")
    for idx, (label, modules) in enumerate(groups, start=1):
        lines.append(f"  [{idx}/{len(groups)}] {label} ({len(modules)} module(s))")
        lines += [f"      {module}" for module in modules]
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Select the Lean files that CI builds and verifies for a git diff.")
    parser.add_argument("--base", required=True, help="Base commit; the diff runs from it to HEAD.")
    parser.add_argument("--root", type=Path, default=Path("."), help="Repository root (default: current directory).")
    parser.add_argument(
        "--lean-config-changed",
        action="store_true",
        help="The diff changes the Lean configuration; without changed Lean files, select the smoke target.",
    )
    parser.add_argument("--plan-out", type=Path, help="Write the selection as JSON to this path.")
    parser.add_argument("--github-output", type=Path, help="Append step outputs (has_targets and counts) to this file.")
    parser.add_argument(
        "--max-shards",
        type=int,
        default=DEFAULT_MAX_SHARDS,
        help=f"Maximum number of parallel CI shards to plan (default: {DEFAULT_MAX_SHARDS}).",
    )
    parser.add_argument("--shard-index", type=int, help="0-based shard index to select (requires --shard-count).")
    parser.add_argument("--shard-count", type=int, help="Total number of shards (requires --shard-index).")
    args = parser.parse_args(argv)

    if (args.shard_index is None) != (args.shard_count is None):
        parser.error("--shard-index and --shard-count must be provided together.")
    if args.max_shards < 1:
        parser.error("--max-shards must be >= 1.")
    if args.shard_index is not None and (args.shard_count < 1 or not 0 <= args.shard_index < args.shard_count):
        parser.error("--shard-index must satisfy 0 <= shard_index < shard_count.")

    targets = select_targets(
        args.root,
        git_diff_paths(args.root, args.base, "ACMR"),
        git_diff_paths(args.root, args.base, "D"),
        lean_config_changed=args.lean_config_changed,
    )
    full_missing = targets.upstream.missing
    planned_shards: int | None = None
    if args.shard_index is not None:
        print(f"Shard {args.shard_index + 1}/{args.shard_count}", flush=True)
        targets = select_shard(args.root, targets, args.shard_index, args.shard_count)
    else:
        planned_shards = plan_shard_count(args.root, targets, max_shards=args.max_shards)
    print(format_summary(targets), flush=True)
    if args.plan_out is not None:
        args.plan_out.write_text(json.dumps(targets.to_json(), indent=2) + "\n", encoding="utf-8")
    if args.github_output is not None:
        with args.github_output.open("a", encoding="utf-8") as fh:
            fh.write(f"has_targets={str(bool(targets.files)).lower()}\n")
            fh.write(f"changed_count={len(targets.changed)}\n")
            fh.write(f"downstream_count={len(targets.downstream)}\n")
            if planned_shards is not None:
                fh.write(f"shard_count={planned_shards}\n")
                fh.write(f"shards={json.dumps(list(range(planned_shards)))}\n")
    if full_missing:
        print(
            "ERROR: selected Lean files import local modules that have no file:\n"
            + "\n".join(f"  {line}" for line in full_missing),
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
