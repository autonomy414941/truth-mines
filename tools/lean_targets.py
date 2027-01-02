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
from concept_contract import audit_digest, audit_pair, concept_role, pinned_claims  # noqa: E402

LOCAL_ROOT = "TruthMines"
SMOKE_FILE = "TruthMines/Core/NumberTheory/ModPow.lean"
SMOKE_CACHE_IMPORT = "Mathlib.Init"
DOWNSTREAM_PREFIX = "downstream "
DEFAULT_MAX_SHARDS = 8
SHARD_TARGET_WEIGHT = 35
DECIDE_KERNEL_WEIGHT = 2
HEAVY_PACKAGE_INTERNAL_THRESHOLD = 50
DAG_SINGLE_GROUP_MIN_WEIGHT = 2 * SHARD_TARGET_WEIGHT
DAG_MIN_SPEEDUP = 1.8
DAG_RATIO_GRID = (0.0, 0.05, 0.15, 0.25, 0.40)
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
    """Return the package name under `TruthMines/` for a local Lean file."""
    concept = concept_role(rel_path)
    if concept is not None:
        return concept.owner.removeprefix("TruthMines.").replace(".", "/")
    parts = PurePosixPath(rel_path).with_suffix("").parts
    if len(parts) > 2 and parts[1] == "Results":
        return f"Results/{parts[2]}"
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
    root: Path | None = None,
    shared: set[str] | None = None,
    threshold: int | None = None,
) -> set[str]:
    """Find internal dependencies of large packages (`>= threshold`) that import shared modules.

    When `root` is provided, excludes package-internal `decide +kernel` modules and their
    intra-package downstream importers so post-merge cache warming stays fast and bounded,
    while never excluding cross-package `shared_modules(graph)`.
    """
    limit = HEAVY_PACKAGE_INTERNAL_THRESHOLD if threshold is None else threshold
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
        if len(mods) < limit:
            continue
        pkg_files = set(by_pkg_all[pkg])
        if any(
            (dst := module_path(mod)) in shared
            for path in pkg_files
            for mod in graph.get(path, ())
        ):
            pkg_selected = set(mods) | (local_imports(graph, mods) - shared)
            if root is not None:
                pkg_dk = {
                    path
                    for path in pkg_files
                    if path not in shared and _count_decide_kernel(root / path) > 0
                }
                if pkg_dk:
                    dk_seeds = {m for p in pkg_dk if (m := module_name(p)) is not None}
                    pkg_selected -= pkg_dk | (downstream_files(graph, dk_seeds) & pkg_files)
            selected.update(pkg_selected)
    return selected


def cached_modules(
    graph: dict[str, list[str]],
    *,
    root: Path | None = None,
    threshold: int | None = None,
) -> set[str]:
    """Find all local modules eligible for the main Lean build cache."""
    shared = shared_modules(graph)
    return shared | heavy_package_internal_modules(graph, root=root, shared=shared, threshold=threshold)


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
    missing: tuple[str, ...]


def upstream_imports(root: Path, rel_paths: Iterable[str], deleted_modules: Iterable[str] = ()) -> UpstreamImports:
    """Walk the local imports of `rel_paths` and classify every import in their closure."""
    deleted = set(deleted_modules)
    queue = collections.deque(rel_paths)
    visited: set[str] = set()
    cache_imports: set[str] = set()
    missing: set[str] = set()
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
            elif top in MATHLIB_CACHE_ROOTS:
                cache_imports.add(module)
    return UpstreamImports(len(visited), tuple(sorted(cache_imports)), tuple(sorted(missing)))


def build_groups(rel_paths: Iterable[str], prefix: str = "") -> list[tuple[str, list[str]]]:
    """Group `TruthMines` files into sequential `lake build` batches, one per package or concept.

    Top-level packages are ordered lexicographically and files directly under `TruthMines/`
    come last. Building one package at a time avoids concurrent memory spikes
    across unrelated heavy kernel-reduction packages.
    """
    groups: dict[str, list[str]] = collections.defaultdict(list)
    for rel_path in sorted(set(rel_paths)):
        if (module := module_name(rel_path)) is None:
            continue
        parts = PurePosixPath(rel_path).parts
        if len(parts) == 2:
            group_key = "/"
        elif len(parts) > 3:
            group_key = package_name(rel_path)
        else:
            group_key = parts[1]
        groups[group_key].append(module)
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
            "missing_imports": list(self.upstream.missing),
        }


def _count_decide_kernel(path: Path) -> int:
    if not path.is_file():
        return 0
    return path.read_bytes().count(b"decide +kernel")


def _group_weights(root: Path, graph: dict[str, list[str]], targets: LeanTargets) -> dict[str, int]:
    selected = set(targets.files)
    cached = cached_modules(graph, root=root)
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


def _lpt_makespan(weights: Sequence[int], bin_count: int) -> int:
    if not weights:
        return 0
    count = max(1, min(bin_count, len(weights)))
    loads = [0] * count
    for weight in sorted(weights, reverse=True):
        best = min(range(count), key=lambda idx: (loads[idx], idx))
        loads[best] += weight
    return max(loads)


@dataclasses.dataclass(frozen=True)
class DagSplit:
    """Three-stage intra-package DAG split over the convex uncached build closure."""

    foundation: tuple[str, ...]
    shards: tuple[tuple[str, ...], ...]
    join: tuple[str, ...]
    one_stage_makespan: int
    dag_critical_path: int


def _annotate_build_groups(
    root: Path,
    graph: dict[str, list[str]],
    groups: Sequence[tuple[str, list[str]]],
    already_built: set[str],
    selected: set[str],
) -> list[dict[str, object]]:
    dk_cache: dict[str, bool] = {}

    def has_dk(rel_path: str) -> bool:
        if rel_path not in dk_cache:
            dk_cache[rel_path] = _count_decide_kernel(root / rel_path) > 0
        return dk_cache[rel_path]

    annotated: list[dict[str, object]] = []
    for label, modules in groups:
        group_files = [p for m in modules if (p := module_path(m)) is not None]
        closure = set(group_files) | local_imports(graph, group_files)
        uncached = (closure - already_built) | (closure & selected)
        dk_files = sum(1 for p in uncached if has_dk(p))
        annotated.append(
            {
                "label": label,
                "modules": modules,
                "decide_kernel_files": dk_files,
            }
        )
    return annotated


def plan_dag_split(
    root: Path,
    targets: LeanTargets,
    *,
    max_shards: int = DEFAULT_MAX_SHARDS,
    graph: dict[str, list[str]] | None = None,
) -> DagSplit | None:
    """Plan a 3-stage DAG split (foundation -> parallel shards -> join) when a heavy group bottlenecks 1-stage CI."""
    if max_shards < 2 or targets.smoke_only:
        return None
    groups = targets.build_groups()
    if not groups:
        return None
    if graph is None:
        graph = local_import_graph(root)

    weights = _group_weights(root, graph, targets)
    max_group_weight = max(weights.values(), default=0)
    one_stage_makespan = _lpt_makespan(
        [weights[label] for label, _ in groups],
        min(max_shards, len(groups)),
    )
    if max_group_weight < DAG_SINGLE_GROUP_MIN_WEIGHT or one_stage_makespan < DAG_SINGLE_GROUP_MIN_WEIGHT:
        return None

    selected_truth = {p for p in targets.files if module_name(p) is not None and p in graph}
    if not selected_truth:
        return None
    closure = selected_truth | local_imports(graph, selected_truth)
    cached = cached_modules(graph, root=root)
    u_set = (closure - cached) | (closure & selected_truth)
    # Close upward inside `closure` so cached modules outside `u_set` never depend on `u_set`.
    u_seeds = {m for p in u_set if (m := module_name(p)) is not None}
    u_set |= downstream_files(graph, u_seeds) & closure
    if len(u_set) < 2:
        return None

    nodes = sorted(u_set)
    n = len(nodes)
    idx_of = {path: idx for idx, path in enumerate(nodes)}
    deps_idx: list[list[int]] = [[] for _ in range(n)]
    rdeps_idx: list[list[int]] = [[] for _ in range(n)]
    deps_mask = [0] * n
    undir_mask = [0] * n
    in_degree = [0] * n
    for idx, path in enumerate(nodes):
        seen_deps: set[int] = set()
        for mod in graph.get(path, ()):
            dep_path = module_path(mod)
            if dep_path is not None and dep_path in idx_of:
                dep_idx = idx_of[dep_path]
                if dep_idx != idx and dep_idx not in seen_deps:
                    seen_deps.add(dep_idx)
                    deps_idx[idx].append(dep_idx)
                    rdeps_idx[dep_idx].append(idx)
                    deps_mask[idx] |= 1 << dep_idx
                    undir_mask[idx] |= 1 << dep_idx
                    undir_mask[dep_idx] |= 1 << idx
                    in_degree[idx] += 1

    queue = collections.deque(i for i in range(n) if in_degree[i] == 0)
    topo: list[int] = []
    while queue:
        cur = queue.popleft()
        topo.append(cur)
        for nxt in rdeps_idx[cur]:
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                queue.append(nxt)
    if len(topo) < n:
        return None

    node_w = [1 + DECIDE_KERNEL_WEIGHT * _count_decide_kernel(root / path) for path in nodes]
    anc_mask = [0] * n
    for i in topo:
        mask = 1 << i
        for dep in deps_idx[i]:
            mask |= anc_mask[dep]
        anc_mask[i] = mask

    desc_mask = [0] * n
    for i in reversed(topo):
        mask = 1 << i
        for rdep in rdeps_idx[i]:
            mask |= desc_mask[rdep]
        desc_mask[i] = mask

    def mask_weight(mask: int) -> int:
        total = 0
        m = mask
        while m:
            lsb = m & -m
            total += node_w[lsb.bit_length() - 1]
            m ^= lsb
        return total

    w_anc = [0] * n
    w_desc = [0] * n
    for i in range(n):
        if len(rdeps_idx[i]) >= 2 or len(deps_idx[i]) >= 2:
            w_anc[i] = mask_weight(anc_mask[i])
            w_desc[i] = mask_weight(desc_mask[i])

    all_mask = (1 << n) - 1
    f_candidates = [i for i in range(n) if len(rdeps_idx[i]) >= 2]
    j_candidates = [i for i in range(n) if len(deps_idx[i]) >= 2]

    best_key: tuple[int, int, int, int] | None = None
    best_split: tuple[int, list[list[int]], int, int] | None = None

    for f_ratio in DAG_RATIO_GRID:
        f_mask = 0
        if f_ratio > 0.0:
            for i in f_candidates:
                if w_anc[i] <= f_ratio * w_desc[i]:
                    f_mask |= anc_mask[i]
        rem_mask = all_mask ^ f_mask
        if not rem_mask:
            continue
        w_f = mask_weight(f_mask)

        for j_ratio in DAG_RATIO_GRID:
            j_mask = 0
            if j_ratio > 0.0:
                for i in j_candidates:
                    if not ((rem_mask >> i) & 1):
                        continue
                    if (deps_mask[i] & rem_mask).bit_count() >= 2 and w_desc[i] <= j_ratio * w_anc[i]:
                        j_mask |= desc_mask[i] & rem_mask
            m_mask = rem_mask ^ j_mask
            if not m_mask:
                continue

            comps: list[tuple[int, int, list[int]]] = []
            unvisited = m_mask
            while unvisited:
                lsb = unvisited & -unvisited
                start = lsb.bit_length() - 1
                unvisited ^= lsb
                comp = [start]
                comp_w = node_w[start]
                frontier = undir_mask[start] & unvisited
                while frontier:
                    next_lsb = frontier & -frontier
                    nxt = next_lsb.bit_length() - 1
                    frontier ^= next_lsb
                    if (unvisited >> nxt) & 1:
                        unvisited ^= next_lsb
                        comp.append(nxt)
                        comp_w += node_w[nxt]
                        frontier |= undir_mask[nxt] & unvisited
                comp.sort()
                comps.append((comp_w, comp[0], comp))

            if len(comps) < 2:
                continue

            total_m_weight = sum(cw for cw, _, _ in comps)
            shard_count = min(
                max_shards,
                len(comps),
                max(2, math.ceil(total_m_weight / SHARD_TARGET_WEIGHT)),
            )
            bin_loads = [0] * shard_count
            bin_nodes: list[list[int]] = [[] for _ in range(shard_count)]
            for comp_w, _, comp in sorted(comps, key=lambda item: (-item[0], item[1])):
                best_bin = min(range(shard_count), key=lambda idx: (bin_loads[idx], idx))
                bin_loads[best_bin] += comp_w
                bin_nodes[best_bin].extend(comp)

            crit = w_f + max(bin_loads) + mask_weight(j_mask)
            key = (crit, -len(comps), f_mask.bit_count(), j_mask.bit_count())
            if best_key is None or key < best_key:
                best_key = key
                best_split = (f_mask, bin_nodes, j_mask, crit)

    if best_split is None:
        return None
    f_mask, bin_nodes, j_mask, crit = best_split
    if crit * DAG_MIN_SPEEDUP > one_stage_makespan:
        return None

    foundation = tuple(nodes[i] for i in range(n) if (f_mask >> i) & 1)
    shards = tuple(tuple(nodes[i] for i in sorted(shard)) for shard in bin_nodes)
    join = tuple(nodes[i] for i in range(n) if (j_mask >> i) & 1)

    if any(not shard for shard in shards):
        raise AssertionError("DAG split produced an empty shard")
    seen_all = list(foundation) + [p for shard in shards for p in shard] + list(join)
    if len(seen_all) != len(u_set) or set(seen_all) != u_set:
        raise AssertionError("DAG split is not a disjoint partition of the uncached closure")

    return DagSplit(
        foundation=foundation,
        shards=shards,
        join=join,
        one_stage_makespan=one_stage_makespan,
        dag_critical_path=crit,
    )


def _split_foundation_dk(
    root: Path,
    graph: dict[str, list[str]],
    foundation: Sequence[str],
) -> tuple[list[str], list[str]]:
    """Split foundation into non-`decide +kernel` modules (built first in parallel) and `dk`+dependents."""
    f_set = set(foundation)
    dk_roots = {p for p in foundation if _count_decide_kernel(root / p) > 0}
    if not dk_roots:
        return list(foundation), []
    dk_seeds = {m for p in dk_roots if (m := module_name(p)) is not None}
    f_dk_set = dk_roots | (downstream_files(graph, dk_seeds) & f_set)
    f_clean = sorted(f_set - f_dk_set)
    f_dk = sorted(f_dk_set)
    return f_clean, f_dk


def build_stage_plan(
    root: Path,
    targets: LeanTargets,
    *,
    stage: str,
    shard_index: int | None = None,
    shard_count: int | None = None,
    max_shards: int = DEFAULT_MAX_SHARDS,
) -> dict[str, object]:
    """Build the stage-specific JSON plan for 3-stage DAG execution (`foundation`, `shard`, or `join`)."""
    if stage not in ("foundation", "shard", "join"):
        raise ValueError(f"unknown DAG stage: {stage!r}")
    graph = local_import_graph(root)
    cached = cached_modules(graph, root=root)
    dag = plan_dag_split(root, targets, max_shards=max_shards, graph=graph)
    if dag is None:
        raise ValueError(f"stage {stage!r} requested, but targets do not qualify for 3-stage DAG mode")
    if shard_count is not None and len(dag.shards) != shard_count:
        raise ValueError(
            f"DAG shard_count mismatch for stage {stage!r}: planned {len(dag.shards)}, got {shard_count}"
        )

    if stage == "foundation":
        if not dag.foundation:
            raise ValueError("stage 'foundation' requested, but DAG split has an empty foundation")
        f_clean, f_dk = _split_foundation_dk(root, graph, dag.foundation)
        raw_groups = build_groups(f_clean, "foundation ") + build_groups(f_dk, "foundation (decide+kernel) ")
        annotated = _annotate_build_groups(root, graph, raw_groups, cached, set(dag.foundation))
        upstream = upstream_imports(root, dag.foundation, targets.deleted_modules)
        return {
            "stage": "foundation",
            "dag_mode": True,
            "changed": list(dag.foundation),
            "downstream": [],
            "all_changed": list(targets.changed),
            "extra_invalid": sorted(set(targets.changed) | set(dag.foundation)),
            "deleted_modules": list(targets.deleted_modules),
            "smoke_only": False,
            "build_groups": annotated,
            "restore_modules": [],
            "restore_lake_modules": [],
            "pre_build_cached_modules": [],
            "expected_archives": [],
            "export_modules": list(dag.foundation),
            "run_verify": False,
            "soft_deadline_minutes": 300,
            "upstream_local_files": upstream.local_files,
            "cache_imports": list(upstream.cache_imports),
            "missing_imports": list(upstream.missing),
        }

    if stage == "shard":
        if shard_index is None or not 0 <= shard_index < len(dag.shards):
            raise ValueError(f"shard_index {shard_index} out of range for {len(dag.shards)} DAG shards")
        shard_files = dag.shards[shard_index]
        restore_files = dag.foundation
        pre_build_cached = sorted(local_imports(graph, restore_files) - set(restore_files))
        raw_groups = build_groups(shard_files, f"shard {shard_index} ")
        annotated = _annotate_build_groups(
            root,
            graph,
            raw_groups,
            cached | set(restore_files),
            set(shard_files),
        )
        upstream = upstream_imports(root, shard_files + restore_files, targets.deleted_modules)
        return {
            "stage": "shard",
            "dag_mode": True,
            "changed": list(shard_files),
            "downstream": [],
            "all_changed": list(targets.changed),
            "extra_invalid": sorted(set(targets.changed) | set(restore_files) | set(shard_files)),
            "deleted_modules": list(targets.deleted_modules),
            "smoke_only": False,
            "build_groups": annotated,
            "restore_modules": list(restore_files),
            "restore_lake_modules": [m for p in restore_files if (m := module_name(p)) is not None],
            "pre_build_cached_modules": [m for p in pre_build_cached if (m := module_name(p)) is not None],
            "expected_archives": ["foundation.zip"] if restore_files else [],
            "export_modules": list(shard_files),
            "run_verify": False,
            "soft_deadline_minutes": 300,
            "upstream_local_files": upstream.local_files,
            "cache_imports": list(upstream.cache_imports),
            "missing_imports": list(upstream.missing),
        }

    # stage == "join"
    restore_files = sorted(set(dag.foundation) | {p for shard in dag.shards for p in shard})
    pre_build_cached = sorted(local_imports(graph, restore_files) - set(restore_files))
    changed_set = set(targets.changed)
    downstream_set = set(targets.downstream)
    join_upstream = [p for p in dag.join if p not in changed_set and p not in downstream_set]
    join_changed = [p for p in dag.join if p in changed_set]
    join_downstream = [p for p in dag.join if p in downstream_set]
    raw_groups = (
        build_groups(join_upstream, "join ")
        + build_groups(join_changed)
        + build_groups(join_downstream, DOWNSTREAM_PREFIX)
    )
    annotated = _annotate_build_groups(
        root,
        graph,
        raw_groups,
        cached | set(restore_files),
        set(dag.join),
    )
    expected_archives = (["foundation.zip"] if dag.foundation else []) + [
        f"shard-{idx}.zip" for idx in range(len(dag.shards))
    ]
    return {
        "stage": "join",
        "dag_mode": True,
        "changed": list(targets.changed),
        "downstream": list(targets.downstream),
        "all_changed": list(targets.changed),
        "extra_invalid": sorted(changed_set | downstream_set | set(restore_files) | set(dag.join)),
        "deleted_modules": list(targets.deleted_modules),
        "smoke_only": targets.smoke_only,
        "build_groups": annotated,
        "restore_modules": restore_files,
        "restore_lake_modules": [m for p in restore_files if (m := module_name(p)) is not None],
        "pre_build_cached_modules": [m for p in pre_build_cached if (m := module_name(p)) is not None],
        "expected_archives": expected_archives,
        "export_modules": [],
        "run_verify": True,
        "soft_deadline_minutes": 330,
        "upstream_local_files": targets.upstream.local_files,
        "cache_imports": list(targets.upstream.cache_imports),
        "missing_imports": list(targets.upstream.missing),
    }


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

    empty_upstream = UpstreamImports(0, (), ())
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
    changed_paths, deleted_paths = set(changed_paths), set(deleted_paths)
    pins_changed = any(p.startswith("landmarks/") for p in changed_paths | deleted_paths)
    changed = sorted({p for p in changed_paths if is_verifiable_lean(p) and (root / p).is_file()})
    deleted_modules = sorted({m for p in deleted_paths if (m := module_name(p)) is not None})
    smoke_only = not changed and not pins_changed and lean_config_changed and (root / SMOKE_FILE).is_file()
    downstream: list[str] = []
    if smoke_only:
        changed = [SMOKE_FILE]
    else:
        changed_modules = {m for p in changed if (m := module_name(p)) is not None}
        seeds = changed_modules | set(deleted_modules)
        if seeds or pins_changed:
            graph = local_import_graph(root)
            affected = downstream_files(graph, seeds) | set(changed)
            # A private proof edit must still audit the declaration and gateway.
            # Do not propagate synthetic changes through the public interface.
            partners = {p for f in affected for p in audit_pair(f)}
            if pins_changed:
                # The old pin may have supplied the last reference to a claim.
                partners.update(p for f in graph if f.endswith("/Statement.lean") for p in audit_pair(f))
            missing = partners - graph.keys()
            if missing:
                raise ValueError(f"Incomplete concept, missing {sorted(missing)}")
            downstream = sorted((affected | partners) - set(changed))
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
        f"Upstream closure: {up.local_files} local file(s), {len(up.cache_imports)} Mathlib cache import(s)",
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


def format_stage_summary(plan: dict[str, object]) -> str:
    groups = plan["build_groups"]
    assert isinstance(groups, list)
    lines = [
        f"DAG stage={plan['stage']}: {len(plan['changed'])} changed, {len(plan['downstream'])} downstream, "  # type: ignore[arg-type]
        f"restore={len(plan['restore_modules'])}, export={len(plan['export_modules'])}, run_verify={plan['run_verify']}",  # type: ignore[arg-type]
        f"Upstream closure: {plan['upstream_local_files']} local file(s), {len(plan['cache_imports'])} Mathlib cache import(s)",  # type: ignore[arg-type]
        f"Build groups: {len(groups)}",
    ]
    for idx, group in enumerate(groups, start=1):
        assert isinstance(group, dict)
        modules = group["modules"]
        assert isinstance(modules, list)
        lines.append(
            f"  [{idx}/{len(groups)}] {group['label']} ({len(modules)} module(s), "
            f"dk={group.get('decide_kernel_files', 0)})"
        )
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Select the Lean files that CI builds and verifies for a git diff.")
    parser.add_argument("--base", required=True, help="Base commit; the diff runs from it to HEAD.")
    parser.add_argument("--pr-head", help="Optional PR head commit (defaults to HEAD) recorded in the concept audit digest.")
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
    parser.add_argument(
        "--stage",
        choices=("foundation", "shard", "join"),
        help="3-stage DAG execution stage (foundation, shard, or join).",
    )
    parser.add_argument("--shard-index", type=int, help="0-based shard index to select (requires --shard-count).")
    parser.add_argument("--shard-count", type=int, help="Total number of shards.")
    args = parser.parse_args(argv)

    if args.max_shards < 1:
        parser.error("--max-shards must be >= 1.")
    if args.stage == "shard":
        if args.shard_index is None or args.shard_count is None:
            parser.error("--stage shard requires both --shard-index and --shard-count.")
    elif args.stage in ("foundation", "join"):
        if args.shard_index is not None:
            parser.error(f"--stage {args.stage} does not accept --shard-index.")
        if args.shard_count is not None and args.shard_count < 1:
            parser.error("--shard-count must be >= 1.")
    else:
        if (args.shard_index is None) != (args.shard_count is None):
            parser.error("--shard-index and --shard-count must be provided together.")
    if args.shard_index is not None and (args.shard_count is None or args.shard_count < 1 or not 0 <= args.shard_index < args.shard_count):
        parser.error("--shard-index must satisfy 0 <= shard_index < shard_count.")

    targets = select_targets(
        args.root,
        git_diff_paths(args.root, args.base, "ACMR"),
        git_diff_paths(args.root, args.base, "D"),
        lean_config_changed=args.lean_config_changed,
    )
    full_missing = targets.upstream.missing

    if args.stage is not None:
        try:
            plan = build_stage_plan(
                args.root,
                targets,
                stage=args.stage,
                shard_index=args.shard_index,
                shard_count=args.shard_count,
                max_shards=args.max_shards,
            )
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 1
        print(format_stage_summary(plan), flush=True)
        if args.plan_out is not None:
            args.plan_out.write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
        if args.github_output is not None:
            with args.github_output.open("a", encoding="utf-8") as fh:
                fh.write("has_targets=true\n")
                fh.write(f"run_verify={str(bool(plan['run_verify'])).lower()}\n")
                fh.write(f"changed_count={len(plan['changed'])}\n")  # type: ignore[arg-type]
                fh.write(f"downstream_count={len(plan['downstream'])}\n")  # type: ignore[arg-type]
        if full_missing:
            print(
                "ERROR: selected Lean files import local modules that have no file:\n"
                + "\n".join(f"  {line}" for line in full_missing),
                file=sys.stderr,
            )
            return 1
        return 0

    planned_shards: int | None = None
    dag_mode = False
    has_foundation = False
    plan_json: dict[str, object]
    if args.shard_index is not None:
        print(f"Shard {args.shard_index + 1}/{args.shard_count}", flush=True)
        targets = select_shard(args.root, targets, args.shard_index, args.shard_count)
        graph = local_import_graph(args.root)
        cached = cached_modules(graph, root=args.root)
        plan_json = targets.to_json()
        plan_json["build_groups"] = _annotate_build_groups(
            args.root,
            graph,
            targets.build_groups(),
            cached,
            set(targets.files),
        )
        plan_json["soft_deadline_minutes"] = 330
    else:
        dag = plan_dag_split(args.root, targets, max_shards=args.max_shards)
        if dag is not None:
            dag_mode = True
            has_foundation = bool(dag.foundation)
            planned_shards = len(dag.shards)
            speedup = dag.one_stage_makespan / max(1, dag.dag_critical_path)
            print(
                f"3-stage DAG mode enabled: foundation={len(dag.foundation)}, "
                f"shards={len(dag.shards)} ({sum(len(s) for s in dag.shards)} modules), "
                f"join={len(dag.join)} (estimated speedup {speedup:.2f}x)",
                flush=True,
            )
        else:
            planned_shards = plan_shard_count(args.root, targets, max_shards=args.max_shards)
        plan_json = targets.to_json()

    print(format_summary(targets), flush=True)
    if args.plan_out is not None:
        args.plan_out.write_text(json.dumps(plan_json, indent=2) + "\n", encoding="utf-8")
    if args.github_output is not None:
        with args.github_output.open("a", encoding="utf-8") as fh:
            fh.write(f"has_targets={str(bool(targets.files)).lower()}\n")
            fh.write(f"changed_count={len(targets.changed)}\n")
            fh.write(f"downstream_count={len(targets.downstream)}\n")
            if args.shard_index is not None:
                fh.write("run_verify=true\n")
            if planned_shards is not None:
                digest = "none"
                if any(concept_role(p) for p in targets.files):
                    def revision(ref: str) -> str:
                        return subprocess.check_output(["git", "rev-parse", "--verify", ref],
                                                       cwd=args.root, text=True).strip()
                    refs = {
                        "base": revision(args.base),
                        "head": revision("HEAD"),
                        "pr_head": revision(args.pr_head) if args.pr_head else revision("HEAD"),
                        "tree": revision("HEAD^{tree}"),
                    }
                    digest = audit_digest(targets.files, pinned_claims(args.root), refs)
                fh.write(f"concept_audit={digest}\n")
                fh.write(f"dag_mode={str(dag_mode).lower()}\n")
                fh.write(f"has_foundation={str(has_foundation).lower()}\n")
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
