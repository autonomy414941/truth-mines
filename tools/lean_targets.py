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
`TruthMines/Frontier.lean` alone as a smoke target.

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
FRONTIER_FILE = "TruthMines/Frontier.lean"
SMOKE_CACHE_IMPORT = "Mathlib.Init"
SIX_VS_SEVEN_ROOT = "SixVsSeven"
DOWNSTREAM_PREFIX = "downstream "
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

    `TruthMines/Frontier.lean` comes first and files directly under `TruthMines/`
    come last. Building one package at a time avoids concurrent memory spikes
    across unrelated heavy kernel-reduction packages.
    """
    groups: dict[str, list[str]] = collections.defaultdict(list)
    for rel_path in sorted(set(rel_paths)):
        if (module := module_name(rel_path)) is None:
            continue
        parts = PurePosixPath(rel_path).parts
        groups["" if rel_path == FRONTIER_FILE else ("/" if len(parts) == 2 else parts[1])].append(module)
    ordered = [("TruthMines.Frontier", groups.pop(""))] if "" in groups else []
    root_modules = groups.pop("/", [])
    ordered += [(f"TruthMines/{package}", groups[package]) for package in sorted(groups)]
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
            "deleted_modules": list(self.deleted_modules),
            "smoke_only": self.smoke_only,
            "build_groups": [{"label": label, "modules": modules} for label, modules in self.build_groups()],
            "upstream_local_files": self.upstream.local_files,
            "cache_imports": list(self.upstream.cache_imports),
            "needs_six_vs_seven": self.upstream.needs_six_vs_seven,
            "missing_imports": list(self.upstream.missing),
        }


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
    smoke_only = not changed and lean_config_changed and (root / FRONTIER_FILE).is_file()
    downstream: list[str] = []
    if smoke_only:
        changed = [FRONTIER_FILE]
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
    args = parser.parse_args(argv)

    targets = select_targets(
        args.root,
        git_diff_paths(args.root, args.base, "ACMR"),
        git_diff_paths(args.root, args.base, "D"),
        lean_config_changed=args.lean_config_changed,
    )
    print(format_summary(targets), flush=True)
    if args.plan_out is not None:
        args.plan_out.write_text(json.dumps(targets.to_json(), indent=2) + "\n", encoding="utf-8")
    if args.github_output is not None:
        with args.github_output.open("a", encoding="utf-8") as fh:
            fh.write(f"has_targets={str(bool(targets.files)).lower()}\n")
            fh.write(f"changed_count={len(targets.changed)}\n")
            fh.write(f"downstream_count={len(targets.downstream)}\n")
    if targets.upstream.missing:
        print(
            "ERROR: selected Lean files import local modules that have no file:\n"
            + "\n".join(f"  {line}" for line in targets.upstream.missing),
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
