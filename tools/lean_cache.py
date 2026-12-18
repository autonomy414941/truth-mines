#!/usr/bin/env python3
"""Stage bounded Lake module bundles for main and restore only unchanged imports."""

from __future__ import annotations

import argparse
from collections.abc import Iterable
import hashlib
import json
from pathlib import Path
import shutil
import sys
from zipfile import BadZipFile, ZIP_DEFLATED, ZipFile

if __package__:
    from . import lean_targets as targets
else:
    import lean_targets as targets

GIB = 1 << 30
MAX_ARCHIVE = 2 * GIB
MAX_EXPANDED = 8 * GIB
RESERVE = 2 * GIB
CONFIG = ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json")
BUILD = Path(".lake/build")
HEAVY_PACKAGE_INTERNAL_THRESHOLD = targets.HEAVY_PACKAGE_INTERNAL_THRESHOLD

package_name = targets.package_name
imports = targets.local_imports
shared_modules = targets.shared_modules


def heavy_package_internal_modules(
    graph: dict[str, list[str]],
    *,
    shared: set[str] | None = None,
    threshold: int | None = None,
) -> set[str]:
    """Find internal dependencies of heavy shared-importing packages."""
    limit = HEAVY_PACKAGE_INTERNAL_THRESHOLD if threshold is None else threshold
    return targets.heavy_package_internal_modules(graph, shared=shared, threshold=limit)


def cached_modules(graph: dict[str, list[str]], *, threshold: int | None = None) -> set[str]:
    """Find all local modules cached on main (cross-package shared + heavy-package internals)."""
    limit = HEAVY_PACKAGE_INTERNAL_THRESHOLD if threshold is None else threshold
    return targets.cached_modules(graph, threshold=limit)


def cache_prefix(root: Path, platform: str) -> str:
    digest = hashlib.sha256()
    for name in CONFIG:
        path = root / name
        if path.is_file():
            digest.update(name.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return f"lean-build-v1-{platform}-{digest.hexdigest()}-"


def cache_key(root: Path, platform: str, graph: dict[str, list[str]]) -> tuple[str, str]:
    prefix = cache_prefix(root, platform)
    cached = cached_modules(graph)
    sources = {p: digest for p, digest in fingerprints(root, graph).items() if p in cached}
    digest = hashlib.sha256(json.dumps(sources, sort_keys=True).encode()).hexdigest()
    return prefix, prefix + digest


def warm_plan(root: Path, graph: dict[str, list[str]]) -> targets.LeanTargets:
    files = tuple(sorted(cached_modules(graph)))
    upstream = targets.upstream_imports(root, files)
    if upstream.missing:
        raise ValueError("\n".join(upstream.missing))
    return targets.LeanTargets(files, (), (), False, upstream)


def artifacts(source: str) -> list[Path]:
    stem = Path(source).with_suffix("")
    lib = Path("lib/lean") / stem
    ir = Path("ir") / stem
    # Lake checks for the C output even for a plain Lean module target.
    return [
        Path(f"{lib}.olean"), Path(f"{lib}.ilean"), Path(f"{lib}.trace"), Path(f"{ir}.c"),
        Path(f"{lib}.olean.server"), Path(f"{lib}.olean.private"), Path(f"{lib}.ir.sig"),
        Path(f"{lib}.ir"), Path(f"{ir}.bc"),
    ]


def fingerprints(root: Path, graph: dict[str, list[str]]) -> dict[str, str]:
    return {path: hashlib.sha256((root / path).read_bytes()).hexdigest() for path in graph}


def stage(root: Path, cache: Path, graph: dict[str, list[str]]) -> int:
    cache.mkdir(parents=True, exist_ok=False)
    sources = fingerprints(root, graph)
    shared = shared_modules(graph)
    cached = cached_modules(graph)
    # Keep high fan-out cross-package shared modules first, then heavy-package internals.
    counts = dict.fromkeys(cached, 0)
    for deps in graph.values():
        for mod in deps:
            path = targets.module_path(mod)
            if path in counts:
                counts[path] += 1
    build = root / BUILD
    total = expanded = saved = 0
    for source in sorted(counts, key=lambda p: (0 if p in shared else 1, -counts[p], p)):
        if not counts[source]:
            break
        paths = artifacts(source)
        if not all((build / p).is_file() for p in paths[:4]):
            continue
        files = [p for p in paths if (build / p).is_file()]
        size = sum((build / p).stat().st_size for p in files)
        if expanded + size > MAX_EXPANDED:
            continue
        # Allow for both the bundle and the outer actions/cache archive.
        if shutil.disk_usage(cache).free < RESERVE + total + 2 * size:
            continue
        bundle = cache / (source + ".zip")
        bundle.parent.mkdir(parents=True, exist_ok=True)
        with ZipFile(bundle, "w", ZIP_DEFLATED, compresslevel=1) as archive:
            for path in files:
                archive.write(build / path, path.as_posix())
        compressed = bundle.stat().st_size
        if total + compressed > MAX_ARCHIVE:
            bundle.unlink()
            continue
        total += compressed
        expanded += size
        saved += 1
    (cache / "sources.json").write_text(json.dumps(sources), encoding="utf-8")
    print(f"Staged {saved} modules ({total} compressed bytes, {expanded} expanded bytes)", file=sys.stderr)
    return saved


def restore(
    root: Path,
    cache: Path,
    graph: dict[str, list[str]],
    selected: list[str],
    warm: bool,
    extra_invalid: Iterable[str] = (),
) -> int:
    manifest = cache / "sources.json"
    if not manifest.is_file():
        return 0
    try:
        previous = json.loads(manifest.read_text(encoding="utf-8"))
    except (ValueError, OSError):
        return 0
    if not isinstance(previous, dict):
        return 0
    current = fingerprints(root, graph)
    invalid = {p for p in previous.keys() | current.keys() if previous.get(p) != current.get(p)}
    if not warm:
        invalid.update(selected)
        invalid.update(extra_invalid)
    # The latest main snapshot may be older or newer than the diff base.
    seeds = {mod for p in invalid if (mod := targets.module_name(p)) is not None}
    invalid.update(targets.downstream_files(graph, seeds))
    candidates = (set(selected) if warm else imports(graph, selected)) - invalid
    budget = min(MAX_EXPANDED, shutil.disk_usage(root).free - RESERVE)
    restored = 0
    for source in sorted(candidates):
        bundle = cache / (source + ".zip")
        if not bundle.is_file():
            continue
        try:
            with ZipFile(bundle) as archive:
                allowed = [p.as_posix() for p in artifacts(source)]
                names = archive.namelist()
                if not set(allowed[:4]) <= set(names) <= set(allowed):
                    continue
                size = sum(info.file_size for info in archive.infolist())
                if size > budget:
                    continue
                archive.extractall(root / BUILD)
                budget -= size
                restored += 1
        except BadZipFile:
            # Never leave a partial module alongside a valid trace.
            for path in artifacts(source):
                (root / BUILD / path).unlink(missing_ok=True)
    print(f"Restored {restored} of {len(candidates)} eligible modules")
    return restored


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("key", "plan", "restore", "stage"))
    parser.add_argument("--platform")
    parser.add_argument("--warm", action="store_true")
    args = parser.parse_args()
    root = Path(".")
    cache = Path(".lake/lean-cache")
    if args.command == "restore" and not cache.exists():
        return
    graph = targets.local_import_graph(root)
    if args.command == "key":
        if not args.platform:
            parser.error("key requires --platform")
        prefix, key = cache_key(root, args.platform, graph)
        print(f"prefix={prefix}\nkey={key}")
        print(f"space={str(shutil.disk_usage(root).free >= 2 * MAX_ARCHIVE + RESERVE).lower()}")
        return
    if args.command == "stage":
        print(f"ready={str(stage(root, cache, graph) > 0).lower()}")
    elif args.command == "plan":
        print(json.dumps(warm_plan(root, graph).to_json()))
    else:
        try:
            plan = json.load(sys.stdin)
            restore(
                root,
                cache,
                graph,
                plan["changed"] + plan["downstream"],
                args.warm,
                extra_invalid=plan.get("all_changed", ()),
            )
        finally:
            shutil.rmtree(cache)


if __name__ == "__main__":
    main()
