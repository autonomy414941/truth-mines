#!/usr/bin/env python3
"""Stage bounded Lake module bundles for main and restore only unchanged imports."""

from __future__ import annotations

import argparse
from collections.abc import Iterable, Sequence
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import sys
import tempfile
from zipfile import BadZipFile, ZIP_DEFLATED, ZipFile, ZipInfo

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
BUNDLE_MANIFEST = "bundle-manifest.json"
BUNDLE_VERSION = 1
HEAVY_PACKAGE_INTERNAL_THRESHOLD = targets.HEAVY_PACKAGE_INTERNAL_THRESHOLD

package_name = targets.package_name
imports = targets.local_imports
shared_modules = targets.shared_modules


def heavy_package_internal_modules(
    graph: dict[str, list[str]],
    *,
    root: Path | None = None,
    shared: set[str] | None = None,
    threshold: int | None = None,
) -> set[str]:
    """Find internal dependencies of heavy shared-importing packages."""
    limit = HEAVY_PACKAGE_INTERNAL_THRESHOLD if threshold is None else threshold
    return targets.heavy_package_internal_modules(graph, root=root, shared=shared, threshold=limit)


def cached_modules(
    graph: dict[str, list[str]],
    *,
    root: Path | None = None,
    threshold: int | None = None,
) -> set[str]:
    """Find all local modules cached on main (cross-package shared + heavy-package internals)."""
    limit = HEAVY_PACKAGE_INTERNAL_THRESHOLD if threshold is None else threshold
    return targets.cached_modules(graph, root=root, threshold=limit)


def cache_prefix(root: Path, platform: str) -> str:
    digest = hashlib.sha256()
    for name in CONFIG:
        path = root / name
        if path.is_file():
            digest.update(name.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return f"lean-build-v1-{platform}-{digest.hexdigest()}-"


def cache_key(root: Path, platform: str, graph: dict[str, list[str]]) -> tuple[str, str]:
    prefix = cache_prefix(root, platform)
    cached = cached_modules(graph, root=root)
    sources = {p: digest for p, digest in fingerprints(root, graph).items() if p in cached}
    digest = hashlib.sha256(json.dumps(sources, sort_keys=True).encode()).hexdigest()
    return prefix, prefix + digest


def warm_plan(root: Path, graph: dict[str, list[str]]) -> targets.LeanTargets:
    files = tuple(sorted(cached_modules(graph, root=root)))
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
    cached = cached_modules(graph, root=root)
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


def export_bundle(root: Path, out_zip: Path, modules: Sequence[str]) -> int:
    """Export compiled Lake outputs for `modules` into a single run-local ZIP bundle (fail-closed)."""
    if not modules:
        raise RuntimeError("export-bundle requires at least one module")
    ordered = sorted(modules)
    if len(set(ordered)) != len(ordered):
        raise RuntimeError("export-bundle received duplicate module paths")

    sources: dict[str, str] = {}
    for src in ordered:
        if targets.module_name(src) is None:
            raise RuntimeError(f"export-bundle received non-TruthMines module path: {src}")
        src_path = root / src
        if src_path.is_symlink() or not src_path.is_file():
            raise RuntimeError(f"export-bundle source file missing or symlink: {src}")
        sources[src] = hashlib.sha256(src_path.read_bytes()).hexdigest()

    build = root / BUILD
    collected: list[Path] = []
    missing_required: list[str] = []
    expanded = 0
    for src in ordered:
        paths = artifacts(src)
        for req in paths[:4]:
            full = build / req
            if full.is_symlink() or not full.is_file():
                missing_required.append(req.as_posix())
        if missing_required:
            continue
        for rel in paths:
            full = build / rel
            if full.is_symlink():
                raise RuntimeError(f"export-bundle refusing symlink artifact: {rel.as_posix()}")
            if full.is_file():
                collected.append(rel)
                expanded += full.stat().st_size

    if missing_required:
        preview = ", ".join(missing_required[:10])
        suffix = f" (+{len(missing_required) - 10} more)" if len(missing_required) > 10 else ""
        raise RuntimeError(f"export-bundle missing required Lake outputs: {preview}{suffix}")

    out_zip.parent.mkdir(parents=True, exist_ok=True)
    if shutil.disk_usage(out_zip.parent).free < RESERVE:
        raise RuntimeError(f"export-bundle insufficient free disk space under {out_zip.parent}")

    manifest_payload = json.dumps({"version": BUNDLE_VERSION, "modules": sources}, sort_keys=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".bundle_", suffix=".zip", dir=out_zip.parent)
    tmp_path = Path(tmp_name)
    try:
        # Close raw fd before ZipFile opens the path.
        import os

        os.close(fd)
        with ZipFile(tmp_path, "w", ZIP_DEFLATED, compresslevel=1) as archive:
            archive.writestr(BUNDLE_MANIFEST, manifest_payload)
            for rel in collected:
                archive.write(build / rel, rel.as_posix())
        compressed = tmp_path.stat().st_size
        tmp_path.replace(out_zip)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise

    print(
        f"Exported {len(ordered)} modules to {out_zip.name} ({compressed} compressed bytes, {expanded} expanded bytes)",
        file=sys.stderr,
    )
    return len(ordered)


def import_bundle(
    root: Path,
    in_dir: Path,
    expected_modules: Sequence[str],
    expected_archives: Sequence[str],
) -> int:
    """Import run-local DAG ZIP bundles strictly under allowlist, deleting each archive after extraction."""
    if not expected_archives and not expected_modules:
        return 0
    if bool(expected_archives) != bool(expected_modules):
        raise RuntimeError(
            f"import-bundle inconsistent plan: {len(expected_modules)} expected module(s) vs "
            f"{len(expected_archives)} expected archive(s)"
        )

    expected_mod_list = list(expected_modules)
    expected_set = set(expected_mod_list)
    if len(expected_set) != len(expected_mod_list):
        raise RuntimeError("import-bundle received duplicate expected_modules")
    for src in expected_set:
        if targets.module_name(src) is None:
            raise RuntimeError(f"import-bundle received invalid expected module: {src}")

    expected_arc_list = list(expected_archives)
    expected_arc_set = set(expected_arc_list)
    if len(expected_arc_set) != len(expected_arc_list):
        raise RuntimeError("import-bundle received duplicate expected_archives")
    for name in expected_arc_set:
        if "/" in name or "\\" in name or name in ("", ".", "..") or PurePosixPath(name).name != name:
            raise RuntimeError(f"import-bundle invalid archive name: {name!r}")

    if not in_dir.is_dir():
        raise RuntimeError(f"import-bundle directory does not exist: {in_dir}")
    entries = list(in_dir.iterdir())
    actual_names: set[str] = set()
    for entry in entries:
        if entry.is_symlink() or not entry.is_file():
            raise RuntimeError(f"import-bundle unexpected non-file entry in {in_dir}: {entry.name}")
        actual_names.add(entry.name)
    if actual_names != expected_arc_set:
        missing = sorted(expected_arc_set - actual_names)
        extra = sorted(actual_names - expected_arc_set)
        raise RuntimeError(f"import-bundle archive set mismatch (missing={missing}, extra={extra})")

    current_fingerprints: dict[str, str] = {}
    for src in sorted(expected_set):
        src_path = root / src
        if src_path.is_symlink() or not src_path.is_file():
            raise RuntimeError(f"import-bundle expected source missing on disk: {src}")
        current_fingerprints[src] = hashlib.sha256(src_path.read_bytes()).hexdigest()

    build_root = (root / BUILD).resolve()
    build_root.mkdir(parents=True, exist_ok=True)
    imported_modules: set[str] = set()
    total_expanded = 0

    for archive_name in sorted(expected_arc_set):
        archive_path = in_dir / archive_name
        try:
            with ZipFile(archive_path, "r") as archive:
                infos = archive.infolist()
                manifest_infos = [info for info in infos if info.filename == BUNDLE_MANIFEST]
                if len(manifest_infos) != 1:
                    raise RuntimeError(f"{archive_name}: missing or duplicate {BUNDLE_MANIFEST}")
                try:
                    manifest = json.loads(archive.read(manifest_infos[0]).decode("utf-8"))
                except (UnicodeDecodeError, ValueError) as exc:
                    raise RuntimeError(f"{archive_name}: invalid {BUNDLE_MANIFEST}: {exc}") from exc
                if not isinstance(manifest, dict) or manifest.get("version") != BUNDLE_VERSION:
                    raise RuntimeError(f"{archive_name}: unsupported bundle manifest version")
                manifest_modules = manifest.get("modules")
                if not isinstance(manifest_modules, dict) or not manifest_modules:
                    raise RuntimeError(f"{archive_name}: bundle manifest has no modules")

                for src, digest in manifest_modules.items():
                    if not isinstance(src, str) or not isinstance(digest, str):
                        raise RuntimeError(f"{archive_name}: malformed manifest entry")
                    if src not in expected_set:
                        raise RuntimeError(f"{archive_name}: unexpected module {src!r} outside allowlist")
                    if src in imported_modules:
                        raise RuntimeError(f"{archive_name}: duplicate module {src!r} across bundles")
                    if digest != current_fingerprints[src]:
                        raise RuntimeError(f"{archive_name}: source SHA-256 mismatch for {src!r}")

                allowed_paths = {p.as_posix() for src in manifest_modules for p in artifacts(src)}
                required_paths = {p.as_posix() for src in manifest_modules for p in artifacts(src)[:4]}

                validated_infos: list[ZipInfo] = []
                validated_names: set[str] = set()
                for info in infos:
                    name = info.filename
                    if name == BUNDLE_MANIFEST:
                        continue
                    if info.is_dir():
                        raise RuntimeError(f"{archive_name}: unexpected directory member {name!r}")
                    mode = (info.external_attr >> 16) & 0o170000
                    if mode == 0o120000 or (mode != 0 and mode != 0o100000):
                        raise RuntimeError(f"{archive_name}: refusing non-regular zip member {name!r} (mode={oct(mode)})")
                    if "\\" in name or name.startswith("/") or name.endswith(".hash"):
                        raise RuntimeError(f"{archive_name}: disallowed member path {name!r}")
                    parts = PurePosixPath(name).parts
                    if ".." in parts or "." in parts:
                        raise RuntimeError(f"{archive_name}: path traversal member {name!r}")
                    if name not in allowed_paths:
                        raise RuntimeError(f"{archive_name}: member {name!r} is not in allowlist")
                    if name in validated_names:
                        raise RuntimeError(f"{archive_name}: duplicate zip member {name!r}")
                    validated_names.add(name)
                    validated_infos.append(info)

                missing_req = sorted(required_paths - validated_names)
                if missing_req:
                    raise RuntimeError(
                        f"{archive_name}: missing required Lake outputs: {', '.join(missing_req[:10])}"
                    )

                expanded = sum(info.file_size for info in validated_infos)
                if shutil.disk_usage(root).free - expanded < RESERVE:
                    raise RuntimeError(
                        f"{archive_name}: insufficient disk space to expand {expanded} bytes with reserve {RESERVE}"
                    )

                for info in validated_infos:
                    dest = root / BUILD / info.filename
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    resolved_parent = dest.parent.resolve()
                    if not resolved_parent.is_relative_to(build_root) or dest.is_symlink():
                        raise RuntimeError(f"{archive_name}: refusing unsafe destination {info.filename!r}")
                    with archive.open(info, "r") as src_fh, dest.open("wb") as dst_fh:
                        shutil.copyfileobj(src_fh, dst_fh)
        except BadZipFile as exc:
            raise RuntimeError(f"{archive_name}: corrupt ZIP archive: {exc}") from exc

        archive_path.unlink()
        imported_modules.update(manifest_modules)
        total_expanded += expanded

    if imported_modules != expected_set:
        missing_mods = sorted(expected_set - imported_modules)
        raise RuntimeError(f"import-bundle missing expected modules after extraction: {missing_mods[:10]}")

    print(
        f"Imported {len(imported_modules)} modules from {len(expected_arc_set)} bundle(s) ({total_expanded} expanded bytes)"
    )
    return len(imported_modules)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "command",
        choices=("key", "plan", "restore", "stage", "export-bundle", "import-bundle"),
    )
    parser.add_argument("--platform")
    parser.add_argument("--warm", action="store_true")
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--in", dest="in_dir", type=Path)
    args = parser.parse_args()
    root = Path(".")
    cache = Path(".lake/lean-cache")
    if args.command == "export-bundle":
        if args.plan is None or args.out is None:
            parser.error("export-bundle requires --plan and --out")
        plan = json.loads(args.plan.read_text(encoding="utf-8"))
        try:
            export_bundle(root, args.out, plan.get("export_modules", []))
        except (RuntimeError, ValueError, OSError) as exc:
            sys.exit(f"ERROR: {exc}")
        return
    if args.command == "import-bundle":
        if args.plan is None or args.in_dir is None:
            parser.error("import-bundle requires --plan and --in")
        plan = json.loads(args.plan.read_text(encoding="utf-8"))
        try:
            import_bundle(
                root,
                args.in_dir,
                plan.get("restore_modules", []),
                plan.get("expected_archives", []),
            )
        except (RuntimeError, ValueError, OSError) as exc:
            sys.exit(f"ERROR: {exc}")
        return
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
            selected = plan["changed"] + plan["downstream"] + plan.get("restore_modules", [])
            extra_invalid = (
                set(plan.get("all_changed", ()))
                | set(plan.get("extra_invalid", ()))
                | set(plan.get("restore_modules", ()))
            )
            restore(
                root,
                cache,
                graph,
                selected,
                args.warm,
                extra_invalid=extra_invalid,
            )
        finally:
            shutil.rmtree(cache)


if __name__ == "__main__":
    main()
