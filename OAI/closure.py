#!/usr/bin/env python3
"""Measure and compare solution imports against the pinned openai/math release."""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from lean_targets import header_imports  # noqa: E402

REVISION = "0a7d702ba75db81ba09de7600adeefcd637588c1"
ROOTS = {
    "abc": ("ABC.Main", "ABC.Effective.Main"),
    "erh": ("ExtendedRiemannHypothesis.Main", "ExtendedRiemannHypothesis.FormalConjectures"),
    "hoffman": ("Transcendence.MixedTate.HoffmanBasis",),
    "vojta": ("Vojta.Main",),
}


def source(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def walk(base: Path, entry_points: tuple[str, ...]) -> set[str]:
    """Follow all OAI imports, including private and public meta imports."""
    pending = ["OAI.NumberTheory." + entry for entry in entry_points]
    seen = set()
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        for dep in header_imports(base / source(mod)):
            if dep.startswith("OAI."):
                pending.append(dep)
            elif dep.split(".")[0] not in {"Mathlib", "Lean", "Init", "Std"}:
                raise ValueError(f"{mod} has an unexpected dependency {dep}")
    return seen


def check_release(checkout: Path) -> Path:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", "-C", str(checkout), *args], text=True).strip()

    if git("rev-parse", "HEAD") != REVISION:
        raise ValueError(f"expected openai/math revision {REVISION}")
    if git("status", "--porcelain", "--untracked-files=all", "--", "lean/OAI", "lean/LICENSE"):
        raise ValueError("the upstream source or license has local changes")
    return checkout / "lean"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="pinned openai/math Git checkout")
    parser.add_argument("--target", choices=[*ROOTS, "shared"], default="shared")
    parser.add_argument("--list", choices=["modules", "files", "hashes"])
    parser.add_argument("--compare", action="store_true", help="check the in-tree port and list edits")
    opts = parser.parse_args()
    base = check_release(opts.checkout)
    if opts.target == "shared":
        selected = set.intersection(*(walk(base, roots) for roots in ROOTS.values()))
    else:
        selected = walk(base, ROOTS[opts.target])
    if opts.compare:
        if (base / "LICENSE").read_bytes() != (ROOT / "OAI/LICENSE").read_bytes():
            raise ValueError("the license differs from upstream")
        if opts.target in ROOTS and walk(ROOT, ROOTS[opts.target]) != selected:
            raise ValueError("the OAI module closure differs from upstream")
    nlines = 0
    digest = hashlib.sha256()
    for mod in sorted(selected):
        path = source(mod)
        raw = (base / path).read_bytes()
        nlines += len(raw.splitlines())
        entry = f"{hashlib.sha256(raw).hexdigest()}  {path}"
        digest.update((entry + "\n").encode())
        if opts.list:
            print({"modules": mod, "files": path, "hashes": entry}[opts.list])
        if opts.compare:
            local = (ROOT / path).read_bytes()
            if raw != local:
                if b"Modified for Truth Mines" not in local:
                    raise ValueError(f"missing change notice in {path}")
                print(f"modified {path}", file=sys.stderr)
    print(f"{opts.target}  {len(selected)} modules  {nlines} source lines  "
          f"upstream manifest SHA256 {digest.hexdigest()}", file=sys.stderr)


if __name__ == "__main__":
    main()
