#!/usr/bin/env python3
"""Run the percolation enumerator, save stdout, and verify it against certificate.txt."""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys


def main(argv: list[str] | None = None) -> int:
    args_list = list(sys.argv[1:] if argv is None else argv)
    if "--" not in args_list:
        sys.stderr.write("usage: replay_and_check.py [options] -- <enumerator_cmd...>\n")
        return 2
    sep = args_list.index("--")
    opt_args = args_list[:sep]
    enum_cmd = args_list[sep + 1 :]
    if not enum_cmd:
        sys.stderr.write("error: enumerator command after '--' must be non-empty\n")
        return 2

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--match-certificate", type=Path, required=True)
    parser.add_argument("--target-ppm", type=int, required=True)
    parser.add_argument("--expected-orbits", type=int, required=True)
    parser.add_argument("--expected-extensions", type=int, required=True)
    parser.add_argument("--timeout", type=int, default=42900)
    args = parser.parse_args(opt_args)

    p1 = subprocess.run(
        enum_cmd,
        capture_output=True,
        text=True,
        timeout=args.timeout,
        check=False,
    )
    if p1.stdout:
        sys.stdout.write(p1.stdout)
        sys.stdout.flush()
    if p1.stderr:
        sys.stderr.write(p1.stderr)
        sys.stderr.flush()
    args.output.write_text(p1.stdout, encoding="utf-8")
    if p1.returncode != 0:
        return p1.returncode

    check_py = Path(__file__).resolve().with_name("check_certificate.py")
    p2 = subprocess.run(
        [
            sys.executable,
            "-E",
            "-B",
            "-O",
            str(check_py),
            str(args.output),
            "--match-certificate",
            str(args.match_certificate),
            "--target-ppm",
            str(args.target_ppm),
            "--expected-orbits",
            str(args.expected_orbits),
            "--expected-extensions",
            str(args.expected_extensions),
        ],
        check=False,
    )
    return p2.returncode


if __name__ == "__main__":
    raise SystemExit(main())
