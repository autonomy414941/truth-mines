#!/usr/bin/env python3
"""Run the percolation enumerator, save stdout, and verify it against certificate.txt."""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys


def _decode_stream(data: bytes | str | None) -> str:
    if data is None:
        return ""
    if isinstance(data, bytes):
        return data.decode("utf-8", errors="replace")
    return data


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

    out_path = args.output.resolve()
    ref_path = args.match_certificate.resolve()
    if out_path == ref_path or (
        args.output.exists()
        and args.match_certificate.exists()
        and args.output.samefile(args.match_certificate)
    ):
        sys.stderr.write("error: --output and --match-certificate must not refer to the same file\n")
        return 2

    try:
        p1 = subprocess.run(
            enum_cmd,
            capture_output=True,
            text=True,
            timeout=args.timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        partial_out = _decode_stream(exc.stdout)
        partial_err = _decode_stream(exc.stderr)
        if partial_out:
            sys.stdout.write(partial_out)
            sys.stdout.flush()
        if partial_err:
            sys.stderr.write(partial_err)
            sys.stderr.flush()
        args.output.write_text(partial_out, encoding="utf-8")
        sys.stderr.write(f"error: enumerator timed out after {args.timeout}s\n")
        sys.stderr.flush()
        return 124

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
