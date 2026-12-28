#!/usr/bin/env python3
"""Exact integer verification of a Z^3 site percolation transfer-matrix certificate.

Verifies that every row i in 0..8 of the scaled 9x9 upper transfer matrix M
from verify.cpp satisfies strict contraction against a strictly positive
comparison vector v, including monotonicity scaling from base_ppm to
target_ppm >= base_ppm:

    (sum_j M[i][j] * v[j]) * target_ppm^L < 2^60 * orbit_size[i] * v[i] * base_ppm^L.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import sys

SCALE = 1 << 60
DENOMINATOR = 1_000_000
ORBIT_SIZE = (2, 4, 4, 4, 2, 4, 4, 4, 2)


def parse_certificate(path: Path) -> dict[str, object]:
    lines = [line.strip() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    if len(lines) < 13:
        raise ValueError(f"certificate too short ({len(lines)} lines)")

    header_tokens = lines[0].split()
    expected_keys = ("length", "max_detour", "ppm", "rank_mode", "group_limit")
    if len(header_tokens) != 10 or tuple(header_tokens[0::2]) != expected_keys:
        raise ValueError(f"unexpected header line: {lines[0]!r}")
    header = {k: int(v) for k, v in zip(header_tokens[0::2], header_tokens[1::2])}
    if header["length"] < 4 or header["length"] > 20:
        raise ValueError(f"length out of supported range: {header['length']}")
    if not (0 < header["ppm"] < DENOMINATOR):
        raise ValueError(f"base ppm out of range: {header['ppm']}")

    count_tokens = lines[1].split()
    if len(count_tokens) != 4 or count_tokens[0] != "orbit_representatives" or count_tokens[2] != "full_extensions":
        raise ValueError(f"unexpected count line: {lines[1]!r}")
    orbit_representatives = int(count_tokens[1])
    full_extensions = int(count_tokens[3])
    if orbit_representatives <= 0 or full_extensions <= 0:
        raise ValueError("walk counts must be positive")

    vec_tokens = lines[2].split()
    if len(vec_tokens) != 10 or vec_tokens[0] != "vector":
        raise ValueError(f"unexpected vector line: {lines[2]!r}")
    vector = [int(tok) for tok in vec_tokens[1:]]
    if any(entry <= 0 for entry in vector):
        raise ValueError("comparison vector must have strictly positive entries")

    if lines[3] != "scaled_matrix":
        raise ValueError(f"expected 'scaled_matrix', got {lines[3]!r}")

    matrix: list[list[int]] = []
    for row_idx in range(9):
        row_tokens = lines[4 + row_idx].split()
        if len(row_tokens) != 9:
            raise ValueError(f"matrix row {row_idx} has {len(row_tokens)} entries (expected 9)")
        row = [int(tok) for tok in row_tokens]
        if any(entry < 0 for entry in row):
            raise ValueError(f"negative matrix entry in row {row_idx}")
        matrix.append(row)

    return {
        "length": header["length"],
        "max_detour": header["max_detour"],
        "base_ppm": header["ppm"],
        "rank_mode": header["rank_mode"],
        "group_limit": header["group_limit"],
        "orbit_representatives": orbit_representatives,
        "full_extensions": full_extensions,
        "vector": vector,
        "matrix": matrix,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify exact integer contraction of a Z^3 site percolation certificate."
    )
    parser.add_argument("certificate", type=Path, help="Path to certificate.txt")
    parser.add_argument(
        "--target-ppm",
        type=int,
        default=None,
        help="Target probability in millionths (>= base ppm in certificate).",
    )
    parser.add_argument(
        "--expected-orbits",
        type=int,
        default=None,
        help="Optional exact orbit_representatives count to check.",
    )
    parser.add_argument(
        "--expected-extensions",
        type=int,
        default=None,
        help="Optional exact full_extensions count to check.",
    )
    parser.add_argument(
        "--match-certificate",
        type=Path,
        default=None,
        help="Optional reference certificate.txt that must match header, counts, vector, and 9x9 matrix exactly.",
    )
    args = parser.parse_args(argv)

    cert = parse_certificate(args.certificate)
    if args.match_certificate is not None:
        ref = parse_certificate(args.match_certificate)
        for field in (
            "length",
            "max_detour",
            "base_ppm",
            "rank_mode",
            "group_limit",
            "orbit_representatives",
            "full_extensions",
            "vector",
            "matrix",
        ):
            if cert[field] != ref[field]:
                print(
                    f"NOT CERTIFIED: regenerated certificate field {field} "
                    f"does not match reference certificate"
                )
                return 1
    length = int(cert["length"])
    base_ppm = int(cert["base_ppm"])
    target_ppm = base_ppm if args.target_ppm is None else args.target_ppm

    if target_ppm < base_ppm or target_ppm >= DENOMINATOR:
        print(
            f"NOT CERTIFIED: target_ppm={target_ppm} must satisfy "
            f"{base_ppm} <= target_ppm < {DENOMINATOR} for upward monotonicity"
        )
        return 1

    if args.expected_orbits is not None and cert["orbit_representatives"] != args.expected_orbits:
        print(
            f"NOT CERTIFIED: orbit_representatives={cert['orbit_representatives']} "
            f"!= expected {args.expected_orbits}"
        )
        return 1

    if args.expected_extensions is not None and cert["full_extensions"] != args.expected_extensions:
        print(
            f"NOT CERTIFIED: full_extensions={cert['full_extensions']} "
            f"!= expected {args.expected_extensions}"
        )
        return 1

    vector: list[int] = cert["vector"]  # type: ignore[assignment]
    matrix: list[list[int]] = cert["matrix"]  # type: ignore[assignment]

    target_pow = target_ppm ** length
    base_pow = base_ppm ** length

    worst_base_ratio = Fraction(0, 1)
    worst_scaled_ratio = Fraction(0, 1)
    failing_rows: list[int] = []

    for i in range(9):
        product = sum(matrix[i][j] * vector[j] for j in range(9))
        target = SCALE * ORBIT_SIZE[i] * vector[i]
        base_ratio = Fraction(product, target)
        scaled_ratio = Fraction(product * target_pow, target * base_pow)
        if base_ratio > worst_base_ratio:
            worst_base_ratio = base_ratio
        if scaled_ratio > worst_scaled_ratio:
            worst_scaled_ratio = scaled_ratio
        if not (product * target_pow < target * base_pow):
            failing_rows.append(i)

    print(
        f"length={length} base_ppm={base_ppm} target_ppm={target_ppm} "
        f"orbit_representatives={cert['orbit_representatives']} "
        f"full_extensions={cert['full_extensions']}"
    )
    print(
        f"worst_base_ratio={worst_base_ratio.numerator}/{worst_base_ratio.denominator} "
        f"({float(worst_base_ratio):.12f})"
    )
    print(f"worst_scaled_ratio={float(worst_scaled_ratio):.12f}")

    if failing_rows:
        print(f"NOT CERTIFIED: rows {failing_rows} fail strict contraction at ppm={target_ppm}")
        return 1

    print(f"CERTIFIED: p_c^site(Z^3) > {target_ppm / DENOMINATOR:.6f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
