"""Check the contact generator on all states of a factored, filled window."""

import argparse
import ctypes
from pathlib import Path
import numpy as np

BIRTH, DEATH = 159, 100
LIMIT = 2**62


def column_bounds(matrix):
    return [max(-int(lo), int(hi)) for lo, hi in zip(matrix.min(0), matrix.max(0))]


def flips(factor, boundary, head):
    """Numerator of the rate-weighted internal flip operator on one factor."""
    size = len(factor)
    width = size.bit_length() - 1
    rows = np.arange(size)
    out = np.zeros_like(factor)
    for j in range(width):
        left = (1 if head else boundary) if j == 0 else (rows >> (j - 1)) & 1
        right = (boundary if head else 1) if j + 1 == width else (rows >> (j + 1)) & 1
        rate = np.where(rows & (1 << j), DEATH, BIRTH * (left + right))
        out += rate[:, None] * (factor[rows ^ (1 << j)] - factor)
    return out


def check(path, lib_path=None, fail_fast=False):
    with np.load(path, allow_pickle=False) as data:
        for name in ("U", "V", "f", "D"):
            if data[name].dtype not in (np.int32, np.int64):
                raise ValueError("signed integer inputs required")
        U, V, correction = [data[k].astype(np.int64) for k in ("U", "V", "f")]
        D = int(data["D"].item())
    N, rank = U.shape
    M, other_rank = V.shape
    m, n = N.bit_length() - 1, M.bit_length() - 1
    if (N, M, rank, other_rank, correction.shape, D) != (
        16384,
        262144,
        56,
        56,
        (16384,),
        500000000000,
    ):
        raise ValueError("invalid factor dimensions or denominator")
    U = np.column_stack((U, correction))
    V = np.column_stack((V, np.ones(M, dtype=np.int64)))
    A, B = column_bounds(U), column_bounds(V)
    # Bound internal flip factors, every partial integer dot product, displacement,
    # and their sums before using signed 64-bit arithmetic.
    events = (m + n) * 2 * BIRTH + DEATH + BIRTH
    if max(A + B) * 2 * events >= LIMIT:
        raise ValueError("integer bound exceeded")
    low = [flips(U, b, True) - (DEATH + BIRTH) * U for b in (0, 1)]
    high = [flips(V, b, False) for b in (0, 1)]
    low_abs = [max(i, j) for i, j in zip(*[column_bounds(t) for t in low])]
    high_abs = [max(i, j) for i, j in zip(*[column_bounds(t) for t in high])]
    limit = sum(
        l * b + a * h + (BIRTH + DEATH) * a * b
        for a, b, l, h in zip(A, B, low_abs, high_abs)
    )
    if limit + (DEATH * (m + n + 1) + BIRTH) * D >= LIMIT:
        raise ValueError(f"integer dot bound exceeded: {limit}")
    so_path = Path(lib_path) if lib_path is not None else Path(__file__).resolve().with_name("dotmax.so")
    lib = ctypes.CDLL(str(so_path))
    ptr = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
    lib.maxima.argtypes = [ptr] * 3 + [ctypes.c_int] * 3
    yall = np.arange(M)
    # First occupied offset after the tip for heads containing an occupied bit.
    groups = [
        [x for x in range(1, N) if (x & -x).bit_length() == g] for g in range(1, m + 1)
    ]
    best, count = -LIMIT, 0
    for g, members in enumerate(groups[:6], 1):
        for e in (0, 1):
            heads = np.array([x for x in members if x >> (m - 1) == e], dtype=np.int64)
            if not len(heads):
                continue
            for t in range(1 << g):
                Y = yall[t :: 1 << g]
                retreat_head = (heads >> g) | (t << (m - g))
                retreat_tail = ((Y | (-1 << n)) >> g) % M
                left = np.column_stack(
                    (
                        low[t & 1][heads],
                        U[heads],
                        BIRTH * U[(2 * heads + 1) % N],
                        DEATH * U[retreat_head],
                    )
                )
                right = np.column_stack(
                    (V[Y], high[e][Y], V[(2 * Y + e) % M], V[retreat_tail])
                ).T.copy()
                values = np.empty(len(heads), dtype=np.int64)
                lib.maxima(left, right, values, len(heads), left.shape[1], len(Y))
                best = max(best, int(values.max()) + (BIRTH - DEATH * g) * D)
                count += len(heads) * len(Y)
                if fail_fast and best >= 0:
                    print(
                        f"FAIL: non-negative drift numerator {best} detected in retreat group {g}",
                        flush=True,
                    )
                    return False
        print("retreat group", g, "rows", count, "max numerator", best, flush=True)
    rare = [0] + [x for grp in groups[6:] for x in grp]
    for x in rare:
        e = x >> (m - 1)
        for t in (0, 1):
            for start in range(0, M, 8192):
                Y = yall[start + t : min(start + 8192, M) : 2]
                full = (x + N * Y) | (-1 << (m + n))
                # Integer lookup for the exponent of a single set bit.
                jumps = np.searchsorted(1 << np.arange(m + n + 1), full & -full) + 1
                shifted = full >> jumps
                values = (BIRTH - DEATH * jumps) * D
                values += V[Y] @ low[t][x] + high[e][Y] @ U[x]
                values += BIRTH * (V[(2 * Y + e) % M] @ U[(2 * x + 1) % N])
                values += DEATH * np.einsum(
                    "ij,ij->i", U[shifted % N], V[(shifted >> m) % M]
                )
                best = max(best, int(values.max()))
                count += len(Y)
                if fail_fast and best >= 0:
                    print(
                        f"FAIL: non-negative drift numerator {best} detected at rare head {x}",
                        flush=True,
                    )
                    return False
    if count != N * M:
        raise ArithmeticError("state coverage mismatch")
    print(
        "states", count, "maximum numerator", best, "denominator", DEATH * D, flush=True
    )
    if best < 0:
        print("CERTIFIED", flush=True)
        return True
    print(f"NOT CERTIFIED: non-negative drift numerator {best}", flush=True)
    return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    parser.add_argument("--lib", default=None, help="path to compiled dotmax.so")
    parser.add_argument("--fail-fast", action="store_true", help="abort on first non-negative drift")
    args = parser.parse_args()
    raise SystemExit(0 if check(args.certificate, lib_path=args.lib, fail_fast=args.fail_fast) else 1)
