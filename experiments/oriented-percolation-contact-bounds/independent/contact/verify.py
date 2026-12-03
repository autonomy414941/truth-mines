#!/usr/bin/env python3
"""Exact all-state verifier for the windowed contact-process right-edge certificate.

Usage: python3 verify.py CERT.npz [--json OUT.json] [--threads T] [--samples K]

Checks max over all 2^32 window states of 100*D*L(edge + (U[x].V[y] + f[x])/D) < 0
with birth rate 159/100 per occupied neighbour and death rate 1. See README.md.
"""
import argparse
import ctypes
import hashlib
import json
import os
import platform
import subprocess
import sys
import time

import numpy as np

import reference

HERE = os.path.dirname(os.path.abspath(__file__))

# Fixed by the specification.
M_BITS, N_BITS, RANK = 14, 18, 56
LAM_NUM, DEN = 159, 100        # birth 159/100 per occupied neighbour, death 100/100
REQUIRED_KEYS = ("U", "V", "f", "D")

LIMIT_TABLE = 1 << 62          # every int64 table entry and numpy intermediate stays below
LIMIT_GEMM = 1 << 52           # sum_k max|P_k| max|Q_k| per digit pair (binary64 exactness)
LIMIT_I128 = 1 << 125          # every __int128 partial sum stays below

EXIT_PASS, EXIT_FAIL, EXIT_INPUT, EXIT_INTERNAL, EXIT_PARTIAL = 0, 1, 2, 3, 4


class CertificateError(Exception):
    """The certificate file is malformed or outside the supported magnitude range."""


class InternalError(Exception):
    """A consistency check of the verifier itself failed."""


# ---------------------------------------------------------------- input guards

def check_int_array(name, a, shape):
    if not isinstance(a, np.ndarray):
        raise CertificateError(f"{name}: not an ndarray")
    if a.dtype.kind != "i" or a.dtype.itemsize not in (4, 8):
        raise CertificateError(f"{name}: dtype {a.dtype} is not signed 32/64-bit integer")
    if a.shape != shape:
        raise CertificateError(f"{name}: shape {a.shape}, expected {shape}")
    return np.ascontiguousarray(a, dtype=np.int64)


def load_certificate(path, m=M_BITS, n=N_BITS, r=RANK):
    """Read and validate the NPZ. Returns (U, V, f, D, info) with int64 arrays, int D."""
    try:
        z = np.load(path, allow_pickle=False)
    except Exception as e:  # unreadable, not a zip, pickled objects, ...
        raise CertificateError(f"cannot read {path}: {e}") from e
    if not isinstance(z, np.lib.npyio.NpzFile):
        raise CertificateError("file is not an NPZ archive")
    with z:
        keys = list(z.files)
        missing = [k for k in REQUIRED_KEYS if k not in keys]
        if missing:
            raise CertificateError(f"missing arrays {missing}; present {keys}")
        try:
            raw = {k: z[k] for k in REQUIRED_KEYS}
        except Exception as e:
            raise CertificateError(f"cannot load arrays: {e}") from e
    info = {"arrays": {k: [str(raw[k].dtype), list(raw[k].shape)] for k in REQUIRED_KEYS},
            "ignored_keys": sorted(set(keys) - set(REQUIRED_KEYS))}
    U = check_int_array("U", raw["U"], (1 << m, r))
    V = check_int_array("V", raw["V"], (1 << n, r))
    f = check_int_array("f", raw["f"], (1 << m,))
    Draw = raw["D"]
    if Draw.dtype.kind != "i" or Draw.dtype.itemsize not in (4, 8):
        raise CertificateError(f"D: dtype {Draw.dtype} is not signed 32/64-bit integer")
    if Draw.shape not in ((), (1,)):
        raise CertificateError(f"D: shape {Draw.shape}, expected a single scalar")
    D = int(Draw.reshape(()))
    if D <= 0:
        raise CertificateError(f"D = {D} is not positive")
    return U, V, f, D, info


def magnitude(a):
    return max(int(a.max()), -int(a.min())) if a.size else 0


def a_priori_bounds(U, V, f, D, m, n, lam, den):
    """Exact integer bounds proving that no int64/int128 computation below overflows."""
    r = U.shape[1]
    MU, MV, MF = magnitude(U), magnitude(V), magnitude(f)
    rmax = max(den, 2 * lam)                      # largest single-flip rate numerator
    M = m + n
    b = {
        "max|U|": MU, "max|V|": MV, "max|f|": MF, "D": D,
        # A'_c[x] = sum_i r_i (U[x^i]-U[x]) - (lam+den) U[x]; same bound for partial sums
        "A'": (2 * m * rmax + lam + den) * MU,
        # B_c[y] = sum_j r_j (V[y^j]-V[y])
        "B": 2 * n * rmax * MV,
        "lam*U,den*U": max(lam, den) * MU,
        # a'_c[x] = sum_i r_i (f[x^i]-f[x]) - (lam+den) f[x] + lam f[x1] + lam D
        "a'": (2 * m * rmax + 2 * lam + den) * MF + lam * D,
        "den*m*D": den * (M + 1) * D,
    }
    for k in ("A'", "B", "lam*U,den*U", "a'", "den*m*D"):
        if b[k] >= LIMIT_TABLE:
            raise CertificateError(f"magnitude guard: bound on {k} is 2^{b[k].bit_length()}, "
                                   f"limit 2^62")
    # Direct __int128 evaluation: |N| <= r MU MV + MF, at most (lam+den+M*rmax) weights of 2|N|.
    nb = r * MU * MV + MF
    direct = 2 * (lam + den + M * rmax) * nb + (lam + den * (M + 1)) * D
    b["direct"] = direct
    if direct >= LIMIT_I128:
        raise CertificateError(f"magnitude guard: direct bound 2^{direct.bit_length()}, limit 2^125")
    return b


# ---------------------------------------------------------------- integer tables

def flip_rates(vals, i, width, left_edge, right_edge, lam, den):
    """Rate numerators for flipping bit i of a block: den if occupied, lam*neighbours if empty."""
    bit = (vals >> i) & 1
    left = left_edge if i == 0 else (vals >> (i - 1)) & 1
    right = right_edge if i == width - 1 else (vals >> (i + 1)) & 1
    return np.where(bit == 1, den, lam * (left + right)).astype(np.int64)


def build_tables(U, V, f, D, m, n, lam, den):
    """A'_c (row operand), a'_c (row scalar) for c = bit 0 of y; B_c for c = top bit of x."""
    X, Y = 1 << m, 1 << n
    r = U.shape[1]
    xs = np.arange(X, dtype=np.int64)
    x1 = ((xs << 1) | 1) & (X - 1)
    A = np.empty((2, X, r), np.int64)
    arow = np.empty((2, X), np.int64)
    for c in (0, 1):
        Ac = U * np.int64(-(lam + den))
        ac = f * np.int64(-(lam + den)) + np.int64(lam) * f[x1] + np.int64(lam * D)
        for i in range(m):
            rate = flip_rates(xs, i, m, 1, c, lam, den)   # left of site 1 is the tip
            xf = xs ^ (1 << i)
            Ac += rate[:, None] * (U[xf] - U)
            ac += rate * (f[xf] - f)
        A[c], arow[c] = Ac, ac
    ys = np.arange(Y, dtype=np.int64)
    base = np.zeros((Y, r), np.int64)
    for j in range(1, n):
        rate = flip_rates(ys, j, n, None, 1, lam, den)    # right of the last site is occupied
        tmp = V[ys ^ (1 << j)]
        tmp -= V
        tmp *= rate[:, None]
        base += tmp
    B = np.empty((2, Y, r), np.int64)
    for c in (0, 1):
        rate = flip_rates(ys, 0, n, c, 1, lam, den)       # left of site m+1 is top bit of x
        tmp = V[ys ^ 1]
        tmp -= V
        tmp *= rate[:, None]
        tmp += base
        B[c] = tmp
    del base
    return A, arow, B


def split_digits(T, beta):
    """Balanced base-2^beta digits d_p in (-2^(beta-1), 2^(beta-1)], T = sum_p d_p 2^(beta p)."""
    digits = []
    v = T.copy()
    half, full = 1 << (beta - 1), 1 << beta
    while True:
        d = v & (full - 1)
        d[d > half] -= full
        digits.append(d)
        v -= d
        v >>= beta
        if not v.any():
            break
    # Rebuild from the top digit; the running values are the quotients of the split.
    acc = np.zeros_like(T)
    for d in reversed(digits):
        acc *= np.int64(1 << beta)
        acc += d
    if not np.array_equal(acc, T):
        raise InternalError("digit split does not reconstruct the table")
    return digits


def choose_widths(bitsP, bitsQ, K):
    """Digit widths beta + gamma = s with K * 2^(s-2) < 2^52, minimising the pair count."""
    s = 2
    while K << (s + 1 - 2) < LIMIT_GEMM:
        s += 1
    best = None
    for beta in range(1, s):
        gamma = s - beta
        nP = max(1, -(-(bitsP + 1) // beta))
        nQ = max(1, -(-(bitsQ + 1) // gamma))
        key = (nP * nQ, abs(beta - gamma), beta)
        if best is None or key < best[0]:
            best = (key, beta, gamma)
    return best[1], best[2]


def digit_tables(tables, width, rows):
    """Stack balanced digits of several int64 tables into float64 [len(tables)][n][rows][r]."""
    split = [split_digits(T, width) for T in tables]
    nd = max(len(s) for s in split)
    r = tables[0].shape[1]
    out = np.zeros((len(tables), nd, rows, r), np.float64)
    maxima = np.zeros((len(tables), nd, r), np.int64)
    for ti, digs in enumerate(split):
        for p, d in enumerate(digs):
            out[ti, p] = d            # |d| <= 2^(width-1) < 2^53: conversion is exact
            maxima[ti, p] = np.abs(d).max(axis=0)
    return out, maxima, nd


def exactness_bounds(Pmax, Qmax, beta, gamma, row_scalar_max):
    """Check the binary64 GEMM bound for every digit pair and the __int128 combination bound.

    Inner blocks: (A'_c, V), (U, B_c), (lam U, V[y1]), (den U, V[yD]). Pmax[t][p][k] and
    Qmax[t][q][k] are digit maxima over all rows of each table, so they bound every tile.
    """
    blocks = [((0, 1), (0,)), ((2,), (1, 2)), ((3,), (0,)), ((4,), (0,))]
    nP, nQ = Pmax.shape[1], Qmax.shape[1]
    r = Pmax.shape[2]
    worst = 0
    total = 0
    for p in range(nP):
        for q in range(nQ):
            S = 0
            for ptabs, qtabs in blocks:
                for k in range(r):
                    a = max(int(Pmax[t, p, k]) for t in ptabs)
                    b = max(int(Qmax[t, q, k]) for t in qtabs)
                    S += a * b
            if S >= LIMIT_GEMM:
                raise CertificateError(f"GEMM exactness bound fails for digit pair ({p},{q}): "
                                       f"2^{S.bit_length()}")
            worst = max(worst, S)
            total += S << (beta * p + gamma * q)
    total += row_scalar_max
    if total >= LIMIT_I128:
        raise CertificateError(f"int128 combination bound 2^{total.bit_length()} too large")
    return worst, total


# ---------------------------------------------------------------- engine

def cpu_tag():
    try:
        with open("/proc/cpuinfo") as fh:
            for line in fh:
                if line.startswith("flags"):
                    return line.encode()
    except OSError:
        pass
    return platform.machine().encode()


def load_engine():
    src = os.path.join(HERE, "engine.cpp")
    cxx = os.environ.get("CXX", "g++")
    flags = ["-O3", "-march=native", "-std=c++17", "-fopenmp", "-fPIC", "-shared"]
    with open(src, "rb") as fh:
        code = fh.read()
    tag = hashlib.sha256(code + " ".join([cxx] + flags).encode() + cpu_tag()).hexdigest()[:16]
    so = os.path.join(HERE, "build", f"engine-{tag}.so")
    if not os.path.exists(so):
        os.makedirs(os.path.dirname(so), exist_ok=True)
        tmp = f"{so}.{os.getpid()}.tmp"
        subprocess.run([cxx, *flags, src, "-o", tmp], check=True)
        os.replace(tmp, so)
    lib = ctypes.CDLL(so)
    i64p = np.ctypeslib.ndpointer(np.int64, flags="C_CONTIGUOUS")
    u64p = np.ctypeslib.ndpointer(np.uint64, flags="C_CONTIGUOUS")
    f64p = np.ctypeslib.ndpointer(np.float64, flags="C_CONTIGUOUS")
    ci, c64 = ctypes.c_int, ctypes.c_int64
    lib.engine_run.argtypes = ([ci] * 3 + [c64] * 3 + [ci] * 4 + [f64p, f64p] + [i64p] * 4
                               + [ci] * 3 + [c64, u64p, i64p, u64p, i64p, i64p, i64p])
    lib.engine_run.restype = ci
    lib.engine_direct.argtypes = [ci] * 3 + [c64] * 3 + [i64p] * 3 + [c64, u64p, i64p, u64p]
    lib.engine_direct.restype = ci
    for name in ("engine_simd_lanes", "engine_mr", "engine_nr"):
        getattr(lib, name).restype = ci
    return lib


def to_int(hi, lo):
    return (int(hi) << 64) | int(lo)


def engine_direct(lib, U, V, f, D, m, n, lam, den, states):
    states = np.ascontiguousarray(states, dtype=np.uint64)
    hi = np.zeros(len(states), np.int64)
    lo = np.zeros(len(states), np.uint64)
    rc = lib.engine_direct(m, n, U.shape[1], lam, den, D, U, V, f, len(states), states, hi, lo)
    if rc != 0:
        raise InternalError(f"engine_direct returned {rc}")
    return [to_int(a, b) for a, b in zip(hi, lo)]


def choose_samples(m, n, count, seed):
    """Fixed structural states, every (g, crossing bit) group, the x = 0 row, then uniform."""
    rng = np.random.default_rng(seed)
    M = m + n
    full = (1 << M) - 1
    S = {0, 1, full, full - 1, full >> 1, 1 << (M - 1), (1 << m) - 1, 1 << m, 1 << (m - 1),
         full ^ ((1 << m) - 1)}
    for g in range(1, m + 1):
        for c in (0, 1):
            if g == m and c == 0:
                continue
            for _ in range(3):
                hn = 1 << (m - g - 1) if g < m else 1
                h = int(rng.integers(0, hn)) + (c * hn if g < m else 0)
                x = (1 << (g - 1)) | (h << g)
                S.add(x | (int(rng.integers(0, 1 << n)) << m))
    for j in range(n):
        S.add(((1 << j) | (int(rng.integers(0, 1 << n)) << (j + 1)) & ((1 << n) - 1)) << m)
    target = min(1 << M, len(S) + count)
    while len(S) < target:
        S.add(int(rng.integers(0, 1 << M)))
    return np.array(sorted(S), dtype=np.uint64)


def verify_arrays(U, V, f, D, m=M_BITS, n=N_BITS, lam=LAM_NUM, den=DEN, *, gmin=1, threads=0,
                  bitmap=True, samples=None, lib=None, log=None, force_widths=None):
    """Run every check on validated int64 arrays. Returns a result dict (see main)."""
    say = log or (lambda *_: None)
    t0 = time.time()
    lib = lib or load_engine()
    r = U.shape[1]
    M = m + n
    X, Y = 1 << m, 1 << n
    bounds = a_priori_bounds(U, V, f, D, m, n, lam, den)
    A, arow, B = build_tables(U, V, f, D, m, n, lam, den)
    say(f"tables built ({time.time() - t0:.1f}s)")
    lamU = U * np.int64(lam)
    denU = U * np.int64(den)
    bitsP = max(magnitude(A), magnitude(lamU), magnitude(denU)).bit_length()
    bitsQ = max(magnitude(V), magnitude(B)).bit_length()
    beta, gamma = force_widths or choose_widths(bitsP, bitsQ, 4 * r)
    PT, Pmax, nP = digit_tables([A[0], A[1], U, lamU, denU], beta, X)
    del lamU, denU, A
    QT, Qmax, nQ = digit_tables([V, B[0], B[1]], gamma, Y)
    del B
    row_scalar_max = magnitude(arow) + den * magnitude(f) + den * m * D
    worst, total = exactness_bounds(Pmax, Qmax, beta, gamma, row_scalar_max)
    say(f"digits: beta={beta} x {nP}, gamma={gamma} x {nQ}; max pair bound "
        f"2^{np.log2(float(worst or 1)):.2f} (limit 2^52); int128 bound "
        f"2^{np.log2(float(total or 1)):.1f} ({time.time() - t0:.1f}s)")

    if samples is None:
        samples = choose_samples(m, n, 2000, 20261203)
    samples = np.ascontiguousarray(samples, dtype=np.uint64)
    ns = len(samples)
    shi = np.zeros(ns, np.int64)
    slo = np.zeros(ns, np.uint64)
    sfound = np.zeros(ns, np.int64)
    out = np.zeros(16, np.int64)
    gcount = np.zeros(m + 1, np.int64)
    rc = lib.engine_run(m, n, r, lam, den, D, nP, nQ, beta, gamma, PT, QT, U, V, f,
                        np.ascontiguousarray(arow), gmin, int(bitmap), threads, ns, samples,
                        shi, slo, sfound, out, gcount)
    if rc != 0:
        raise InternalError(f"engine_run returned {rc}")
    del PT, QT
    max_val = (int(out[0]) << 64) | (int(out[1]) & ((1 << 64) - 1))
    argmax = int(out[2])
    covered = int(out[3])
    say(f"engine done in {out[6] / 1e6:.1f}s on {out[7]} work items, {out[8]} threads")

    # Coverage: per retreat class and in total, plus the bitmap of visited states.
    expected = {0: Y}
    for g in range(1, m + 1):
        expected[g] = (1 << (m - g)) * Y if g >= gmin else 0
    problems = []
    for g in range(m + 1):
        if int(gcount[g]) != expected[g]:
            problems.append(f"coverage of class g={g}: {int(gcount[g])} != {expected[g]}")
    full_run = gmin <= 1
    exp_total = sum(expected.values())
    if covered != exp_total:
        problems.append(f"states covered {covered} != {exp_total}")
    if bitmap:
        if int(out[5]) != 0:
            problems.append(f"{int(out[5])} states visited twice")
        if int(out[4]) != exp_total:
            problems.append(f"bitmap has {int(out[4])} states, expected {exp_total}")

    # Sampled states: tiled engine == direct C++ == independent Python reference.
    cert = reference.Certificate(U, V, f, D, m, n)
    direct = engine_direct(lib, U, V, f, D, m, n, lam, den, samples)
    checked = 0
    for i, s in enumerate(samples.tolist()):
        x = s & (X - 1)
        in_scope = x == 0 or (x & -x).bit_length() >= gmin
        if not in_scope:
            continue
        if int(sfound[i]) != 1:
            problems.append(f"sample {s} evaluated {int(sfound[i])} times")
            continue
        fast = to_int(shi[i], slo[i])
        ref = reference.value(cert, s, lam, den)
        if not (fast == ref == direct[i]):
            problems.append(f"sample {s}: tiled {fast}, direct {direct[i]}, reference {ref}")
        checked += 1
    argmax_ref = reference.value(cert, argmax, lam, den)
    if argmax_ref != max_val:
        problems.append(f"argmax {argmax}: engine {max_val}, reference {argmax_ref}")
    say(f"{checked} sampled states agree with the reference ({time.time() - t0:.1f}s)")

    if problems:
        status = "ERROR"
    elif not full_run:
        status = "PARTIAL"
    else:
        status = "PASS" if max_val < 0 else "FAIL"
    return {
        "status": status,
        "max_numerator": max_val,
        "argmax_state": argmax,
        "argmax_x": argmax & (X - 1),
        "argmax_y": argmax >> m,
        "states_covered": covered,
        "states_total": 1 << M,
        "coverage_by_retreat": {str(g): int(gcount[g]) for g in range(1, m + 1)},
        "coverage_x0_row": int(gcount[0]),
        "bitmap_checked": bool(bitmap),
        "samples_checked": checked,
        "digits": {"beta": beta, "nP": nP, "gamma": gamma, "nQ": nQ,
                   "max_pair_bound": worst, "int128_bound": total},
        "bounds_bits": {k: int(v).bit_length() for k, v in bounds.items()},
        "problems": problems,
        "engine_seconds": out[6] / 1e6,
        "total_seconds": time.time() - t0,
        "params": {"m": m, "n": n, "rank": r, "lam": f"{lam}/{den}", "D": D, "gmin": gmin},
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("certificate", help="NPZ with U, V, f, D")
    ap.add_argument("--json", help="write the result as JSON to this path")
    ap.add_argument("--threads", type=int, default=0, help="OpenMP threads (0 = all)")
    ap.add_argument("--samples", type=int, default=2000,
                    help="uniform random states re-checked by the Python reference")
    ap.add_argument("--no-bitmap", action="store_true",
                    help="skip the 512 MB visited-state bitmap (counts are still checked)")
    ap.add_argument("--gmin", type=int, default=1,
                    help="debug: only retreat classes g >= GMIN (never gives a verdict)")
    args = ap.parse_args(argv)

    def log(msg):
        print(f"[verify] {msg}", file=sys.stderr, flush=True)

    sha = None
    try:
        h = hashlib.sha256()
        with open(args.certificate, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        sha = h.hexdigest()
        U, V, f, D, info = load_certificate(args.certificate)
        log(f"loaded {args.certificate} sha256={sha} D={D} ignored={info['ignored_keys']}")
        res = verify_arrays(U, V, f, D, gmin=args.gmin, threads=args.threads,
                            bitmap=not args.no_bitmap,
                            samples=choose_samples(M_BITS, N_BITS, args.samples, 20261203),
                            log=log)
        res["input"] = info
    except (CertificateError, OSError) as e:
        res = {"status": "REJECTED", "reason": f"{type(e).__name__}: {e}"}
    except Exception as e:  # never let an internal failure look like FAIL (exit 1)
        res = {"status": "ERROR", "reason": f"{type(e).__name__}: {e}"}
    res["certificate_sha256"] = sha
    code = {"PASS": EXIT_PASS, "FAIL": EXIT_FAIL, "REJECTED": EXIT_INPUT,
            "ERROR": EXIT_INTERNAL, "PARTIAL": EXIT_PARTIAL}[res["status"]]
    if "max_numerator" in res:
        print(f"max_numerator {res['max_numerator']}")
        print(f"argmax_state {res['argmax_state']} (x={res['argmax_x']} y={res['argmax_y']})")
        print(f"states_covered {res['states_covered']} of {res['states_total']}")
    for p in res.get("problems", []):
        print(f"problem {p}")
    if "reason" in res:
        print(f"reason {res['reason']}")
    print(f"certificate_sha256 {sha}")
    print(f"verdict {res['status']}")
    if args.json:
        with open(args.json, "w") as fh:
            json.dump(res, fh, indent=1, default=str)
            fh.write("\n")
    return code


if __name__ == "__main__":
    sys.exit(main())
