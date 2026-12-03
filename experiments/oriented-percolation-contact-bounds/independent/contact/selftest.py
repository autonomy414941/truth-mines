#!/usr/bin/env python3
"""Self-tests: the fast verifier against the independent exhaustive reference.

python3 selftest.py              small exhaustive windows, controls, input guards (~1 min)
python3 selftest.py --full-shape also the real m=14, n=18, rank 56 shape on the retreat
                                 classes g >= 12 plus the x = 0 row (about 3 GB, light CPU)
"""
import argparse
import os
import subprocess
import sys
import tempfile

import numpy as np

import reference
import verify

FAILURES = []


def check(cond, msg):
    print(("ok    " if cond else "FAIL  ") + msg, flush=True)
    if not cond:
        FAILURES.append(msg)


def random_cert(rng, m, n, r, mag_u, mag_v, mag_f, D):
    U = rng.integers(-mag_u, mag_u + 1, size=(1 << m, r), dtype=np.int64)
    V = rng.integers(-mag_v, mag_v + 1, size=(1 << n, r), dtype=np.int64)
    f = rng.integers(-mag_f, mag_f + 1, size=(1 << m,), dtype=np.int64)
    # Put the extreme magnitudes in so the bounds are exercised at their edges.
    U[0, 0], V[-1, -1], f[-1] = -mag_u, -mag_v, -mag_f
    return U, V, f, D


def compare_exhaustive(lib, name, U, V, f, D, m, n, lam, den, force_widths=None):
    """Engine on all states (each one also re-checked) against the reference maximum."""
    M = m + n
    res = verify.verify_arrays(U, V, f, D, m, n, lam, den, lib=lib,
                               samples=np.arange(1 << M, dtype=np.uint64),
                               force_widths=force_widths)
    best, arg, _ = reference.exhaustive_max(reference.Certificate(U, V, f, D, m, n), lam, den)
    ok = (not res["problems"] and res["samples_checked"] == 1 << M
          and res["max_numerator"] == best and res["argmax_state"] == arg
          and res["status"] == ("PASS" if best < 0 else "FAIL"))
    d = res["digits"]
    check(ok, f"{name}: m={m} n={n} r={U.shape[1]} lam={lam}/{den} digits {d['nP']}x{d['nQ']} "
              f"max {res['max_numerator']} (ref {best}) argmax {res['argmax_state']} (ref {arg}) "
              f"{res['status']} {res['problems'][:2]}")
    return res


def poisson_certificate(m, n, lam, den, D):
    """Rank-2^n certificate from the exact Poisson equation of a small window chain.

    Returns (U, V, f, D, speed) with N(x, y) = U[x, y] = round(D * phi(s)), V = identity.
    """
    M = m + n
    S = 1 << M
    Q = np.zeros((S, S))
    drift = np.zeros(S)
    for s in range(S):
        for rate, shift, s2 in reference.jumps(s, M, lam, den):
            Q[s, s2] += rate / den
            Q[s, s] -= rate / den
            drift[s] += rate / den * shift
    A = np.vstack([Q.T, np.ones(S)])
    pi = np.linalg.lstsq(A, np.r_[np.zeros(S), 1.0], rcond=None)[0]
    speed = float(pi @ drift)
    # Q phi = speed - drift  makes  L(edge + phi) = speed  in every state.
    A2 = np.vstack([Q, pi])
    phi = np.linalg.lstsq(A2, np.r_[speed - drift, 0.0], rcond=None)[0]
    N = np.rint(phi * D).astype(np.int64)
    U = np.ascontiguousarray(N.reshape(1 << n, 1 << m).T)   # U[x, y] = N(x + 2^m y)
    V = np.eye(1 << n, dtype=np.int64)
    f = np.zeros(1 << m, np.int64)
    return U, V, f, D, speed


def test_exhaustive(lib):
    rng = np.random.default_rng(1)
    cases = [
        ("tiny", 2, 3, 1, 159, 100, 5, 5, 5, 3),
        ("m=n", 3, 3, 4, 159, 100, 1000, 1000, 10 ** 6, 7),
        ("rank56", 3, 3, 56, 159, 100, 2 ** 20, 2 ** 20, 2 ** 40, 12345),
        ("m=1", 1, 4, 3, 159, 100, 2 ** 31, 2 ** 31, 2 ** 31, 2 ** 31 - 1),
        ("int32", 4, 5, 6, 159, 100, 2 ** 31 - 1, 2 ** 31 - 1, 2 ** 31 - 1, 99991),
        ("multi-limb", 4, 5, 2, 159, 100, 2 ** 45, 2 ** 44, 2 ** 50, 2 ** 40),
        ("near magnitude guard", 3, 4, 2, 159, 100, 2 ** 48, 2 ** 48, 2 ** 50, 2 ** 45),
        ("wide", 5, 6, 3, 159, 100, 2 ** 25, 2 ** 25, 2 ** 30, 10 ** 9),
        ("other rate", 4, 4, 3, 37, 50, 2 ** 15, 2 ** 15, 2 ** 15, 17),
    ]
    for name, m, n, r, lam, den, mu, mv, mf, D in cases:
        compare_exhaustive(lib, name, *random_cert(rng, m, n, r, mu, mv, mf, D), m, n, lam, den)
    # Many narrow digits: 7 x 5 digit pairs through the int128 combination.
    U, V, f, D = random_cert(rng, 3, 4, 3, 2 ** 20, 2 ** 20, 2 ** 20, 5)
    res = compare_exhaustive(lib, "forced narrow digits", U, V, f, D, 3, 4, 159, 100,
                             force_widths=(5, 7))
    check(res["digits"]["nP"] * res["digits"]["nQ"] >= 20, "forced widths give many digit pairs")
    # Zero potential: value = lam*D - den*g*D, ties everywhere; smallest maximiser is state 1.
    m, n = 3, 4
    z = np.zeros
    res = compare_exhaustive(lib, "zero potential ties", z((8, 2), np.int64), z((16, 2), np.int64),
                             z(8, np.int64), 5, m, n, 159, 100)
    check(res["argmax_state"] == 1 and res["max_numerator"] == 5 * (159 - 100),
          "zero potential: max lam*D - den*D at state 1")


def test_controls(lib):
    # Positive control: a genuine certificate from the Poisson equation of a 6-site window.
    m, n, den = 2, 4, 100
    for lam in (150, 145, 140, 135, 130):      # closest to this window's critical rate
        U, V, f, D, speed = poisson_certificate(m, n, lam, den, 10 ** 6)
        if speed < -0.02:
            break
    print(f"      Poisson window m={m} n={n} lam={lam}/{den}: speed {speed:.4f}")
    res = compare_exhaustive(lib, "positive control (Poisson)", U, V, f, D, m, n, lam, den)
    check(res["status"] == "PASS", "positive control passes")
    margin = -res["max_numerator"]
    # Corrupted controls: each must fail, with the same maximum as the reference.
    x0 = 3
    f_bad = f.copy()
    f_bad[x0] += 20 * margin
    res = compare_exhaustive(lib, "corrupt f[x0]", U, V, f_bad, D, m, n, lam, den)
    check(res["status"] == "FAIL", "raised f[x0] is rejected")
    res = compare_exhaustive(lib, "corrupt D/1000", U, V, f, D // 1000, m, n, lam, den)
    check(res["status"] == "FAIL", "shrunken D is rejected")
    res = compare_exhaustive(lib, "corrupt -U", U, -V, f, D, m, n, lam, den)
    check(res["status"] == "FAIL", "negated potential is rejected")
    U1 = U.copy()
    U1[1, 5] += 3 * margin
    res = compare_exhaustive(lib, "corrupt one U entry", U1, V, f, D, m, n, lam, den)
    check(res["status"] == "FAIL", "one raised U entry is rejected")
    # Same certificate at the specified rate 159/100: this small window has positive speed.
    _, _, _, _, speed159 = poisson_certificate(m, n, 159, den, 1)
    res = compare_exhaustive(lib, "rate 159/100 on the small certificate", U, V, f, D, m, n, 159,
                             den)
    check(res["status"] == "FAIL" and speed159 > 0, "small window cannot certify 159/100")
    # Random small potential at a low rate: passes, and matches the reference.
    rng = np.random.default_rng(7)
    res = compare_exhaustive(lib, "positive control (random, lam 30/100)",
                             *random_cert(rng, 3, 4, 3, 30, 30, 1000, 10 ** 6), 3, 4, 30, 100)
    check(res["status"] == "PASS", "low-rate random certificate passes")


def save(path, **arrays):
    np.savez(path, **arrays)
    return path


def test_guards():
    m, n, r = 2, 3, 2
    good = dict(U=np.zeros((4, 2), np.int64), V=np.zeros((8, 2), np.int32),
                f=np.zeros(4, np.int64), D=np.array(5, np.int64))
    with tempfile.TemporaryDirectory() as td:
        def load(**kw):
            arrays = {**good, **kw}
            arrays = {k: v for k, v in arrays.items() if v is not None}
            p = save(os.path.join(td, "c.npz"), **arrays)
            return verify.load_certificate(p, m, n, r)

        def rejected(label, **kw):
            try:
                load(**kw)
            except verify.CertificateError as e:
                check(True, f"guard rejects {label}: {e}")
                return
            check(False, f"guard rejects {label}")

        U, V, f, D, info = load(extra=np.arange(3))
        check(D == 5 and U.dtype == np.int64 and V.dtype == np.int64
              and info["ignored_keys"] == ["extra"], "valid file loads; extra key reported")
        _, _, _, D1, _ = load(D=np.array([7], np.int32))
        check(D1 == 7, "D of shape (1,) accepted")
        rejected("float U", U=np.zeros((4, 2)))
        rejected("uint32 V", V=np.zeros((8, 2), np.uint32))
        rejected("int16 f", f=np.zeros(4, np.int16))
        rejected("bool U", U=np.zeros((4, 2), bool))
        rejected("U transposed", U=np.zeros((2, 4), np.int64))
        rejected("V wrong rank", V=np.zeros((8, 3), np.int64))
        rejected("f 2-d", f=np.zeros((4, 1), np.int64))
        rejected("missing V", V=None)
        rejected("D zero", D=np.array(0))
        rejected("D negative", D=np.array(-3))
        rejected("D two entries", D=np.array([1, 2]))
        rejected("D float", D=np.array(2.0))
        rejected("object array", U=np.array([[1, 2]] * 4, dtype=object))
        p = os.path.join(td, "not.npz")
        with open(p, "wb") as fh:
            fh.write(b"not a zip")
        try:
            verify.load_certificate(p, m, n, r)
            check(False, "guard rejects a non-NPZ file")
        except verify.CertificateError:
            check(True, "guard rejects a non-NPZ file")
        big = np.full((4, 2), 2 ** 61, np.int64)
        try:
            verify.a_priori_bounds(big, good["V"].astype(np.int64), good["f"], 5, m, n, 159, 100)
            check(False, "magnitude guard rejects |U| = 2^61")
        except verify.CertificateError as e:
            check(True, f"magnitude guard rejects |U| = 2^61: {e}")
        # The command line reports a malformed certificate with exit code 2.
        p = save(os.path.join(td, "bad.npz"), U=np.zeros((3, 3)), V=good["V"], f=good["f"],
                 D=good["D"])
        cp = subprocess.run([sys.executable, os.path.join(verify.HERE, "verify.py"), p],
                            capture_output=True, text=True)
        check(cp.returncode == verify.EXIT_INPUT and "verdict REJECTED" in cp.stdout,
              f"CLI exit code {cp.returncode} on malformed input")


def test_full_shape(lib):
    m, n, r = verify.M_BITS, verify.N_BITS, verify.RANK
    rng = np.random.default_rng(3)
    U, V, f, D = random_cert(rng, m, n, r, 2 ** 24, 2 ** 24, 2 ** 40, 10 ** 12)
    res = verify.verify_arrays(U, V, f, D, gmin=12, lib=lib,
                               samples=verify.choose_samples(m, n, 300, 5),
                               log=lambda s: print(f"      {s}", flush=True))
    check(res["status"] == "PARTIAL" and not res["problems"],
          f"full shape, classes g>=12 and x=0: {res['states_covered']} states, "
          f"{res['samples_checked']} samples agree, digits {res['digits']}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full-shape", action="store_true")
    args = ap.parse_args()
    lib = verify.load_engine()
    print(f"engine: {lib.engine_simd_lanes()} lanes, micro tile {lib.engine_mr()}x{lib.engine_nr()}")
    test_guards()
    test_exhaustive(lib)
    test_controls(lib)
    if args.full_shape:
        test_full_shape(lib)
    print(f"\n{len(FAILURES)} failures" if FAILURES else "\nall self-tests passed")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
