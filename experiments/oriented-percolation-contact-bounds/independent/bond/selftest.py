#!/usr/bin/env python3
"""Self-tests for bond_edge_verify against the exact rational oracle.

Light compute only (L <= 8 for exact comparisons). Sections:
  semantics  explicit-bond Monte Carlo agrees with the oracle kernel
  exact      C++ upper values vs exact T H: sound (>=), tight (< (2L+1)/2^f), integer step = ceil
  expander   guarded expander vs Python integers, int64 and int128 paths, int32 overflow rejected
  npz        extractor guards and --hsample cross-check, tampered sample rejected
  controls   exact stationary drift g: verifier never verifies when g >= 0, verifies when g < 0,
             and every step reports max_diff >= S g (a theorem for any potential)
  mutants    five deliberately broken builds are each caught by the exact comparison
  memory     L=32 plan stays below 29 GiB; a 25 GiB limit is refused

Usage: python3 -I selftest.py [--cxx g++] [--only section,...]
"""
import argparse
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import oracle  # noqa: E402

SRC = os.path.join(HERE, "bond_edge_verify.cpp")
S_UNIT = 10 ** 6
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("  FAIL:", msg)
    return cond


def build(cxx, outdir, mut=0):
    exe = os.path.join(outdir, f"bev_mut{mut}")
    cmd = [cxx, "-std=c++20", "-O2", "-fopenmp", f"-DMUT={mut}", "-o", exe, SRC]
    subprocess.run(cmd, check=True)
    return exe


def run(exe, args, expect=None):
    p = subprocess.run([exe, "--threads", "2"] + [str(a) for a in args], capture_output=True, text=True)
    if expect is not None and p.returncode != expect:
        print(p.stdout[-3000:], p.stderr[-3000:])
        raise RuntimeError(f"exit {p.returncode}, expected {expect}: {args}")
    return p


def steps_of(stdout):
    out = []
    for line in stdout.splitlines():
        if line.startswith("STEP "):
            d = dict(kv.split("=", 1) for kv in line.split()[1:] if "=" in kv)
            out.append(d)
    return out


def write_i32(path, arr):
    np.asarray(arr, dtype="<i4").tofile(path)


# ---------------------------------------------------------------------------


def test_semantics():
    print("[semantics] explicit-bond simulation vs oracle kernel")
    L, pnum, pbits = 4, 5247, 13
    q = oracle.probs(pnum, pbits)
    p = pnum / 2 ** pbits
    for s in (0, 2, 5, 7):
        ker, _ = oracle.kernel(L, s, q)
        n = 30000
        cnt = oracle.simulate_kernel(L, s, p, n, seed=1000 + s)
        m = sum(cnt.values())
        worst = 0.0
        for key in set(ker) | set(cnt):
            pr = float(ker.get(key, 0))
            c = cnt.get(key, 0)
            if pr == 0:
                check(c == 0, f"semantics s={s}: impossible outcome {key} observed {c} times")
                continue
            z = abs(c - m * pr) / math.sqrt(m * pr * (1 - pr) + 1e-12)
            worst = max(worst, z)
        check(worst < 5.0, f"semantics s={s}: max z-score {worst:.2f}")
        print(f"  s={s}: {m} samples, {len(ker)} outcomes, max |z| = {worst:.2f}")


def exact_case(exe, tmp, L, pnum, pbits, H0, extra, label):
    hin = os.path.join(tmp, "h0.i32")
    hout = os.path.join(tmp, "h1.i32")
    fout = os.path.join(tmp, "fine.i64")
    write_i32(hin, H0)
    p = run(exe, ["--L", L, "--pnum", pnum, "--pbits", pbits, "--S", S_UNIT, "--h-in", hin, "--steps", 1,
                  "--h-out", hout, "--fine-out", fout] + extra)
    if p.returncode not in (0, 3):
        return check(False, f"{label}: exit {p.returncode} {p.stderr.strip()}")
    st = steps_of(p.stdout)[0]
    f = int(st["f"])
    H1 = np.fromfile(hout, dtype="<i4").astype(object)
    fine = np.fromfile(fout, dtype="<i8").astype(object)
    T = oracle.exact_T(L, pnum, pbits, S_UNIT, [int(h) for h in H0])
    ok = True
    slack = Fraction(2 * L + 1, 2 ** f)
    worst_excess = Fraction(0)
    for s, t in enumerate(T):
        up = Fraction(int(fine[s]), 2 ** f)
        excess = up - t
        worst_excess = max(worst_excess, excess)
        ok &= check(excess >= 0, f"{label}: s={s} upper value below exact T H by {float(-excess)}")
        ok &= check(excess < slack, f"{label}: s={s} rounding excess {float(excess)} >= {float(slack)}")
        ok &= check(int(H1[s]) == math.ceil(up), f"{label}: s={s} integer step is not ceil of upper value")
        if not ok:
            break
    md = max(int(H1[s]) - int(H0[s]) for s in range(len(T)))
    ok &= check(int(st["max_diff"]) == md, f"{label}: reported max_diff {st['max_diff']} != {md}")
    return ok, f, worst_excess


def random_H(rng, L, kind):
    n = 2 ** (L - 1)
    if kind == "small":
        return [rng.randint(-3 * S_UNIT, 3 * S_UNIT) for _ in range(n)]
    if kind == "wide":
        return [rng.randint(-(2 ** 30) + 5, 2 ** 30 - 5) for _ in range(n)]
    if kind == "offset":
        return [1_900_000_000 + rng.randint(-1000, 1000) for _ in range(n)]
    if kind == "const":
        return [12345] * n
    raise ValueError(kind)


def exact_suite(exe, tmp, quick=False):
    rng = random.Random(7)
    probs = [(5247, 13), (1, 1), (3, 2), (1, 5), (8191, 13), (13, 4)]
    layouts = [[], ["--tile-log2", 3, "--glow", 1], ["--tile-log2", 4, "--glow", 2], ["--tile-log2", 2, "--glow", 0]]
    cases = []
    for L in ([2, 3, 4, 5] if quick else [2, 3, 4, 5, 6, 7, 8]):
        for (pnum, pbits) in (probs[:2] if quick else probs):
            for kind in ("small", "wide", "offset", "const"):
                n0s = sorted({0, max(0, L - 4), L - 1})
                n0 = n0s[rng.randrange(len(n0s))]
                lay = layouts[rng.randrange(len(layouts))]
                fmax = [] if rng.random() < 0.6 else ["--fmax", 0]
                cases.append((L, pnum, pbits, kind, ["--n0", n0] + lay + fmax))
    # Force every layout / memo split at L=6 and L=8.
    if not quick:
        for L in (6, 8):
            for n0 in range(0, L):
                for lay in layouts:
                    cases.append((L, 5247, 13, "small", ["--n0", n0] + lay))
    allok = True
    fs = []
    for (L, pnum, pbits, kind, extra) in cases:
        H0 = random_H(rng, L, kind)
        label = f"L={L} p={pnum}/2^{pbits} H={kind} {' '.join(map(str, extra))}"
        res = exact_case(exe, tmp, L, pnum, pbits, H0, extra, label)
        if res is False or (isinstance(res, tuple) and not res[0]):
            allok = False
        else:
            fs.append(res[1])
    return allok, len(cases), fs


def test_exact(exe, tmp):
    print("[exact] C++ one-step upper values vs exact rational T H")
    ok, n, fs = exact_suite(exe, tmp)
    print(f"  {n} cases, f values seen {sorted(set(fs))}, {'all pass' if ok else 'FAILURES'}")


def test_expander(exe, tmp):
    print("[expander] guarded U.V expansion vs Python integers")
    rng = np.random.default_rng(3)
    L, xbits, rank = 9, 3, 5
    nx, ny = 2 ** xbits, 2 ** (L - 1 - xbits)
    for name, lo, hi, div, want in [
        ("int64 path", -(2 ** 20), 2 ** 20, 10000, 3),
        ("int64 path, div 1", -(2 ** 13), 2 ** 13, 1, 3),
        ("int128 path", -(2 ** 31), 2 ** 31 - 1, 2 ** 35, 3),
        ("int32 overflow rejected", -(2 ** 31), 2 ** 31 - 1, 1, 1),
    ]:
        U = rng.integers(lo, hi, size=(nx, rank), endpoint=True, dtype=np.int64)
        V = rng.integers(lo, hi, size=(ny, rank), endpoint=True, dtype=np.int64)
        if "int128" in name:
            U[0, :] = -(2 ** 31)
            V[0, :] = -(2 ** 31)
        up, vp, hp = (os.path.join(tmp, n) for n in ("u.i32", "v.i32", "h.i32"))
        write_i32(up, U)
        write_i32(vp, V)
        p = run(exe, ["--L", L, "--u", up, "--v", vp, "--xbits", xbits, "--rank", rank, "--div", div,
                      "--steps", 0, "--h-out", hp])
        check(p.returncode == want, f"expander {name}: exit {p.returncode}, expected {want}: {p.stderr.strip()}")
        if want == 3 and p.returncode == 3:
            path_word = "int128" if "int128" in name else "int64"
            check(f"-> {path_word} accumulation" in p.stdout, f"expander {name}: wrong accumulation path")
            H = np.fromfile(hp, dtype="<i4")
            Ul, Vl = U.tolist(), V.tolist()
            bad = 0
            for s in range(2 ** (L - 1)):
                x, y = s % nx, s // nx
                bad += int(H[s]) != sum(a * b for a, b in zip(Ul[x], Vl[y])) // div
            check(bad == 0, f"expander {name}: {bad} mismatches")
        print(f"  {name}: exit {p.returncode}")


def test_npz(exe, tmp):
    print("[npz] extractor guards and hsample cross-check")
    rng = np.random.default_rng(4)
    L, xbits, rank = 10, 4, 6
    nx, ny = 2 ** xbits, 2 ** (L - 1 - xbits)
    U = rng.integers(-(2 ** 18), 2 ** 18, size=(nx, rank)).astype(np.int32)
    V = rng.integers(-(2 ** 18), 2 ** 18, size=(ny, rank)).astype(np.int32)
    good = os.path.join(tmp, "good.npz")
    np.savez_compressed(good, U=U, V=V, note=np.array([1], dtype=np.int64))
    out = os.path.join(tmp, "raw")
    ext = [sys.executable, "-I", os.path.join(HERE, "npz_to_raw.py")]
    common = ["--L", str(L), "--xbits", str(xbits), "--rank", str(rank), "--samples", "200"]
    p = subprocess.run(ext + [good, out] + common, capture_output=True, text=True)
    check(p.returncode == 0, f"npz extract failed: {p.stderr.strip()}")
    args = ["--L", L, "--u", os.path.join(out, "U.i32"), "--v", os.path.join(out, "V.i32"), "--xbits", xbits,
            "--rank", rank, "--steps", 0]
    p = run(exe, args + ["--hsample", os.path.join(out, "hsample.txt")])
    check(p.returncode == 3 and "agree with the expander" in p.stdout, f"hsample check did not pass: {p.stderr}")
    lines = open(os.path.join(out, "hsample.txt")).read().splitlines()
    s0, h0 = lines[5].split()
    lines[5] = f"{s0} {int(h0) + 1}"
    bad = os.path.join(tmp, "bad_sample.txt")
    open(bad, "w").write("\n".join(lines) + "\n")
    p = run(exe, args + ["--hsample", bad])
    check(p.returncode == 1 and "disagrees" in p.stderr, "tampered hsample was not rejected")
    for name, kw in [("int64 dtype", dict(U=U.astype(np.int64), V=V)),
                     ("wrong shape", dict(U=U[:-1], V=V)),
                     ("missing V", dict(U=U))]:
        path = os.path.join(tmp, "bad.npz")
        np.savez_compressed(path, **kw)
        p = subprocess.run(ext + [path, os.path.join(tmp, "raw_bad")] + common, capture_output=True, text=True)
        check(p.returncode != 0, f"npz guard did not reject {name}")
        print(f"  rejected {name}: {p.stderr.strip()[:80]}")
    p = run(exe, ["--L", L, "--u", os.path.join(out, "U.i32"), "--v", os.path.join(out, "V.i32"),
                  "--xbits", xbits + 1, "--rank", rank, "--steps", 0])
    check(p.returncode == 1, "factor file with wrong size was not rejected")


def test_controls(exe, tmp):
    print("[controls] exact stationary drift g of the window chain decides verifiability")
    rng = random.Random(11)
    for L in (2, 3, 4, 5):
        for P in (150, 168):
            g, _ = oracle.stationary_drift(L, P, 8)
            bound = math.ceil(S_UNIT * g)
            for start in ("zero", "random"):
                n = 2 ** (L - 1)
                H0 = [0] * n if start == "zero" else [rng.randint(-5 * S_UNIT, 5 * S_UNIT) for _ in range(n)]
                hin = os.path.join(tmp, "c.i32")
                write_i32(hin, H0)
                p = run(exe, ["--L", L, "--pnum", P, "--pbits", 8, "--h-in", hin, "--steps", 150])
                sts = steps_of(p.stdout)
                low = min(int(d["max_diff"]) for d in sts)
                check(low >= bound, f"controls L={L} P={P}: max_diff {low} < S g = {float(S_UNIT * g):.1f}")
                if g >= 0:
                    check(p.returncode == 3, f"controls L={L} P={P}: verified although g = {float(g):.6f} >= 0")
                else:
                    check(p.returncode == 0, f"controls L={L} P={P}: not verified in 150 steps with g = {float(g):.6f}")
                print(f"  L={L} p={P}/256 g={float(g):+.6f} start={start}: exit {p.returncode} after {len(sts)} steps,"
                      f" min max_diff {low} >= S g {float(S_UNIT * g):+.1f}")
    # Sharp threshold: neighbouring p = P/8192 on both sides of the exact sign change of g.
    for L in (3, 4, 5):
        lo, hi = 1, 8191  # g(lo) < 0 <= g(hi)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if oracle.stationary_drift(L, mid, 13)[0] < 0:
                lo = mid
            else:
                hi = mid
        for P, want in ((lo, 0), (hi, 3)):
            g, _ = oracle.stationary_drift(L, P, 13)
            hin = os.path.join(tmp, "c.i32")
            write_i32(hin, [0] * 2 ** (L - 1))
            p = run(exe, ["--L", L, "--pnum", P, "--pbits", 13, "--h-in", hin, "--steps", 400])
            sts = steps_of(p.stdout)
            low = min(int(d["max_diff"]) for d in sts)
            check(low >= math.ceil(S_UNIT * g), f"threshold L={L} P={P}: max_diff {low} < S g")
            check(p.returncode == want, f"threshold L={L} P={P}/8192 g={float(g):+.7f}: exit {p.returncode}")
            print(f"  threshold L={L} p={P}/8192 g={float(g):+.7f}: exit {p.returncode} after {len(sts)} steps,"
                  f" min max_diff {low}")


def test_mutants(cxx, bdir, tmp):
    print("[mutants] broken builds must fail the exact comparison")
    for mut, what in [(1, "floor in G transform"), (2, "floor in suffix recurrence"),
                      (3, "child 0 with two parents"), (4, "empty tail beyond window"),
                      (5, "terminal with p instead of 2p-p^2")]:
        exe = build(cxx, bdir, mut)
        before = len(FAILS)
        rng = random.Random(100 + mut)
        caught = False
        for L in (3, 4, 5, 6):
            for (pnum, pbits) in ((5247, 13), (1, 1)):
                H0 = random_H(rng, L, "wide")
                res = exact_case(exe, tmp, L, pnum, pbits, H0, ["--fmax", 0], f"mutant {mut}")
                if res is False or not res[0]:
                    caught = True
        del FAILS[before:]
        check(caught, f"mutant {mut} ({what}) was not caught")
        print(f"  mutant {mut} ({what}): {'caught' if caught else 'NOT CAUGHT'}")


def test_memory(exe):
    print("[memory] production plan")
    p = run(exe, ["--dry-run", "--threads", 256])
    m = re.search(r"peak est ([0-9.]+) GiB", p.stdout)
    check(p.returncode == 0 and m and float(m.group(1)) < 29.0, "L=32 plan not below 29 GiB")
    print("  " + [ln for ln in p.stdout.splitlines() if ln.startswith("memory")][0])
    p = run(exe, ["--dry-run", "--mem-limit-gib", 25])
    check(p.returncode == 1, "25 GiB limit was not enforced")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cxx", default=os.environ.get("CXX", "g++"))
    ap.add_argument("--only", default="")
    args = ap.parse_args()
    only = set(filter(None, args.only.split(",")))
    want = lambda name: not only or name in only  # noqa: E731
    tmp = tempfile.mkdtemp(prefix="bev_test_")
    try:
        exe = build(args.cxx, tmp, 0)
        if want("semantics"):
            test_semantics()
        if want("exact"):
            test_exact(exe, tmp)
        if want("expander"):
            test_expander(exe, tmp)
        if want("npz"):
            test_npz(exe, tmp)
        if want("controls"):
            test_controls(exe, tmp)
        if want("mutants"):
            test_mutants(args.cxx, tmp, tmp)
        if want("memory"):
            test_memory(exe)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print()
    if FAILS:
        print(f"SELFTEST FAILED: {len(FAILS)} failure(s)")
        sys.exit(1)
    print("SELFTEST PASSED")


if __name__ == "__main__":
    main()
