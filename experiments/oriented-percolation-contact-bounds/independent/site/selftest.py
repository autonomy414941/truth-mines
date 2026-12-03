#!/usr/bin/env python3
"""Tiny selftests for verify_site_drift.py: exact-oracle comparisons, language and
sufficiency checks, certificate controls and mutations, and code mutants.

Usage:  python3 selftest.py            # full tiny battery (about a minute)
        python3 selftest.py --no-mutants
"""

import argparse
import os
import random
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import oracle  # noqa: E402

VERIFIER = os.path.join(HERE, "verify_site_drift.py")
WORK = os.path.join(HERE, ".selftest")


class Battery:
    def __init__(self, verifier, quiet=False):
        self.verifier = verifier
        self.failures = []
        self.passed = 0
        self.quiet = quiet

    def check(self, cond, msg):
        if cond:
            self.passed += 1
        else:
            self.failures.append(msg)
            if not self.quiet:
                print(f"  FAIL: {msg}")

    def run(self, args):
        r = subprocess.run([sys.executable, "-I", self.verifier] + args, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr


def p_frac(text):
    num, den = text.split("/")
    return Fraction(int(num), int(den))


def write_cert(path, masks, H, lines=None):
    with open(path, "w") as fh:
        if lines is None:
            lines = [str(H[m]) for m in masks]
        fh.write("".join(x + "\n" for x in lines))


def read_dump(path):
    with open(path) as fh:
        header = fh.readline().split()
        K = int(header[-1].split("=")[1])
        bounds = {}
        for line in fh:
            m, b = line.split()
            bounds[int(m)] = int(b)
    return K, bounds


_ORACLE_CACHE = {}


def exact_case(L, ptext, seed, scale):
    key = (L, ptext, seed, scale)
    if key not in _ORACLE_CACHE:
        rng = random.Random(seed)
        masks = oracle.masks_by_construction(L)
        H = {m: rng.randint(-scale, scale) for m in masks}
        _ORACLE_CACHE[key] = (masks, H, oracle.exact_drifts(L, p_frac(ptext), H))
    return _ORACLE_CACHE[key]


def compare_bounds(bt, L, ptext, masks, H, exact, tag):
    cert = os.path.join(WORK, f"cert_{tag}.txt")
    write_cert(cert, masks, H)
    for sign in ("neg", "pos"):
        dump = os.path.join(WORK, f"dump_{tag}_{sign}.txt")
        code, out = bt.run(["--L", str(L), "--p", ptext, "--cert", cert, "--sign", sign, "--dump", dump])
        if code not in (0, 1) or not os.path.exists(dump):
            bt.check(False, f"{tag} {sign}: verifier error: {out.strip()[-200:]}")
            continue
        K, bounds = read_dump(dump)
        os.remove(dump)
        bt.check(sorted(bounds) == masks, f"{tag} {sign}: dumped rows differ from oracle masks")
        tol = 2 * L + 2
        worst_side, worst_gap = 0, 0
        for m in masks:
            if m not in bounds:
                continue
            ex = exact[m] * K
            gap = (bounds[m] - ex) if sign == "neg" else (ex - bounds[m])
            if gap < 0:
                worst_side += 1
            worst_gap = max(worst_gap, gap)
        bt.check(worst_side == 0, f"{tag} {sign}: {worst_side} rows bound on the wrong side of the exact drift")
        bt.check(worst_gap < tol, f"{tag} {sign}: bound looser than {tol}/K (gap {float(worst_gap):.3g})")
        if sign == "neg":
            certified_by_bounds = max(bounds.values()) < 0
            truly_holds = max(exact.values()) < 0
        else:
            certified_by_bounds = min(bounds.values()) > 0
            truly_holds = min(exact.values()) > 0
        bt.check(code == (0 if certified_by_bounds else 1), f"{tag} {sign}: exit {code} disagrees with its own dump")
        bt.check(truly_holds or code == 1, f"{tag} {sign}: UNSOUND, certified a drift sign that is false")


EXACT_CASES = [
    (1, "2/3", 1, 5 * 10**9), (1, "7001/10000", 2, 5 * 10**9), (2, "1/2", 3, 5 * 10**9),
    (3, "7001/10000", 4, 5 * 10**9), (4, "3/5", 5, 5 * 10**9), (5, "7001/10000", 6, 5 * 10**9),
    (6, "9/10", 7, 5 * 10**9), (7, "7001/10000", 8, 5 * 10**9), (8, "1/3", 9, 5 * 10**9),
    (5, "7001/10000", 10, 2 * 10**13), (6, "2/3", 11, 3),
]
MUTANT_EXACT_CASES = [(1, "7001/10000", 2, 5 * 10**9), (3, "7001/10000", 4, 5 * 10**9),
                      (5, "7001/10000", 6, 5 * 10**9), (7, "7001/10000", 8, 5 * 10**9)]


def test_language(bt, max_L=12):
    for L in range(1, max_L + 1):
        cons = oracle.masks_by_construction(L)
        pred = oracle.masks_by_predicate(L)
        bt.check(cons == pred, f"L={L}: OR images != 010-free predicate set")
        code, out = bt.run(["--L", str(L), "--p", "1/2", "--list-masks"])
        listed = [int(x) for x in out.split()] if code == 0 else None
        bt.check(listed == cons, f"L={L}: verifier mask list differs from oracle")
        if L >= 2:
            bt.check(all((m & 3) == 3 for m in cons), f"L={L}: some mask lacks w0=w1=1")
        if L >= 4:
            bt.check(any((m >> (L - 1)) & 1 and not (m >> (L - 2)) & 1 for m in cons),
                     f"L={L}: no mask with a terminal single 1")


def test_counts(bt):
    # transfer-matrix count of 010-free rooted masks, computed here independently
    def count(L):
        if L == 1:
            return 1
        st = {(1, 1): 1}
        for _ in range(L - 2):
            nx = {}
            for (x, y), c in st.items():
                for z in (0, 1):
                    if (x, y, z) != (0, 1, 0):
                        nx[(y, z)] = nx.get((y, z), 0) + c
            st = nx
        return sum(st.values())
    for L in (13, 16, 20):
        code, out = bt.run(["--L", str(L), "--p", "1/2", "--count"])
        bt.check(code == 0 and int(out.split()[0]) == count(L), f"L={L}: verifier count != independent count")
    bt.check(count(29) == 4983377, "count(29) != 4983377")


def test_sufficiency(bt):
    for L in range(1, 7):
        for ptext in ("3/5", "7001/10000"):
            bad = oracle.sufficiency_violations(L, p_frac(ptext))
            bt.check(not bad, f"L={L} p={ptext}: rows with equal masks have different laws: {bad[:2]}")


def test_exact(bt, cases):
    for L, ptext, seed, scale in cases:
        masks, H, exact = exact_case(L, ptext, seed, scale)
        compare_bounds(bt, L, ptext, masks, H, exact, f"L{L}_p{ptext.replace('/', '_')}_s{seed}")


def test_moments(bt):
    L, ptext = 12, "7001/10000"
    terms = [(i, i, 10**9 * (i + 1) * (-1) ** i) for i in range(L)]
    terms += [(1, 2, 7 * 10**9), (2, 3, -5 * 10**9), (3, 9, 11 * 10**9), (5, 6, 3 * 10**9),
              (10, 11, -13 * 10**9), (4, 11, 2 * 10**9), (7, 8, 17 * 10**9), (0, 6, -10**9)]
    exact = oracle.moment_drifts(L, p_frac(ptext), terms)
    masks = sorted(exact)
    H = {m: sum(c * ((m >> i) & 1) * ((m >> k) & 1) for i, k, c in terms) for m in masks}
    compare_bounds(bt, L, ptext, masks, H, exact, "moments_L12")


def test_certificates(bt):
    cert = os.path.join(WORK, "cert.txt")
    # negative-drift certificate where H = 0 fails, its controls and its mutations
    L, ptext = 6, "27/40"
    H, gamma, stay = oracle.poisson_certificate(L, p_frac(ptext))
    masks = oracle.masks_by_construction(L)
    bt.check(gamma < -1e-3, f"Poisson gamma at L={L} p={ptext} is {gamma}, expected negative")
    base = ["--L", str(L), "--p", ptext, "--cert", cert]
    write_cert(cert, masks, H)
    bt.check(bt.run(base)[0] == 0, "valid negative certificate not accepted")
    bt.check(bt.run(base + ["--sign", "pos"])[0] == 1, "negative certificate accepted as positive")
    shifted = {m: v + 123456789 for m, v in H.items()}
    write_cert(cert, masks, shifted)
    bt.check(bt.run(base)[0] == 0, "constant offset changed the verdict")
    rng = random.Random(42)
    jitter = {m: v + rng.choice((-1, 1)) for m, v in H.items()}
    write_cert(cert, masks, jitter)
    bt.check(bt.run(base)[0] == 0, "one-unit jitter changed the verdict")
    lines = [str(H[m]) for m in masks]
    malformed = {
        "missing last line": lines[:-1],
        "extra line": lines + ["0"],
        "decimal point": lines[:3] + ["1.5"] + lines[4:],
        "leading space": lines[:2] + [" " + lines[2]] + lines[3:],
        "empty line": lines[:2] + [""] + lines[3:],
        "hex": lines[:1] + ["0x10"] + lines[2:],
    }
    for name, mlines in malformed.items():
        write_cert(cert, masks, None, mlines)
        bt.check(bt.run(base)[0] == 2, f"malformed certificate ({name}) not rejected")
    for idx in (0, len(masks) // 2, len(masks) - 1):
        m = masks[idx]
        bump = int(2 * abs(gamma) / (1 - stay[m]) * 10**9) + 10**6
        mut = dict(H)
        mut[m] -= bump
        write_cert(cert, masks, mut)
        bt.check(bt.run(base)[0] == 1, f"lowering H at mask {m} by {bump} not rejected")
    tip_last = sorted(masks, key=lambda m: int(format(m, f"0{L}b")[::-1], 2))
    for name, mut in (("negated", {m: -v for m, v in H.items()}),
                      ("reversed order", dict(zip(masks, reversed([H[m] for m in masks])))),
                      ("ordered with bit 0 as far end", {m: H[tip_last[i]] for i, m in enumerate(masks)})):
        if mut == H:
            continue
        write_cert(cert, masks, mut)
        bt.check(bt.run(base)[0] == 1, f"mutated certificate ({name}) not rejected")
    bt.check(bt.run(["--L", str(L), "--p", ptext, "--zero-cert"])[0] == 1,
             f"zero certificate accepted at p={ptext}")
    for big in (10**17, 2**60):
        write_cert(cert, masks, {m: big for m in masks})
        bt.check(bt.run(base)[0] == 2, f"out-of-range certificate (|H| = {big}) not rejected as input error")
    # positive-drift control
    L, ptext = 6, "4/5"
    H, gamma, _ = oracle.poisson_certificate(L, p_frac(ptext))
    masks = oracle.masks_by_construction(L)
    write_cert(cert, masks, H)
    base = ["--L", str(L), "--p", ptext, "--cert", cert]
    bt.check(gamma > 1e-3, f"Poisson gamma at p=4/5 is {gamma}, expected positive")
    bt.check(bt.run(base + ["--sign", "pos"])[0] == 0, "valid positive certificate not accepted")
    bt.check(bt.run(base)[0] == 1, "positive certificate accepted as negative")
    # a tighter negative case near the L=8 threshold region
    L, ptext = 8, "13/20"
    H, gamma, _ = oracle.poisson_certificate(L, p_frac(ptext))
    masks = oracle.masks_by_construction(L)
    write_cert(cert, masks, H)
    bt.check(bt.run(["--L", str(L), "--p", ptext, "--cert", cert])[0] == 0,
             f"valid L=8 certificate (gamma={gamma:.4g}) not accepted")
    # L = 1: drift is exactly 1 - 2(1-p)/p, zero at p = 2/3
    write_cert(cert, [1], {1: 0})
    for ptext, sign, want in (("2/3", "neg", 1), ("2/3", "pos", 1), ("13/20", "neg", 0), ("7/10", "pos", 0)):
        bt.check(bt.run(["--L", "1", "--p", ptext, "--cert", cert, "--sign", sign])[0] == want,
                 f"L=1 p={ptext} sign={sign}: expected exit {want}")


def test_mutate_tool(bt):
    """The remote negative controls, rehearsed at L=8 near its threshold."""
    L, ptext = 8, "17/25"
    H, gamma, _ = oracle.poisson_certificate(L, p_frac(ptext))
    masks = oracle.masks_by_construction(L)
    cert, mut = os.path.join(WORK, "cert_tool.txt"), os.path.join(WORK, "cert_tool_mut.txt")
    write_cert(cert, masks, H)
    code, out = bt.run(["--L", str(L), "--p", ptext, "--cert", cert])
    bt.check(code == 0, f"L=8 p={ptext} certificate (gamma={gamma:.4g}) not accepted")
    worst = int(out.split("worst row: mask=")[1].split()[0]) if "worst row: mask=" in out else masks[-1]
    tool = os.path.join(HERE, "mutate_cert.py")
    plans = [(["--kind", "drop-last"], 2), (["--kind", "extra-line"], 2), (["--kind", "negate"], 1),
             (["--kind", "reverse"], 1), (["--kind", "bump-mask", "--L", str(L), "--mask", str(worst)], 1),
             (["--kind", "bump-mask", "--L", str(L), "--mask", str(masks[-1])], 1)]
    for extra, want in plans:
        r = subprocess.run([sys.executable, "-I", tool, "--cert", cert, "--out", mut] + extra, capture_output=True)
        bt.check(r.returncode == 0, f"mutate_cert {extra} failed to run")
        got = bt.run(["--L", str(L), "--p", ptext, "--cert", mut])[0]
        bt.check(got == want, f"mutate_cert {extra}: verifier exit {got}, expected {want}")
    bt.check(bt.run(["--L", str(L), "--p", ptext, "--cert", cert, "--sign", "pos"])[0] == 1,
             "negative certificate accepted with --sign pos")


def full_battery(verifier, quiet=False):
    bt = Battery(verifier, quiet)
    for name, fn in (("language", test_language), ("counts", test_counts),
                     ("sufficiency", test_sufficiency),
                     ("exact oracle", lambda b: test_exact(b, EXACT_CASES)),
                     ("moment oracle L=12", test_moments), ("certificates", test_certificates),
                     ("mutate tool (remote controls rehearsal)", test_mutate_tool)):
        before = len(bt.failures)
        if not quiet:
            print(f"[{name}]", flush=True)
        fn(bt)
        if not quiet:
            print(f"  {'ok' if len(bt.failures) == before else 'FAILED'}")
    return bt


def mutant_battery(verifier):
    bt = Battery(verifier, quiet=True)
    test_language(bt, max_L=7)
    test_exact(bt, MUTANT_EXACT_CASES)
    cert = os.path.join(WORK, "cert_mut.txt")
    L, ptext = 6, "27/40"
    H, _, _ = oracle.poisson_certificate(L, p_frac(ptext))
    write_cert(cert, oracle.masks_by_construction(L), H)
    bt.check(bt.run(["--L", str(L), "--p", ptext, "--cert", cert])[0] == 0, "valid certificate not accepted")
    return bt


MUTANTS = [
    ("geometric tail mean 1/p", "rdiv_int(-2 * K * (Q - P), P, up)", "rdiv_int(-2 * K * Q, P, up)"),
    ("no +1 in shift", "out[s:s + m] = K + V - H[s:s + m] * S", "out[s:s + m] = V - H[s:s + m] * S"),
    ("rounding direction flipped", "rdiv(P * T[rank] + (Q - P) * Vm, Q, up)", "rdiv(P * T[rank] + (Q - P) * Vm, Q, not up)"),
    ("carry ignored", "key0 = (pi | (c << k)) << 1", "key0 = (pi | (0 << k)) << 1"),
    ("no thinning", "Znew[s:e, :a_n] = Z0[:, :a_n]", "Znew[s:e, :a_n] = Z1[:, :a_n]"),
    ("success prob swapped", "rdiv(P * Z1 + (Q - P) * Z0, Q, up)", "rdiv((Q - P) * Z1 + P * Z0, Q, up)"),
    ("disabled column costs nothing", "Vm = V - two_k", "Vm = V - two_k * (W[:, j] == 1)"),
    ("first success weight swapped", "rdiv(P * T[rank] + (Q - P) * Vm, Q, up)", "rdiv((Q - P) * T[rank] + P * Vm, Q, up)"),
    ("OR replaced by copy", "child_b0 = (pi | (c << k)) << 1", "child_b0 = (pi | (0 << k)) << 1"),
    ("window off by one", "rank += coef_a[t] * W[:, j + t]", "rank += coef_a[t] * W[:, j + t - 1]"),
    ("tail uses wrong column", "t_full = int(T[ones_rank])", "t_full = int(T[ones_rank - 1])"),
    ("10-block skip dropped", "Znew[s:e, a_n:a_n1] = Z0[:, a_n + b_n:]", "Znew[s:e, a_n:a_n1] = Z0[:, a_n:a_n1]"),
    ("H unscaled in drift", "out[s:s + m] = K + V - H[s:s + m] * S", "out[s:s + m] = K + V - H[s:s + m]"),
    ("masks in descending order", "masks = np.unique(levels[L - 1] >> 1)", "masks = np.unique(levels[L - 1] >> 1)[::-1]"),
]


def run_mutants():
    with open(VERIFIER) as fh:
        src = fh.read()
    killed = []
    for name, old, new in MUTANTS:
        if src.count(old) != 1:
            print(f"  mutant '{name}': anchor not unique ({src.count(old)}), SKIPPED")
            killed.append(False)
            continue
        path = os.path.join(WORK, "mutant.py")
        with open(path, "w") as fh:
            fh.write(src.replace(old, new))
        bt = mutant_battery(path)
        status = "killed" if bt.failures else "SURVIVED"
        print(f"  mutant '{name}': {status} ({len(bt.failures)} failing checks)", flush=True)
        killed.append(bool(bt.failures))
    return killed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-mutants", action="store_true")
    args = ap.parse_args()
    os.makedirs(WORK, exist_ok=True)
    bt = full_battery(VERIFIER)
    print(f"battery: {bt.passed} checks passed, {len(bt.failures)} failed")
    ok = not bt.failures
    if not args.no_mutants:
        print("[code mutants]")
        killed = run_mutants()
        print(f"mutants killed: {sum(killed)}/{len(killed)}")
        ok = ok and all(killed)
    print("SELFTEST: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
