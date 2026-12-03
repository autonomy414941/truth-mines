#!/usr/bin/env python3
"""Microscopic self-tests: colony_verifier against the exact Python reference.

usage: python3 tests/run_selftests.py --bin ./colony_verifier [--skip-mc]

For every case the runner checks that
  1. the C++ integer equals the Python replica of the rounding scheme (bit-exact),
  2. the C++ integer is >= S * V_exact (exact Fraction comparison),
  3. for S >= 1e9 the slack (integer/S - V_exact) is below 1e-6,
  4. the printed decimal is a ceiling of integer/S,
  5. the verdict and exit code agree with integer < S, and with V_exact for the
     designated positive and negative controls,
  6. the dumped per-level weights equal exact Fraction ceilings.
It also checks thread/block-size determinism, guard and usage exit codes, and
(unless --skip-mc) compares V_exact with a Monte Carlo simulation of
first-passage growth with Exp(1) edge weights.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "reference"))
import colony_reference as ref  # noqa: E402

DEFAULT_SCALE = 10 ** 12

# expect: True = must verify (V_exact < 1), False = must not verify (V_exact >= 1).
CASES = [
    dict(name="h1_line", L=1, R=2, H=1, D=2, theta="1", s="3/2"),
    dict(name="h3_d2", L=1, R=2, H=3, D=2, theta="2", s="5/4"),
    dict(name="seed_fill_left", L=2, R=1, H=3, D=2, theta="1", s="1"),
    dict(name="window_out_left_d3", L=0, R=2, H=3, D=3, theta="3/2", s="6/5"),
    dict(name="window_out_left_d4", L=1, R=2, H=1, D=4, theta="1/2", s="7/5"),
    dict(name="d1_window", L=1, R=2, H=3, D=1, theta="2", s="4/3"),
    dict(name="east_edge_at_seed", L=1, R=0, H=3, D=2, theta="2", s="3/2"),
    dict(name="h5_short", L=0, R=1, H=5, D=2, theta="3", s="11/10"),
    dict(name="h7_single_column", L=0, R=0, H=7, D=2, theta="1", s="5/4"),
    dict(name="d3_line", L=2, R=3, H=1, D=3, theta="2", s="4/3"),
    dict(name="decimal_inputs", L=1, R=1, H=3, D=3, theta="1.5", s="1.15"),
    dict(name="coarse_scale", L=1, R=2, H=3, D=2, theta="2", s="5/4", scale=1000),
    dict(name="positive_control", L=1, R=1, H=3, D=2, theta="6", s="6/5", expect=True),
    # Forced failure: the east exit of cell (1,0) alone contributes
    # s^2 * E[exp(-theta*(T+w))] >= 9 * (1/2) * (1/2) > 1, because T <= Exp(1).
    # Equivalently log(3)/1 > 1 >= mu, so no correct verifier may accept it.
    dict(name="negative_control_high_s", L=1, R=1, H=3, D=2, theta="1", s="3", expect=False),
    # Hand-derived closed forms (theta = 1, s = 2), independent of both programs.
    # Single cell: V = (s + 1/s + 2)/(1+theta) = 9/4.
    dict(name="hand_single_cell", L=0, R=0, H=1, D=2, theta="1", s="2", exact="9/4"),
    # Row of three cells, each step an advance:
    # V = b0/2 + b1/4 + b2/8 with b0 = 1/s+2, b1 = 2s, b2 = s^3+2s^2  ->  17/4.
    dict(name="hand_row_of_three", L=0, R=2, H=1, D=2, theta="1", s="2", exact="17/4"),
    # Seed fill covers (-1,0) at time 0 (D=1): V = B(box)/2 = (5/4 + 4)/2 = 21/8.
    dict(name="hand_seed_fill_d1", L=1, R=0, H=1, D=1, theta="1", s="2", exact="21/8"),
    # Same box with D=2: no seed fill, one west edge: V = (4/2 + 21/8)/2 = 37/16.
    dict(name="hand_no_seed_fill_d2", L=1, R=0, H=1, D=2, theta="1", s="2", exact="37/16"),
    # Column of three cells: E[exp(-T_top)] = (2/3)(3/4) = 1/2,
    # V = (5/2 + 2 * 7/2 * 1/2)/2 = 3.
    dict(name="hand_column_of_three", L=0, R=0, H=3, D=1, theta="1", s="2", exact="3"),
]

DETERMINISM = ["h3_d2", "h7_single_column", "window_out_left_d3"]
MC_CASES = [("positive_control", 20000), ("h3_d2", 20000)]


class Failures:
    def __init__(self):
        self.items = []

    def check(self, ok: bool, label: str, detail: str = ""):
        status = "ok  " if ok else "FAIL"
        print(f"  [{status}] {label}{(': ' + detail) if detail and not ok else ''}")
        if not ok:
            self.items.append(f"{label}: {detail}")


def cli_args(binary: str, case: dict, extra=()):
    return [
        binary,
        "--L", str(case["L"]), "--R", str(case["R"]),
        "--H", str(case["H"]), "--D", str(case["D"]),
        "--theta", case["theta"], "--s", case["s"],
        "--scale", str(case.get("scale", DEFAULT_SCALE)),
        "--quiet", *extra,
    ]


def run(binary: str, case: dict, extra=()):
    proc = subprocess.run(cli_args(binary, case, extra), capture_output=True, text=True, timeout=300)
    out = None
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if lines:
        try:
            out = json.loads(lines[-1])
        except json.JSONDecodeError:
            out = None
    return proc, out


def decimal_to_fraction(text: str) -> Fraction:
    return Fraction(text)


def check_case(binary: str, case: dict, fails: Failures):
    print(f"case {case['name']}: L={case['L']} R={case['R']} H={case['H']} D={case['D']} "
          f"theta={case['theta']} s={case['s']}")
    S = case.get("scale", DEFAULT_SCALE)
    box = ref.Box(case["L"], case["R"], case["H"], case["D"])
    theta, s = Fraction(case["theta"]), Fraction(case["s"])
    exact = ref.exact_value(box, theta, s)
    replica = ref.scheme_value(box, theta, s, S)
    levels, terminal = ref.scheme_weights(box, theta, s, S)
    print(f"  exact V(seed) = {float(exact):.15g}")
    if "exact" in case:
        fails.check(exact == Fraction(case["exact"]), "reference equals the hand-derived value",
                    f"reference={exact} hand={case['exact']}")

    with tempfile.TemporaryDirectory() as tmp:
        dump_path = str(Path(tmp) / "weights.json")
        proc, out = run(binary, case, ("--dump-weights", dump_path))
        fails.check(out is not None, "stdout carries one JSON result", proc.stderr.strip())
        if out is None:
            return
        try:
            with open(dump_path) as fh:
                dump = json.load(fh)
        except (OSError, json.JSONDecodeError) as exc:
            dump = None
            fails.check(False, "weights dump readable", str(exc))

    W = out["V_upper_scaled"]
    fails.check(out["theta"] == f"{theta.numerator}/{theta.denominator}", "theta parsed exactly", out["theta"])
    fails.check(out["s"] == f"{s.numerator}/{s.denominator}", "s parsed exactly", out["s"])
    fails.check(W == replica, "C++ integer equals Python replica", f"cpp={W} replica={replica}")
    fails.check(Fraction(W) >= S * exact, "upper bound: integer >= S*V_exact",
                f"cpp={W} S*V={float(S * exact)}")
    if S >= 10 ** 9:
        slack = Fraction(W, S) - exact
        fails.check(slack <= Fraction(1, 10 ** 6), "rounding slack below 1e-6", f"slack={float(slack)}")
    dec = decimal_to_fraction(out["V_upper_ceil12"])
    fails.check(Fraction(W, S) <= dec <= Fraction(W, S) + Fraction(1, 10 ** 12), "printed decimal is a ceiling",
                out["V_upper_ceil12"])
    verified = W < S
    fails.check(out["verified"] == verified, "verdict equals (integer < S)", str(out["verified"]))
    fails.check(proc.returncode == (0 if verified else 1), "exit code matches verdict", str(proc.returncode))
    if "expect" in case:
        fails.check((exact < 1) == case["expect"], "control: exact value on the expected side of 1",
                    f"V_exact={float(exact)}")
        fails.check(out["verified"] == case["expect"], "control: verdict as expected", str(out["verified"]))
    if dump is not None:
        fails.check(dump["terminal"] == terminal, "terminal weight exact", f"{dump['terminal']} vs {terminal}")
        same = len(dump["levels"]) == len(levels)
        bad = None
        for got, want in zip(dump["levels"], levels):
            for key in ("k", "e", "jmin", "left_filled", "fill", "cell"):
                if got[key] != want[key]:
                    same = False
                    bad = f"level {want['k']} key {key}: {got[key]} vs {want[key]}"
                    break
            if bad:
                break
        fails.check(same, "per-level weights equal exact ceilings", bad or "level count differs")


def check_determinism(binary: str, fails: Failures):
    print("determinism across threads and block sizes")
    for name in DETERMINISM:
        case = next(c for c in CASES if c["name"] == name)
        results = []
        for extra in ((), ("--threads", "1", "--lo-bits", "0"), ("--threads", "4", "--lo-bits", "2"),
                      ("--threads", "3", "--lo-bits", str(case["H"] * case["D"]))):
            _, out = run(binary, case, extra)
            results.append(None if out is None else (out["V_upper_scaled"], out["checksum"]))
        fails.check(all(r is not None and r == results[0] for r in results), f"{name} identical", str(results))


def check_exit_codes(binary: str, fails: Failures):
    print("guards and usage errors")
    base = dict(L=1, R=1, H=3, D=2, theta="1", s="3")
    proc, _ = run(binary, dict(base, scale="15e18"))
    fails.check(proc.returncode == 3, "oversized scale trips the weight guard (exit 3)", str(proc.returncode))
    for label, case in (("even H", dict(base, H=4)), ("s < 1", dict(base, s="1/2")),
                        ("theta = 0", dict(base, theta="0")), ("D = 0", dict(base, D=0))):
        proc, _ = run(binary, case)
        fails.check(proc.returncode == 2, f"usage error for {label} (exit 2)", str(proc.returncode))


def check_monte_carlo(fails: Failures):
    print("Monte Carlo of first-passage growth versus the exact recursion")
    for name, samples in MC_CASES:
        case = next(c for c in CASES if c["name"] == name)
        box = ref.Box(case["L"], case["R"], case["H"], case["D"])
        theta, s = Fraction(case["theta"]), Fraction(case["s"])
        exact = float(ref.exact_value(box, theta, s))
        mean, se = ref.monte_carlo(box, theta, s, samples, seed=20261203)
        fails.check(abs(mean - exact) <= 5 * se, f"{name}: |MC - exact| <= 5 SE",
                    f"mc={mean:.6g} se={se:.2g} exact={exact:.6g}")


def main():
    ap = argparse.ArgumentParser(description="colony_verifier self-tests")
    ap.add_argument("--bin", required=True, help="path to the compiled colony_verifier")
    ap.add_argument("--skip-mc", action="store_true", help="skip the Monte Carlo check")
    args = ap.parse_args()
    fails = Failures()
    for case in CASES:
        check_case(args.bin, case, fails)
    check_determinism(args.bin, fails)
    check_exit_codes(args.bin, fails)
    if not args.skip_mc:
        check_monte_carlo(fails)
    print()
    if fails.items:
        print(f"{len(fails.items)} check(s) failed:")
        for item in fails.items:
            print(f"  - {item}")
        sys.exit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
