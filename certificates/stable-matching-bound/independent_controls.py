"""Controls for independent_verify.py.

Each negative control changes the certificate, the target or the H3 rule and
must be REJECTED, with the expected check as the first one not certified and
with a certified FAIL (a violation proved by the bounds, not a precision
shortfall). Negative controls run fail-fast, so they are cheap.

Deep controls run full verifications (each as heavy as the main run):
  positive          the unmodified certificate under the specification is ACCEPTED
  old-rule-mutant   the h_80 mutant below is ACCEPTED by the full-credit
                    (not halved) H3 rules, so its rejection comes from the
                    one-half factor of the modified H3 alone

Usage: independent_controls.py [weights.json] [--quick]
  --quick skips the deep controls. Exit status 0 when every control behaves
  as expected, 1 otherwise.
"""
from __future__ import annotations

import argparse
import copy
import os
import sys
import time
from fractions import Fraction
from typing import Callable, List, Optional, Sequence

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import independent_verify as iv  # noqa: E402


def _dec(q: Fraction, digits: int = 15) -> str:
    """Exact decimal string for a rational with at most `digits` fractional digits."""
    scaled = q * 10 ** digits
    if scaled.denominator != 1:
        raise ValueError("value is not a %d-digit decimal" % digits)
    k = scaled.numerator
    sign = "-" if k < 0 else ""
    k = abs(k)
    return f"{sign}{k // 10 ** digits}.{k % 10 ** digits:0{digits}d}"


def _h(obj: dict, i: int) -> Fraction:
    return Fraction(obj["h"][i - 1]) if not isinstance(obj["h"][i - 1], Fraction) else obj["h"][i - 1]


def set_h(i: int, value: Fraction) -> Callable[[dict], None]:
    def mutate(obj: dict) -> None:
        obj["h"][i - 1] = _dec(value)
    return mutate


def shift_h(i: int, delta: str) -> Callable[[dict], None]:
    def mutate(obj: dict) -> None:
        obj["h"][i - 1] = _dec(_h(obj, i) + Fraction(delta))
    return mutate


def set_c(value: str) -> Callable[[dict], None]:
    def mutate(obj: dict) -> None:
        obj["C"] = value
    return mutate


def shift_c(delta: str) -> Callable[[dict], None]:
    def mutate(obj: dict) -> None:
        obj["C"] = _dec(Fraction(obj["C"]) + Fraction(delta))
    return mutate


def swap_h(i: int, j: int) -> Callable[[dict], None]:
    def mutate(obj: dict) -> None:
        obj["h"][i - 1], obj["h"][j - 1] = obj["h"][j - 1], obj["h"][i - 1]
    return mutate


def set_key(key: str, value: object) -> Callable[[dict], None]:
    def mutate(obj: dict) -> None:
        obj[key] = value
    return mutate


def drop_last_h(obj: dict) -> None:
    obj["h"].pop()


def c_just_below_bound(obj: dict) -> None:
    n = obj["N"]
    bound = 2 + Fraction(4, n * (n + 3))
    scaled = bound * 10 ** 14
    obj["C"] = _dec(Fraction(scaled.numerator // scaled.denominator, 10 ** 14) - Fraction(1, 10 ** 14))


def c_breaking_boundary(obj: dict) -> None:
    # Smallest 14-digit C with C/(N(N+1)) >= h_N, so h_N > h_{N+1} fails.
    n = obj["N"]
    need = _h(obj, n) * n * (n + 1) * 10 ** 14
    obj["C"] = _dec(Fraction(-((-need.numerator) // need.denominator), 10 ** 14))


# Mutant for the one-half factor: lowering h_80 by 1e-9 violates the modified
# H3 (slack there is ~1e-7) while full-credit H3, H2 and all other checks hold.
OLD_RULE_MUTANT = shift_h(80, "-0.000000001")
FULL_CREDIT_RULES = ("full-credit", "full-c-only", "full-j-only")


class Control:
    def __init__(self, name: str, expect_check: str, mutate: Optional[Callable[[dict], None]] = None,
                 rule: str = iv.SPEC_RULE, target: Fraction = iv.SPEC_TARGET, why: str = ""):
        self.name, self.expect_check, self.mutate = name, expect_check, mutate
        self.rule, self.target, self.why = rule, target, why


NEGATIVE_CONTROLS: List[Control] = [
    # Target
    Control("target-2.7825", "target", target=Fraction("2.7825"),
            why="exp(S) ~ 2.78260 exceeds 2.7825"),
    # Old / one-orientation H3 rules on the real certificate
    Control("h3-rule-no-delta", "H3[no-delta]", rule="no-delta",
            why="H3 without delta is violated"),
    Control("h3-rule-half-c-only", "H3[half-c-only]", rule="half-c-only",
            why="one orientation (E_c term only) with half credit is violated"),
    Control("h3-rule-half-j-only", "H3[half-j-only]", rule="half-j-only",
            why="one orientation (E_j term only) with half credit is violated"),
    Control("old-rule-mutant-h80", "H3[modified]", OLD_RULE_MUTANT,
            why="h_80 - 1e-9 passes full-credit H3 but violates the halved delta"),
    # Bad tail
    Control("tail-C-below-bound", "C-bound", c_just_below_bound,
            why="C one unit in the 14th digit below 2 + 4/(N(N+3))"),
    Control("tail-C-breaks-boundary", "decreasing", c_breaking_boundary,
            why="C/(N(N+1)) >= h_N"),
    Control("tail-mass-over-target", "target", shift_c("0.00003"),
            why="C + 3e-5 adds 3.1e-7 to S, more than the 2.1e-7 margin"),
    Control("tail-M-mismatch", "input", set_key("M", 899), why="M must be 900"),
    Control("tail-h-length", "input", drop_last_h, why="h must have N entries"),
    # Bad weights
    Control("weights-h1-below-ln2", "2h1>=ln2", shift_h(1, "-0.0000000002"),
            why="2h1 - ln2 ~ 1e-10, lowered by 4e-10"),
    Control("weights-swap-50-51", "decreasing", swap_h(50, 51), why="not decreasing"),
    Control("weights-zero-hN", "positive", set_h(96, Fraction(0)), why="h_N = 0"),
    Control("weights-h1-lt-2h2", "h1>=2h2", lambda o: set_h(2, _h(o, 1) / 2 + Fraction(1, 10 ** 14))(o),
            why="h2 just above h1/2"),
    Control("weights-2h3-lt-h2", "2h3>=h2", set_h(3, Fraction("0.0779")), why="2h3 < h2"),
    Control("weights-h3-above-tenth", "h3<=1/10", set_h(3, Fraction("0.10000000000001")), why="h3 > 1/10"),
    Control("weights-5h2-gt-8h3", "5h2<=8h3", set_h(3, Fraction("0.0974")), why="8h3 < 5h2"),
    Control("weights-h46-lowered", "H2", shift_h(46, "-0.000001"), why="H2 at d=46 has slack ~1e-7"),
]


def _run(obj: dict, rule: str, target: Fraction, fail_fast: bool) -> iv.Report:
    return iv.verify_obj(copy.deepcopy(obj), rule=rule, target=target, fail_fast=fail_fast, progress=False)


def run_negative(base: dict, ctl: Control) -> bool:
    obj = copy.deepcopy(base)
    if ctl.mutate:
        ctl.mutate(obj)
    report = _run(obj, ctl.rule, ctl.target, fail_fast=True)
    first = report.first_failure()
    ok = (not report.accepted and first is not None and first.name == ctl.expect_check
          and first.status == iv.FAIL)
    seen = "%s %s" % (first.name, first.status) if first else "nothing (ACCEPTED)"
    detail = (first.detail[:110] if first else "")
    print("%-5s %-26s expect %-18s got %-24s %.1fs  %s | %s" % (
        "ok" if ok else "BAD", ctl.name, ctl.expect_check, seen, report.seconds, ctl.why, detail))
    return ok


def run_deep(base: dict) -> bool:
    all_ok = True
    report = _run(base, iv.SPEC_RULE, iv.SPEC_TARGET, fail_fast=False)
    ok = report.accepted
    all_ok &= ok
    print("%-5s %-26s expect ACCEPT  got %s  %.1fs" % (
        "ok" if ok else "BAD", "positive", "ACCEPT" if report.accepted else "REJECT", report.seconds))
    if not ok:
        iv.print_report(report)
    mutant = copy.deepcopy(base)
    OLD_RULE_MUTANT(mutant)
    for rule in FULL_CREDIT_RULES:
        report = _run(mutant, rule, iv.SPEC_TARGET, fail_fast=False)
        ok = report.accepted
        all_ok &= ok
        print("%-5s %-26s expect ACCEPT  got %s  %.1fs" % (
            "ok" if ok else "BAD", "old-rule-mutant-h80[%s]" % rule,
            "ACCEPT" if report.accepted else "REJECT", report.seconds))
        if not ok:
            iv.print_report(report)
    return all_ok


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Controls for independent_verify.py")
    ap.add_argument("certificate", nargs="?", default="weights.json")
    ap.add_argument("--quick", action="store_true", help="skip the deep (full-verification) controls")
    args = ap.parse_args(argv)
    with open(args.certificate, "r", encoding="utf-8") as fh:
        base = iv.parse_certificate_text(fh.read())
    started = time.time()
    print("negative controls (each must be REJECTED at the expected check with a certified FAIL)")
    results = [run_negative(base, ctl) for ctl in NEGATIVE_CONTROLS]
    if not args.quick:
        print("deep controls (full verifications)")
        results.append(run_deep(base))
    ok = all(results)
    print("CONTROLS: %s  (%d negative%s, %.1fs)" % (
        "ALL AS EXPECTED" if ok else "UNEXPECTED RESULT", len(NEGATIVE_CONTROLS),
        "" if args.quick else " + deep", time.time() - started))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
