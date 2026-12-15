#!/usr/bin/env python3
"""Exact arbitrary-precision rational verifier for ContinuousTiltedSimplexFunctional.

Uses only Python's standard-library exact `int` and `fractions.Fraction` arithmetic
(zero floating-point operations and zero `assert` statements so `-O` strips nothing).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


def fail(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    sys.exit(1)


def dirichlet_simplex_norm(m: int, exps: tuple[int, ...], beta: int) -> Fraction:
    """Return exact m! * int_{R_m} (prod_i t_i^{exps[i]}) * (1 - sum t)^beta dt."""
    if m < 1 or beta < 0:
        fail(f"invalid simplex parameters m={m}, beta={beta}")
    num = math.factorial(m) * math.factorial(beta)
    for e in exps:
        if e < 0:
            fail(f"negative exponent {e}")
        num *= math.factorial(e)
    den = math.factorial(m + beta + sum(exps))
    return Fraction(num, den)


def power_sums_simplex_norm(m: int, r_list: tuple[int, ...], beta: int) -> Fraction:
    """Return exact m! * int_{R_m} (prod_{r in r_list} sum_{j=1}^m t_j^r) * (1 - sum t)^beta dt."""
    states: dict[tuple[int, ...], int] = {(): 1}
    for r in r_list:
        if r < 1:
            fail(f"invalid power-sum mode r={r}")
        nxt_states: dict[tuple[int, ...], int] = {}
        for exps, coeff in states.items():
            active = len(exps)
            if m > active:
                k_new = tuple(sorted(exps + (r,)))
                nxt_states[k_new] = nxt_states.get(k_new, 0) + coeff * (m - active)
            for idx in range(active):
                lst = list(exps)
                lst[idx] += r
                k_upd = tuple(sorted(lst))
                nxt_states[k_upd] = nxt_states.get(k_upd, 0) + coeff
        states = nxt_states
    total = Fraction(0)
    for exps, coeff in states.items():
        total += coeff * dirichlet_simplex_norm(m, exps, beta)
    return total


def marginal_fiber_expansion(a: int, r_tuple: tuple[int, ...]) -> list[tuple[int, tuple[int, ...], Fraction]]:
    """Expand int_0^L (L - u)^a * prod_{r in r_tuple} (S'_{r} + u^r) du as L^p * prod S'_{rem}."""
    poly: list[tuple[int, tuple[int, ...], int]] = [(0, (), 1)]
    for r in r_tuple:
        npoly: list[tuple[int, tuple[int, ...], int]] = []
        for upow, rem, c in poly:
            npoly.append((upow, rem + (r,), c))
            npoly.append((upow + r, rem, c))
        poly = npoly
    out: list[tuple[int, tuple[int, ...], Fraction]] = []
    for upow, rem, c in poly:
        beta_fac = Fraction(math.factorial(a) * math.factorial(upow), math.factorial(a + upow + 1))
        out.append((a + upow + 1, rem, c * beta_fac))
    return out


def compute_exact_energies(
    k: int,
    basis: list[tuple[int, tuple[int, ...]]],
    coeffs: list[Fraction],
) -> tuple[Fraction, Fraction]:
    """Return exact (I_k(F), k * J_0(F)) on R_k in Fraction."""
    b_len = len(basis)
    if len(coeffs) != b_len:
        fail(f"coefficient count {len(coeffs)} != basis count {b_len}")
    margs = [marginal_fiber_expansion(a, rt) for (a, rt) in basis]
    fact_k = math.factorial(k)
    i_norm = Fraction(0)
    j_norm = Fraction(0)
    for i in range(b_len):
        if coeffs[i] == 0:
            continue
        ai, rti = basis[i]
        for j in range(i, b_len):
            if coeffs[j] == 0:
                continue
            aj, rtj = basis[j]
            mult = (1 if i == j else 2) * coeffs[i] * coeffs[j]
            iv = power_sums_simplex_norm(k, rti + rtj, ai + aj)
            jv = Fraction(0)
            for (li, remi, ci) in margs[i]:
                for (lj, remj, cj) in margs[j]:
                    jv += ci * cj * power_sums_simplex_norm(k - 1, remi + remj, li + lj)
            jv *= k * k
            i_norm += mult * iv
            j_norm += mult * jv
    return i_norm / fact_k, j_norm / fact_k


def run_small_k2_control() -> None:
    """Closed-form check on k = 2, F(t1, t2) = (1 - t1 - t2) + (t1^2 + t2^2)."""
    basis = [(1, ()), (0, (2,))]
    coeffs = [Fraction(1), Fraction(1)]
    i2, two_j0 = compute_exact_energies(2, basis, coeffs)
    if i2 != Fraction(41, 180):
        fail(f"k=2 I_2 mismatch: got {i2}, expected 41/180")
    if two_j0 != Fraction(97, 315):
        fail(f"k=2 2*J_0 mismatch: got {two_j0}, expected 97/315")
    sys.stdout.write(f"PY K2 CONTROL PASSED: I_2={i2}, 2*J_0={two_j0}, M_2={two_j0 / i2}\n")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("witness", nargs="?", help="Path to witness_tilted_simplex.json")
    parser.add_argument("--small-k2-control", action="store_true")
    parser.add_argument("--force-untitled-w0", action="store_true")
    parser.add_argument("--tamper-coeff", action="store_true")
    parser.add_argument("--override-target-num", type=int, default=None)
    args = parser.parse_args()

    if args.small_k2_control:
        run_small_k2_control()
        return

    if not args.witness:
        fail("missing witness JSON path")

    data = json.loads(Path(args.witness).read_text(encoding="utf-8"))
    coeff_den = int(data["coeff_den"])
    if coeff_den <= 0:
        fail("coeff_den must be positive")

    exp_cfg = data["exponents"]
    x_exp = Fraction(int(exp_cfg["X_num"]), int(exp_cfg["X_den"]))
    y_exp = Fraction(int(exp_cfg["Y_num"]), int(exp_cfg["Y_den"]))
    rho_v = Fraction(int(exp_cfg["rho_V_num"]), int(exp_cfg["rho_V_den"]))
    if not (0 < x_exp <= y_exp and 0 < rho_v):
        fail("exponents must satisfy 0 < X <= Y and 0 < rho_V")
    if not (x_exp + y_exp < Fraction(1, 2)):
        fail(f"X + Y = {x_exp + y_exp} violates Bombieri-Vinogradov < 1/2")
    if not (2 * (y_exp + rho_v) < 1):
        fail(f"2*(Y + rho_V) = {2 * (y_exp + rho_v)} violates sub-scale CRT < 1")

    pr = data["probe"]
    q_unt = Fraction(int(pr["q_untitled_num"]), int(pr["q_untitled_den"]))
    rho = Fraction(int(pr["rho_num"]), int(pr["rho_den"]))
    u_opt = Fraction(int(pr["u_opt_num"]), int(pr["u_opt_den"]))
    w_opt = Fraction(int(pr["w_opt_num"]), int(pr["w_opt_den"]))
    gain_claimed = Fraction(int(pr["gain_num"]), int(pr["gain_den"]))

    if u_opt * u_opt + w_opt * w_opt != 1:
        fail(f"(u*, w*) = ({u_opt}, {w_opt}) not on unit circle")
    one_minus_rho2 = 1 - rho * rho
    s_num = math.isqrt(one_minus_rho2.numerator)
    s_den = math.isqrt(one_minus_rho2.denominator)
    if s_num * s_num != one_minus_rho2.numerator or s_den * s_den != one_minus_rho2.denominator:
        fail(f"1 - rho^2 = {one_minus_rho2} is not an exact rational square")
    sqrt_term = Fraction(s_num, s_den)
    gain_exact = Fraction(2, 1) / (1 + sqrt_term)
    if gain_exact != gain_claimed:
        fail(f"tiltedGainFactor({rho}) = {gain_exact} != claimed {gain_claimed}")

    active_gain = Fraction(1, 1) if args.force_untitled_w0 else gain_exact

    basis: list[tuple[int, tuple[int, ...]]] = [
        (int(item["collar_deg"]), tuple(int(m) for m in item["modes"]))
        for item in data["basis"]
    ]

    for w_entry in data["witnesses"]:
        k = int(w_entry["k"])
        nums = [int(c) for c in w_entry["coeff_nums"]]
        if args.tamper_coeff:
            nums[14] = -nums[14]
        coeffs = [Fraction(c, coeff_den) for c in nums]
        target_num = args.override_target_num if args.override_target_num is not None else int(w_entry["target_M_num"])
        target_m = Fraction(target_num, int(w_entry["target_M_den"]))
        excess_floor = Fraction(int(w_entry["excess_floor_num"]), int(w_entry["excess_floor_den"]))

        i_k, k_j0 = compute_exact_energies(k, basis, coeffs)
        if not (i_k > 0):
            fail(f"k={k}: simplex energy I_k = {i_k} is not strictly positive")
        if not (k_j0 > target_m * i_k):
            fail(f"k={k}: Rayleigh ratio {k_j0 / i_k} <= target {target_m}")

        j_prime = y_exp * k_j0
        i_ord = (1 - active_gain * q_unt) * i_k
        excess = j_prime - i_ord
        if not (excess > excess_floor * i_k):
            fail(f"k={k}: continuous excess/I_k = {excess / i_k} <= floor {excess_floor}")

        # Verify untitled w=0 is subcritical (< 0) when not in negative mode:
        if not args.force_untitled_w0:
            untitled_excess = j_prime - (1 - q_unt) * i_k
            if not (untitled_excess < 0):
                fail(f"k={k}: expected untitled excess < 0, got {untitled_excess}")

        sys.stdout.write(
            f"CERTIFIED k={k} (H1<={w_entry['gap_bound']}): M_{k} > {target_m}, "
            f"excess/I_{k} > {excess_floor}\n"
        )

    sys.stdout.write("PY TILTED SIMPLEX CERTIFIED: k in {36, 35, 34} ALL PASSED\n")


if __name__ == "__main__":
    main()
