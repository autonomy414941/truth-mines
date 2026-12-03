#!/usr/bin/env python3
"""Certified corrected-drift verifier for the truncated right-edge chain of
oriented site percolation on the planar (1+1)-dimensional lattice.

Chain (one row update), state = availability mask w in {0,1}^L, w_j = 1 for j >= L:
  * destination j (lattice site R+1-2j) is enabled iff w_j = 1; enabled
    destinations are open independently with probability p;
  * j* = first open enabled destination; edge shift s = 1 - 2 j*;
  * b_0 = 1, b_i = w_{j*+i} * xi_{j*+i} (independent thinning), i = 1..L-1;
  * new mask w'_0 = 1, w'_i = b_{i-1} OR b_i  (i = 1..L-1); full past L again.

Certificate: one signed decimal integer H(w) per line, for every allowed mask w,
in increasing numeric order of w (bit i of the integer is w_i, bit 0 = tip);
h = H / 10^9.  Corrected drift: D(w) = E[s + h(w') | w] - h(w).

--sign neg certifies max_w D(w) < 0; --sign pos certifies min_w D(w) > 0.
All arithmetic is exact int64 fixed point with denominator K = 10^9 * 2^F; every
division by Q (p = P/Q) is rounded in one direction (up for neg, down for pos), so
the reported numbers are rigorous one-sided bounds.  No 2^L array is built.

Exit status: 0 = certified, 1 = not certified, 2 = invalid input or failed
internal consistency check.
"""

import argparse
import re
import sys
import time
from fractions import Fraction

import numpy as np

H_DENOM = 10**9
INT64_BUDGET = 1 << 62


class InputError(Exception):
    pass


def parse_p(text):
    if not re.fullmatch(r"[0-9]+/[0-9]+|[0-9]*\.?[0-9]+", text):
        raise InputError(f"cannot parse p={text!r}; use P/Q or a decimal")
    if "/" in text:
        num, den = text.split("/")
        if int(den) == 0:
            raise InputError("p has zero denominator")
        value = Fraction(int(num), int(den))
    else:
        value = Fraction(text)
    if not 0 < value < 1:
        raise InputError("p must satisfy 0 < p < 1")
    if value.denominator > 1 << 31:
        raise InputError("denominator of p must be at most 2^31")
    return value.numerator, value.denominator


def rdiv_int(num, den, up):
    """Exact num/den (den > 0) rounded up or down, for Python ints."""
    return -((-num) // den) if up else num // den


def rdiv(num, den, up):
    """Same as rdiv_int, elementwise on int64 arrays."""
    return -((-num) // den) if up else num // den


def column_language(n_max):
    """Counts for C_n = words x_1..x_n avoiding the factor 010, ordered
    lexicographically with x_1 most significant.
    A[n] = #words starting with 0, B[n] = #words starting with 10, C[n] = |C_n|."""
    A, B, C = [0], [0], [1]
    for n in range(n_max):
        A.append(C[n] - B[n])
        B.append(A[n])
        C.append(A[n + 1] + C[n])
    return A, B, C


def row_levels(L):
    """levels[k] = sorted keys (pi << 1) | c over the reachable pairs
    (pi, c) = (OR-prefix w'_0..w'_k, carry b_k) of rooted words b_0 = 1, b_1..b_k."""
    levels = [np.array([(1 << 1) | 1], dtype=np.int64)]
    for k in range(1, L):
        prev = levels[-1]
        pi, c = prev >> 1, prev & 1
        child_b0 = (pi | (c << k)) << 1               # append b_k = 0: w'_k = b_{k-1}
        child_b1 = ((pi | (1 << k)) << 1) | 1         # append b_k = 1: w'_k = 1
        levels.append(np.unique(np.concatenate([child_b0, child_b1])))
    return levels


def predicate_count(L):
    """Number of words w_0..w_{L-1} with w_0 = 1, w_1 = 1 (L >= 2), no factor 010."""
    if L == 1:
        return 1
    states = {(1, 1): 1}
    for _ in range(L - 2):
        nxt = {}
        for (x, y), cnt in states.items():
            for z in (0, 1):
                if (x, y, z) == (0, 1, 0):
                    continue
                nxt[(y, z)] = nxt.get((y, z), 0) + cnt
        states = nxt
    return sum(states.values())


def predicate_holds(masks, L):
    bit = [(masks >> i) & 1 for i in range(L)]
    ok = bit[0] == 1
    if L >= 2:
        ok &= bit[1] == 1
    for i in range(1, L - 1):
        ok &= ~((bit[i - 1] == 0) & (bit[i] == 1) & (bit[i + 1] == 0))
    return bool(ok.all())


def allowed_masks(L, levels):
    masks = np.unique(levels[L - 1] >> 1)
    if not predicate_holds(masks, L) or len(masks) != predicate_count(L):
        raise AssertionError("OR-image set differs from the 010-free predicate set")
    return masks


def read_certificate(path, count):
    with open(path, "rb") as fh:
        data = fh.read()
    if data and not data.endswith(b"\n"):
        data += b"\n"
    if not re.fullmatch(rb"(?:[+-]?[0-9]+\n)*", data):
        for lineno, line in enumerate(data.split(b"\n")[:-1], 1):
            if not re.fullmatch(rb"[+-]?[0-9]+", line):
                raise InputError(f"certificate line {lineno} is not a signed integer: {line[:40]!r}")
        raise InputError("certificate is not one signed integer per line")
    lines = data.split(b"\n")[:-1]
    if len(lines) != count:
        raise InputError(f"certificate has {len(lines)} lines, expected {count} (one per allowed mask)")
    values = [int(x) for x in lines]
    hmax = max((abs(v) for v in values), default=0)
    if hmax >= 1 << 60:
        raise InputError("certificate entry too large (|H| >= 2^60)")
    return np.array(values, dtype=np.int64), hmax


def choose_frac_bits(L, P, Q, hmax, cap):
    """Largest F <= cap such that every intermediate magnitude, multiplied by Q,
    stays below 2^62 (bounds proved in AUDIT.md, re-asserted at run time)."""
    mh = 2 * hmax + H_DENOM * (2 * L + 2 * (Q // P + 1) + 10)
    if Q * (mh + 8 * L + 8) >= INT64_BUDGET:
        raise InputError("certificate values too large for the int64 fixed-point path")
    F = 0
    while F < cap and Q * ((mh << (F + 1)) + 8 * L + 8) < INT64_BUDGET:
        F += 1
    return F


def transfer(L, P, Q, H, S, masks, levels, A, B, C, up, chunk_entries, log):
    """T[rank(u)] = E[h(w') * K | first success at the cut, old suffix u], for
    every u in C_{L-1}; returns the table scaled by S (so in units of 1/K h-units)."""
    rows = levels[L - 1]
    Z = (H[np.searchsorted(masks, rows >> 1)] * S).reshape(-1, 1)
    zcap = int(np.abs(H).max(initial=0)) * S + L
    peak = Z.size
    for k in range(L - 1, 0, -1):
        n = L - 1 - k
        Rk, Rp = levels[k], levels[k - 1]
        pi, c = Rp >> 1, Rp & 1
        key0 = (pi | (c << k)) << 1
        key1 = ((pi | (1 << k)) << 1) | 1
        r0 = np.searchsorted(Rk, key0)
        r1 = np.searchsorted(Rk, key1)
        if not ((r0 < len(Rk)).all() and (r1 < len(Rk)).all()
                and (Rk[r0] == key0).all() and (Rk[r1] == key1).all()):
            raise AssertionError(f"row transition missing at stage {k}")
        a_n, b_n, a_n1 = A[n], B[n], A[n + 1]
        Znew = np.empty((len(Rp), C[n + 1]), dtype=np.int64)
        step = max(1, chunk_entries // C[n + 1])
        for s in range(0, len(Rp), step):
            e = min(len(Rp), s + step)
            Z0 = Z[r0[s:e]]                      # b_k = 0
            Z1 = Z[r1[s:e]]                      # b_k = 1
            Znew[s:e, :a_n] = Z0[:, :a_n]                  # u_k = 0, rest starts with 0
            Znew[s:e, a_n:a_n1] = Z0[:, a_n + b_n:]        # u_k = 0, rest starts with 11
            Znew[s:e, a_n1:] = rdiv(P * Z1 + (Q - P) * Z0, Q, up)   # u_k = 1
        Z = Znew
        peak = max(peak, Z.size)
        if int(np.abs(Z).max()) > zcap:
            raise AssertionError("transfer table exceeded its proved magnitude bound")
    log(f"transfer: {L - 1} stages, peak table {peak} entries")
    return Z[0]


def drift_bounds(L, P, Q, H, S, K, masks, T, A, B, C, up, chunk_entries):
    """One-sided bound on K * D(w) for every allowed mask (upper if up, lower otherwise)."""
    n = L - 1
    ones_rank = sum(A[1:n + 1])
    t_full = int(T[ones_rank])
    v_tail = t_full + rdiv_int(-2 * K * (Q - P), P, up)
    two_k = 2 * K
    coef_a = {t: A[n - t + 1] for t in range(1, n + 1)}
    coef_b = {t: B[n - t] for t in range(1, n)}
    vcap = int(np.abs(H).max(initial=0)) * S + two_k * (L + Q // P + 2) + 4 * L
    out = np.empty(len(masks), dtype=np.int64)
    step = max(1, chunk_entries // (4 * L))
    for s in range(0, len(masks), step):
        mk = masks[s:s + step]
        m = len(mk)
        W = np.ones((m, 2 * L - 1), dtype=np.int64)       # W_i = 1 for i >= L
        for i in range(L):
            W[:, i] = (mk >> i) & 1
        V = np.full(m, v_tail, dtype=np.int64)
        for j in range(L - 1, -1, -1):
            rank = np.zeros(m, dtype=np.int64)
            for t in range(1, n + 1):
                rank += coef_a[t] * W[:, j + t]
            for t in range(1, n):
                rank -= coef_b[t] * (W[:, j + t + 1] & (1 - W[:, j + t]))
            if m and (rank.min() < 0 or rank.max() >= C[n]):
                raise AssertionError("window rank out of range")
            Vm = V - two_k
            V = np.where(W[:, j] == 1, rdiv(P * T[rank] + (Q - P) * Vm, Q, up), Vm)
            if m and int(np.abs(V).max()) > vcap:
                raise AssertionError("drift recursion exceeded its proved magnitude bound")
        out[s:s + m] = K + V - H[s:s + m] * S
    return out


def fmt_scaled(num, K, up):
    """Decimal rendering of num/K, rounded outward (up or down) at 15 digits."""
    q = rdiv_int(num * 10**15, K, up)
    sign = "-" if q < 0 else ""
    q = abs(q)
    return f"{sign}{q // 10**15}.{q % 10**15:015d}"


def bits_tip_first(mask, L):
    return "".join(str((mask >> i) & 1) for i in range(L))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--L", type=int, required=True, help="window length, 1..40")
    ap.add_argument("--p", required=True, help="site probability as P/Q or decimal, e.g. 7001/10000")
    src = ap.add_mutually_exclusive_group()
    src.add_argument("--cert", help="certificate file: one signed integer H(w) per allowed mask")
    src.add_argument("--zero-cert", action="store_true", help="use H = 0 (control run)")
    ap.add_argument("--sign", choices=("neg", "pos"), default="neg",
                    help="neg: certify max D < 0 (upper bounds); pos: certify min D > 0 (lower bounds)")
    ap.add_argument("--dump", help="write 'mask bound' per row; bound/K bounds D(w)")
    ap.add_argument("--list-masks", action="store_true", help="print allowed masks in certificate order and exit")
    ap.add_argument("--count", action="store_true", help="print the number of allowed masks and exit")
    ap.add_argument("--frac-bits", type=int, default=30, help="upper cap on fixed-point fraction bits F")
    ap.add_argument("--chunk", type=int, default=1 << 22, help="entries per vectorised chunk (memory knob)")
    args = ap.parse_args(argv)

    def log(msg):
        print(msg, flush=True)

    try:
        if not 1 <= args.L <= 40:
            raise InputError("L must be in 1..40")
        L = args.L
        P, Q = parse_p(args.p)
        t0 = time.time()
        levels = row_levels(L)
        masks = allowed_masks(L, levels)
        if args.count:
            print(len(masks))
            return 0
        if args.list_masks:
            sys.stdout.write("".join(f"{int(x)}\n" for x in masks))
            return 0
        if args.cert is None and not args.zero_cert:
            raise InputError("give --cert FILE or --zero-cert")
        if args.zero_cert:
            H, hmax = np.zeros(len(masks), dtype=np.int64), 0
        else:
            H, hmax = read_certificate(args.cert, len(masks))
        F = choose_frac_bits(L, P, Q, hmax, max(0, args.frac_bits))
        S = 1 << F
        K = H_DENOM * S
        up = args.sign == "neg"
        log(f"site-drift-verify L={L} p={P}/{Q} sign={args.sign}")
        log(f"allowed masks: {len(masks)} (OR images of rooted words == 010-free predicate set: checked)")
        log(f"certificate: {'zero (control)' if args.zero_cert else args.cert}, max|H| = {hmax}")
        log(f"fixed point: K = 10^9 * 2^{F}; rounding direction {'up' if up else 'down'}")
        A, B, C = column_language(L)
        T = transfer(L, P, Q, H, S, masks, levels, A, B, C, up, args.chunk, log)
        D = drift_bounds(L, P, Q, H, S, K, masks, T, A, B, C, up, args.chunk)
        if args.dump:
            with open(args.dump, "w") as fh:
                fh.write(f"# L={L} P={P} Q={Q} sign={args.sign} K={K}\n")
                fh.write("".join(f"{int(m)} {int(d)}\n" for m, d in zip(masks, D)))
        idx = int(np.argmax(D)) if up else int(np.argmin(D))
        worst = int(D[idx])
        mask = int(masks[idx])
        rel = "<=" if up else ">="
        log(f"rows evaluated: {len(D)}")
        log(f"worst row: mask={mask} (tip-first bits {bits_tip_first(mask, L)})")
        log(f"certified: D(w) {rel} {worst}/K = {fmt_scaled(worst, K, up)} at that row; {rel} this bound for all rows")
        log(f"elapsed: {time.time() - t0:.1f}s")
        ok = worst < 0 if up else worst > 0
        if ok:
            log(f"VERDICT: PASS (margin {fmt_scaled(abs(worst), K, False)} in h units)")
            return 0
        log("VERDICT: FAIL (drift sign not certified)")
        return 1
    except InputError as err:
        print(f"INPUT ERROR: {err}", file=sys.stderr)
        print("VERDICT: REJECT")
        return 2
    except AssertionError as err:
        print(f"INTERNAL CHECK FAILED: {err}", file=sys.stderr)
        print("VERDICT: REJECT")
        return 2


if __name__ == "__main__":
    sys.exit(main())
