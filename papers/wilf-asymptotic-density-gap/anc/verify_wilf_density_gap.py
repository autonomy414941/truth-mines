#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the Wilf asymptotic density gap manuscript.

Standard library only (Python 3.10+). Uses explicit runtime checks rather than
``assert`` statements so that every verification remains active under ``python3 -O``.
"""

from __future__ import annotations

from fractions import Fraction
import heapq
import math
import sys


def check(condition: bool, message: str) -> None:
    """Raise AssertionError when a verification condition fails (active under -O)."""
    if not condition:
        raise AssertionError(message)


# ---------------------------------------------------------------------------
# 1. Explicit rational constants (Section 1 / Section 4 / Section 5)
# ---------------------------------------------------------------------------

def wilf_gamma(d: int) -> Fraction:
    return Fraction(1, 128 * d * (d + 1))


def wilf_v(d: int) -> Fraction:
    return Fraction(1, 4 * (d + 1))


def wilf_r(d: int) -> Fraction:
    return wilf_v(d) * wilf_gamma(d) / 32


def wilf_t(d: int) -> Fraction:
    return 1 - Fraction(1, 16 * d)


def wilf_m0(d: int) -> Fraction:
    return (1 + 1 / wilf_r(d)) ** d


def wilf_delta_branches(d: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    g = wilf_gamma(d)
    v = wilf_v(d)
    r = wilf_r(d)
    m0 = wilf_m0(d)
    return (
        Fraction(1, 2) / m0,
        v,
        2 * v * r,
        (g / d) * ((g * g / 2) ** d),
    )


def wilf_delta(d: int) -> Fraction:
    return min(wilf_delta_branches(d))


def wilf_gap(e: int) -> Fraction:
    return wilf_delta(e - 1) / (2 * e)


def conductor_cutoff(e: int) -> Fraction:
    return (1 + Fraction(2 * e) / wilf_delta(e - 1)) ** e - 1


def format_sig4_exact(q: Fraction) -> str:
    """Format a positive Fraction to 4 significant digits in exact rational arithmetic."""
    check(q > 0, "format_sig4_exact requires a positive Fraction")
    num, den = q.numerator, q.denominator
    # Find integer exponent exp10 such that 10^exp10 <= q < 10^(exp10 + 1)
    if num >= den:
        exp10 = len(str(num // den)) - 1
        while num < den * (10 ** exp10):
            exp10 -= 1
        while num >= den * (10 ** (exp10 + 1)):
            exp10 += 1
    else:
        exp10 = -(len(str(den // num)))
        while num * (10 ** (-exp10)) < den:
            exp10 -= 1
        while num * (10 ** (-exp10)) >= 10 * den:
            exp10 += 1

    # Scale q by 10^(3 - exp10) so the rounded integer lies in [1000, 9999] (or 10000 on carry)
    shift = 3 - exp10
    if shift >= 0:
        s_num, s_den = num * (10 ** shift), den
    else:
        s_num, s_den = num, den * (10 ** (-shift))

    quot, rem = divmod(s_num, s_den)
    twice_rem = 2 * rem
    if twice_rem > s_den or (twice_rem == s_den and quot % 2 == 1):
        quot += 1
    if quot == 10000:
        quot = 1000
        exp10 += 1
    mantissa = f"{quot // 1000}.{quot % 1000:03d}"
    return f"{mantissa}e{exp10:+d}"


def verify_constants_and_table() -> None:
    """Verify exact rational constants, minimum branch, and Table 1 values."""
    for d in range(2, 21):
        branches = wilf_delta_branches(d)
        delta = wilf_delta(d)
        check(delta > 0, f"delta_{d} must be positive")
        check(delta == branches[3], f"4th branch should attain min for d={d}")
        check(wilf_r(d) < wilf_gamma(d), f"r_{d} < gamma_{d} failed")
        check(5 * d * wilf_gamma(d) <= 1 - wilf_t(d), f"5 d gamma_d <= 1 - t_d failed at d={d}")

    # Exact checks for e = 3, 4, 5, 6 (d = 2, 3, 4, 5)
    expected_exact = {
        3: {
            "gamma": Fraction(1, 768),
            "v": Fraction(1, 12),
            "r": Fraction(1, 294912),
            "t": Fraction(31, 32),
            "m0": Fraction(86973677569, 1),
            "delta": Fraction(1, 2137450604396544),
            "delta_sig4": "4.678e-16",
            "b": Fraction(1, 12824703626379264),
            "b_sig4": "7.797e-17",
            "c_digits": 49,
            "c_sig4": "2.109e+48",
        },
        4: {
            "gamma": Fraction(1, 1536),
            "v": Fraction(1, 16),
            "r": Fraction(1, 786432),
            "t": Fraction(47, 48),
            "m0": Fraction(786433 ** 3, 1),
            "delta": Fraction(1, 3) * Fraction(1, 1536) * (Fraction(1, 2 * 1536 * 1536) ** 3),
            "delta_sig4": "2.066e-24",
            "b": Fraction(1, 24) * Fraction(1, 1536) * (Fraction(1, 2 * 1536 * 1536) ** 3),
            "b_sig4": "2.582e-25",
            "c_digits": 99,
            "c_sig4": "2.250e+98",
        },
        5: {
            "gamma": Fraction(1, 2560),
            "v": Fraction(1, 20),
            "r": Fraction(1, 1638400),
            "t": Fraction(63, 64),
            "m0": Fraction(1638401 ** 4, 1),
            "delta": Fraction(1, 4) * Fraction(1, 2560) * (Fraction(1, 2 * 2560 * 2560) ** 4),
            "delta_sig4": "3.309e-33",
            "b": Fraction(1, 40) * Fraction(1, 2560) * (Fraction(1, 2 * 2560 * 2560) ** 4),
            "b_sig4": "3.309e-34",
            "c_digits": 168,
            "c_sig4": "2.522e+167",
        },
        6: {
            "gamma": Fraction(1, 3840),
            "v": Fraction(1, 24),
            "r": Fraction(1, 2949120),
            "t": Fraction(79, 80),
            "m0": Fraction(2949121 ** 5, 1),
            "delta": Fraction(1, 5) * Fraction(1, 3840) * (Fraction(1, 2 * 3840 * 3840) ** 5),
            "delta_sig4": "2.335e-42",
            "b": Fraction(1, 60) * Fraction(1, 3840) * (Fraction(1, 2 * 3840 * 3840) ** 5),
            "b_sig4": "1.946e-43",
            "c_digits": 257,
            "c_sig4": "1.844e+256",
        },
    }

    for e, exp in expected_exact.items():
        d = e - 1
        check(wilf_gamma(d) == exp["gamma"], f"gamma_{d} mismatch")
        check(wilf_v(d) == exp["v"], f"v_{d} mismatch")
        check(wilf_r(d) == exp["r"], f"r_{d} mismatch")
        check(wilf_t(d) == exp["t"], f"t_{d} mismatch")
        check(wilf_m0(d) == exp["m0"], f"M0({d}) mismatch")
        delta = wilf_delta(d)
        b_val = wilf_gap(e)
        check(delta == exp["delta"], f"delta_{d} mismatch")
        check(b_val == exp["b"], f"b_{e} mismatch")
        check(format_sig4_exact(delta) == exp["delta_sig4"], f"delta_{d} sig4 mismatch")
        check(format_sig4_exact(b_val) == exp["b_sig4"], f"b_{e} sig4 mismatch")
        ce = conductor_cutoff(e)
        check(ce.denominator == 1, f"C_{e} must be an integer for e={e}")
        check(delta.numerator == 1, f"delta_{d} numerator should be 1")
        expected_ce_int = (1 + 2 * e * delta.denominator) ** e - 1
        c_int = ce.numerator
        check(c_int == expected_ce_int, f"C_{e} exact integer formula mismatch")
        check(len(str(c_int)) == exp["c_digits"], f"C_{e} digit count mismatch: {len(str(c_int))}")
        check(format_sig4_exact(ce) == exp["c_sig4"], f"C_{e} sig4 mismatch: {format_sig4_exact(ce)}")


# ---------------------------------------------------------------------------
# 2. Key rational inequalities in Sub-lemma 4.3 (signed-bipyramid packing)
# ---------------------------------------------------------------------------

def verify_bipyramid_inequalities() -> None:
    """Verify exact binomial, Bernoulli, and telescoping bounds in Sub-lemma 4.3."""
    check(Fraction(3, 2) * Fraction(117, 128) == Fraction(351, 256), "3/2 * 117/128 != 351/256")
    check(Fraction(351, 256) > Fraction(128, 127), "351/256 > 128/127 failed")

    for d in range(2, 21):
        cb = Fraction(math.comb(2 * d, d), 2 ** d)
        check(cb >= Fraction(3, 2), f"C(2d, d)/2^d >= 3/2 failed at d={d}")

        upper = (1 + Fraction(1, 128 * (d + 1))) ** d
        check(upper <= Fraction(128, 127), f"telescoping upper bound failed at d={d}")

        # Verify exact identity for 2(H_s - d)/N >= 1 - 11/(128 d) at beta = 1, 2, 100
        s0 = 131072 * d * (d + 1)
        for beta in (1, 2, 100):
            n_val = s0 * beta
            hs = (65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d)) * beta
            check(2 * (hs + 1024 * d * beta) == n_val * wilf_t(d), f"2(H_s + 1024 d beta) = N t_d failed at d={d}")
            base = Fraction(2 * (hs - d), n_val)
            check(base >= 1 - Fraction(11, 128 * d), f"base lower bound failed at d={d}, beta={beta}")
            check(base ** d >= Fraction(117, 128), f"Bernoulli power bound failed at d={d}, beta={beta}")
            check(cb * (base ** d) > upper, f"contradiction failed at d={d}, beta={beta}")


# ---------------------------------------------------------------------------
# 3. Sharpness of Lemma 1 & cardinality gap in Lemma 2
# ---------------------------------------------------------------------------

def fiber_len(downset: set[tuple[int, ...]], i: int, x: tuple[int, ...]) -> int:
    best = 0
    for y in downset:
        if all(y[j] == x[j] for j in range(len(x)) if j != i):
            if y[i] > best:
                best = y[i]
    return best


def unnorm_defect(downset: set[tuple[int, ...]], g: tuple[Fraction, ...], beta: Fraction) -> Fraction:
    d = len(g)
    total = Fraction(0)
    for i in range(d):
        for x in downset:
            li = fiber_len(downset, i, x)
            endpoint = list(x)
            endpoint[i] = li
            w = sum(g[j] * endpoint[j] for j in range(d))
            total += beta - w
    return total


def verify_lemma1_sharpness_and_lemma2_cardinality() -> None:
    """Verify Lemma 1 sharpness witness and Lemma 2 counting inequality."""
    # Lemma 1 sharpness: d=2, B={(0,0),(1,0),(2,0),(0,1)}, g=(1,2), beta=2 => H = 1 = beta/2
    b_sharp = {(0, 0), (1, 0), (2, 0), (0, 1)}
    g_sharp = (Fraction(1), Fraction(2))
    beta_sharp = Fraction(2)
    h_val = unnorm_defect(b_sharp, g_sharp, beta_sharp)
    check(h_val == Fraction(1), f"expected H=1, got {h_val}")
    check(h_val == beta_sharp / 2, "sharpness equality H = beta/2 failed")

    # Verify fiber-reflection identity on sharpness witness
    w_sum = sum(g_sharp[0] * x[0] + g_sharp[1] * x[1] for x in b_sharp)
    check(h_val == 2 * len(b_sharp) * beta_sharp - 3 * w_sum, "fiber-reflection identity failed")

    # Lemma 2 counting inequality: |P_{h-1}| + |Sigma_A| > |P_h| for 2 <= d <= 5, 2 <= h <= 5
    for d in range(2, 6):
        for h in range(2, 6):
            p_h = math.comb(h + d, d)
            p_hm1 = math.comb(h - 1 + d, d)
            # Sigma_A = {(i, x) in [d] x P_{h-1} : x_i = 0} has cardinality d * C(h - 1 + d - 1, d - 1)
            sigma_a = d * math.comb(h - 1 + d - 1, d - 1)
            top_face = math.comb(h + d - 1, d - 1)
            check(p_hm1 + top_face == p_h, f"simplex decomposition failed at d={d}, h={h}")
            check(sigma_a > top_face, f"|Sigma_A| > |F_h| failed at d={d}, h={h}")
            check(p_hm1 + sigma_a > p_h, f"|D| > |P_h| failed at d={d}, h={h}")


# ---------------------------------------------------------------------------
# 4. Exact numerical semigroup Apéry downset & Wilf identity verification
# ---------------------------------------------------------------------------

def compute_apery_set(gens: tuple[int, ...]) -> list[int]:
    """Compute the exact Apéry set modulo m = min(gens) via Dijkstra without a finite sentinel."""
    check(len(gens) >= 1 and all(g > 0 for g in gens), "generators must be positive")
    check(math.gcd(*gens) == 1, f"generators {gens} must be coprime")

    m = min(gens)
    dist: list[int | None] = [None] * m
    dist[0] = 0
    heap: list[tuple[int, int]] = [(0, 0)]
    while heap:
        d_r, r = heapq.heappop(heap)
        if dist[r] is None or d_r > dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            cand = d_r + g
            cur = dist[nr]
            if cur is None or cand < cur:
                dist[nr] = cand
                heapq.heappush(heap, (cand, nr))
    check(all(a is not None for a in dist), "Apéry set incomplete")
    return [a for a in dist if a is not None]


def analyze_semigroup(gens: tuple[int, ...]) -> dict[str, object]:
    """Compute minimal generators, Apéry set, lex downset, and Wilf invariants."""
    apery = compute_apery_set(gens)
    m = len(apery)

    def in_s(x: int) -> bool:
        return x >= apery[x % m]

    # Minimal generators: positive s in S not expressible as a + b with a, b in S \ {0}
    min_gens = []
    for g in sorted(set(gens)):
        # g is minimal iff it is not a sum of two positive elements of S
        decomposable = any(in_s(a) and in_s(g - a) for a in range(1, g))
        if not decomposable:
            min_gens.append(g)
    min_gens_t = tuple(min_gens)
    e = len(min_gens_t)
    check(min_gens_t[0] == m, "minimum generator must equal multiplicity")

    beta = max(apery)
    c = 0 if m == 1 else beta - m + 1
    n = sum(1 for x in range(c) if in_s(x))

    # Build lexicographically minimal Apéry factorization downset B subset N^d for d = e - 1
    non_m = min_gens_t[1:]
    d = len(non_m)
    downset: set[tuple[int, ...]] = set()
    for r in range(m):
        target = apery[r]
        best_vec: tuple[int, ...] | None = None

        def search(idx: int, rem: int, acc: list[int]) -> None:
            nonlocal best_vec
            if idx == d:
                if rem == 0:
                    cand = tuple(acc)
                    if best_vec is None or cand < best_vec:
                        best_vec = cand
                return
            g_i = non_m[idx]
            max_q = rem // g_i
            for q in range(max_q + 1):
                acc.append(q)
                search(idx + 1, rem - q * g_i, acc)
                acc.pop()

        search(0, target, [])
        check(best_vec is not None, f"no factorization found for Apéry element {target}")
        downset.add(best_vec)  # type: ignore[arg-type]

    # Verify downward closure, cardinality, residue injectivity
    check(len(downset) == m, f"|B| = {len(downset)} != m = {m}")
    for x in downset:
        for i in range(d):
            if x[i] > 0:
                y = list(x)
                y[i] -= 1
                check(tuple(y) in downset, f"B not downward closed at {x} -> {tuple(y)}")
    residues = {sum(non_m[i] * x[i] for i in range(d)) % m for x in downset}
    check(len(residues) == m, "B is not residue-injective mod m")

    g_frac = tuple(Fraction(g) for g in non_m)
    h_def = unnorm_defect(downset, g_frac, Fraction(beta)) if d >= 1 else Fraction(0)
    eta = h_def / Fraction(m * beta) if (d >= 1 and beta > 0) else Fraction(0)

    # Verify Selmer-Apéry identity (holds including c = 0)
    check(
        2 * sum(apery) == 2 * m * (c - n) + m * (m - 1),
        f"Selmer-Apéry identity failed for {min_gens_t}",
    )

    # Verify both floor and rational forms of the factorization conductor bound (including c = 0)
    floor_bound = ((2 * c) // m + 1) ** e
    rat_bound = (1 + Fraction(2 * c, m)) ** e
    check(
        c + 1 <= floor_bound and Fraction(floor_bound) <= rat_bound,
        f"factorization bound failed for {min_gens_t}",
    )

    if c > 0 and d >= 1:
        # Verify fiber-reflection identity
        w_sum = sum(sum(g_frac[i] * x[i] for i in range(d)) for x in downset)
        check(
            h_def == d * m * Fraction(beta) - (d + 1) * w_sum,
            f"fiber-reflection identity failed for {min_gens_t}",
        )
        # Verify exact Wilf surplus and leftCount identities
        lhs1 = Fraction(e * n - c)
        rhs1 = Fraction(beta) * eta - Fraction((e - 2) * (m - 1), 2)
        check(lhs1 == rhs1, f"Wilf surplus identity failed for {min_gens_t}")

        lhs2 = Fraction(n)
        rhs2 = Fraction(beta) * (1 + eta) / e - Fraction(m - 1, 2)
        check(lhs2 == rhs2, f"leftCount identity failed for {min_gens_t}")

    return {
        "min_gens": min_gens_t,
        "m": m,
        "e": e,
        "c": c,
        "n": n,
        "beta": beta,
        "H": h_def,
        "eta": eta,
    }


def verify_semigroup_suite() -> None:
    """Test exact identities and bounds across boundary and non-maximal families."""
    # 0. Trivial semigroup S = N (c = 0) and arbitrary-size Apéry computation
    res_n = analyze_semigroup((1,))
    check(res_n["m"] == 1 and res_n["e"] == 1 and res_n["c"] == 0 and res_n["n"] == 0, "S = N check failed")
    check(
        compute_apery_set((2, 10**18 + 1)) == [0, 10**18 + 1],
        "arbitrary-size Dijkstra Apéry computation failed",
    )

    # 1. e = 2 boundary family: 2n = c
    for gens in ((2, 3), (5, 7), (7, 11)):
        res = analyze_semigroup(gens)
        check(res["e"] == 2, f"expected e=2 for {gens}")
        check(2 * int(res["n"]) == int(res["c"]), f"2n != c for {gens}")

    # 2. m = e maximal embedding dimension equality family <e, he+1, ..., he+e-1>
    for e in (3, 4, 5):
        for h in (1, 2, 3):
            gens = (e,) + tuple(h * e + r for r in range(1, e))
            res = analyze_semigroup(gens)
            check(res["m"] == e and res["e"] == e, f"expected m=e={e} for {gens}")
            check(res["c"] == h * e and res["n"] == h, f"expected c=he, n=h for {gens}")
            expected_h = Fraction(e * (e - 1) * (e - 2), 2)
            check(res["H"] == expected_h, f"expected H={expected_h} for {gens}, got {res['H']}")
            check(
                res["eta"] == Fraction((e - 1) * (e - 2), 2 * int(res["beta"])),
                f"unexpected eta for {gens}: {res['eta']}",
            )
            check(
                int(res["beta"]) * res["eta"] == Fraction((e - 2) * (e - 1), 2),
                f"exact Wilf balance failed for {gens}",
            )

    # 3. Non-maximal (m > e >= 3) semigroups: check H >= beta/2 and eta >= 1/(2m) > delta_{e-1}
    non_max_cases = [
        (4, 5, 6),
        (5, 6, 7),
        (5, 7, 9),
        (6, 7, 8),
        (6, 7, 8, 9),
        (7, 9, 11, 13),
        (8, 11, 13, 17),
        (10, 13, 17, 19, 23),
    ]
    for gens in non_max_cases:
        res = analyze_semigroup(gens)
        m = int(res["m"])
        e = int(res["e"])
        beta = int(res["beta"])
        h_def = res["H"]
        eta = res["eta"]
        check(isinstance(h_def, Fraction) and isinstance(eta, Fraction), "type check")
        check(e >= 3 and m > e, f"expected m > e >= 3 for {gens}")
        check(h_def >= Fraction(beta, 2), f"Lemma 1 failed for {gens}")
        check(eta >= Fraction(1, 2 * m), f"eta >= 1/(2m) failed for {gens}")
        check(Fraction(1, 2 * m) > wilf_delta(e - 1), f"1/(2m) > delta_{{e-1}} failed for {gens}")
        check(eta > wilf_delta(e - 1), f"eta > delta_{{e-1}} failed for {gens}")

    # 4. Quadratic conductor threshold remark at (m, e) = (25, 5)
    m_ex, e_ex = 25, 5
    # Condition in Theorem: m(e-2)(m-1) <= c + m - 1  <=>  c >= m(e-2)(m-1) - (m-1) = 1776
    threshold = m_ex * (e_ex - 2) * (m_ex - 1) - (m_ex - 1)
    check(threshold == 1776, f"expected threshold 1776, got {threshold}")


def verify_check_active_under_optimize() -> None:
    """Confirm that check() still raises under python3 -O."""
    raised = False
    try:
        check(False, "deliberate self-test failure")
    except AssertionError:
        raised = True
    if not raised:
        raise RuntimeError("check() failed to raise AssertionError")


def main() -> int:
    verify_check_active_under_optimize()
    verify_constants_and_table()
    verify_bipyramid_inequalities()
    verify_lemma1_sharpness_and_lemma2_cardinality()
    verify_semigroup_suite()
    print("ALL VERIFICATION CHECKS PASSED (exact arithmetic, active under -O).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
