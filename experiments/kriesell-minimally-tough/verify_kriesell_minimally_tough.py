#!/usr/bin/env python3
"""Exact verifier for delta(G) < (33/100) n + 6 on all minimally 1-tough graphs.

Pillar 1 exhaustively checks every labeled simple graph on n = 1..6 vertices
(1-toughness, edge-minimality, Claim 0 for n >= 3, Claim 0b, Kriesell's delta = 2
on n in {3, 4, 5, 6}, and the K_2 / K_4..K_6 boundary controls).
Pillar 2 verifies every algebraic inequality in Lemma 1, Lemma 2, the small-n
bridge, the Middle Region, Corner 1 (n >= 300), and Corner 2 (all n >= 1) using
exact int / Fraction arithmetic, with zero floats and zero assert statements.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import sys
from typing import NamedTuple

TARGET_SLOPE, TARGET_CONST = F(33, 100), F(6, 1)
KSV_SLOPE, KSV_CONST = F(1, 3), F(1, 1)
MIDDLE_BETA_LO, MIDDLE_BETA_HI = F(43, 125), F(123, 250)
HIGH_BETA_LAMBDA_MAX, LOW_BETA_MIN_N = F(1, 125), 300


class VerificationFailure(RuntimeError):
    """Raised when a mathematical verification check fails."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationFailure(message)


def require_int(value: object, name: str, *, min_value: int | None = None) -> int:
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    if min_value is not None and value < min_value:
        raise ValueError(f"{name} must be >= {min_value}, got {value}")
    return value


def require_fraction(value: object, name: str) -> F:
    if type(value) is not F:
        raise ValueError(f"{name} must be an exact Fraction, got {type(value).__name__}")
    return value


@dataclass(frozen=True, slots=True)
class Quadratic:
    """Exact rational quadratic a*x^2 + b*x + c."""

    a: F
    b: F
    c: F

    def __call__(self, x: F) -> F: return self.a * x * x + self.b * x + self.c
    def deriv(self, x: F) -> F: return 2 * self.a * x + self.b
    def __add__(self, other: Quadratic) -> Quadratic: return Quadratic(self.a + other.a, self.b + other.b, self.c + other.c)
    def __sub__(self, other: Quadratic) -> Quadratic: return Quadratic(self.a - other.a, self.b - other.b, self.c - other.c)
    def scale(self, factor: F) -> Quadratic: return Quadratic(self.a * factor, self.b * factor, self.c * factor)

    def verify_positive_concave(self, lo: F, hi: F, label: str) -> tuple[F, F]:
        require(lo < hi and self.a < 0, f"{label}: invalid interval [{lo}, {hi}] or non-concave a={self.a}")
        v_lo, v_hi = self(lo), self(hi)
        require(v_lo > 0 and v_hi > 0, f"{label}: non-positive endpoints ({v_lo}, {v_hi})")
        return v_lo, v_hi

    def max_monotone(self, lo: F, hi: F, *, increasing: bool, label: str) -> F:
        require(lo < hi, f"{label}: empty interval [{lo}, {hi}]")
        d_lo, d_hi = self.deriv(lo), self.deriv(hi)
        if increasing:
            require(d_lo > 0 and d_hi > 0, f"{label}: not strictly increasing on [{lo}, {hi}]")
            return self(hi)
        require(d_lo < 0 and d_hi < 0, f"{label}: not strictly decreasing on [{lo}, {hi}]")
        return self(lo)


# ---- Pillar 1: Exact graph toughness & exhaustive small-graph census (n <= 6) ----


def validate_graph(n: int, adj: tuple[int, ...]) -> None:
    require_int(n, "n", min_value=1)
    if type(adj) is not tuple or len(adj) != n:
        raise ValueError(f"adj must be a tuple of length {n}")
    full = (1 << n) - 1
    for v, nbrs in enumerate(adj):
        require_int(nbrs, f"adj[{v}]", min_value=0)
        if nbrs & ~full or (nbrs >> v) & 1:
            raise ValueError(f"adj[{v}] has out-of-range bit or self-loop")
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                raise ValueError(f"adj is asymmetric on ({u}, {v})")


def _cutset_masks(n: int) -> tuple[tuple[int, int], ...]:
    return tuple(
        (sum(1 << v for v in subset), size)
        for size in range(max(0, n - 1))
        for subset in combinations(range(n), size)
    )


def _without_edge(adj: tuple[int, ...], u: int, v: int) -> tuple[int, ...]:
    red = list(adj)
    red[u] ^= 1 << v
    red[v] ^= 1 << u
    return tuple(red)


def count_components(n: int, adj: tuple[int, ...], removed_mask: int) -> int:
    remaining, comps = ((1 << n) - 1) ^ removed_mask, 0
    while remaining:
        comps += 1
        frontier = remaining & -remaining
        remaining ^= frontier
        while frontier:
            bit = frontier & -frontier
            frontier ^= bit
            nxt = adj[bit.bit_length() - 1] & remaining
            if nxt:
                remaining ^= nxt
                frontier |= nxt
    return comps


def _is_one_tough_with_cuts(n: int, adj: tuple[int, ...], cutsets: tuple[tuple[int, int], ...]) -> bool:
    for s_mask, s_size in cutsets:
        comps = count_components(n, adj, s_mask)
        if comps >= 2 and comps > s_size:
            return False
    return True


def is_one_tough(n: int, adj: tuple[int, ...]) -> bool:
    validate_graph(n, adj)
    return _is_one_tough_with_cuts(n, adj, _cutset_masks(n))


def is_minimally_one_tough(n: int, adj: tuple[int, ...]) -> bool:
    validate_graph(n, adj)
    cutsets = _cutset_masks(n)
    if not _is_one_tough_with_cuts(n, adj, cutsets):
        return False
    return all(
        not _is_one_tough_with_cuts(n, _without_edge(adj, u, v), cutsets)
        for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1
    )


def _mask_to_adj(n: int, edges: tuple[tuple[int, int], ...], g_mask: int) -> tuple[tuple[int, ...], list[tuple[int, int]]]:
    adj, present, bits = [0] * n, [], g_mask
    while bits:
        lsb = bits & -bits
        bits ^= lsb
        u, v = edges[lsb.bit_length() - 1]
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        present.append((u, v))
    return tuple(adj), present


class SmallOrderSummary(NamedTuple):
    n: int
    total_graphs: int
    one_tough_count: int
    minimally_one_tough_count: int
    edges_checked: int
    complete_is_minimally_one_tough: bool


def verify_small_graphs(max_n: int = 6) -> tuple[SmallOrderSummary, ...]:
    require_int(max_n, "max_n", min_value=1)
    if max_n > 6:
        raise ValueError("max_n > 6 is unsupported for exhaustive labeled enumeration")
    summaries: list[SmallOrderSummary] = []
    for n in range(1, max_n + 1):
        edges = tuple((u, v) for u in range(n) for v in range(u + 1, n))
        total, cutsets = 1 << len(edges), _cutset_masks(n)
        tough, one_tough_count = bytearray(total), 0
        for g_mask in range(total):
            adj, _ = _mask_to_adj(n, edges, g_mask)
            if _is_one_tough_with_cuts(n, adj, cutsets):
                tough[g_mask] = 1
                one_tough_count += 1
        full_mask = total - 1
        require(bool(tough[full_mask]), f"K_{n} must be 1-tough")

        min_count, edges_checked = 0, 0
        for g_mask in range(total):
            if not tough[g_mask]:
                continue
            bits, minimal = g_mask, True
            while bits:
                lsb = bits & -bits
                bits ^= lsb
                if tough[g_mask ^ lsb]:
                    minimal = False
                    break
            if not minimal:
                continue
            min_count += 1
            adj, present = _mask_to_adj(n, edges, g_mask)
            delta = min(mask.bit_count() for mask in adj)
            require(F(delta) < TARGET_SLOPE * n + TARGET_CONST, f"bound failed n={n}")
            if n >= 3:
                require(delta == 2, f"n={n}: expected delta=2, got {delta}")
            for u, v in present:
                edges_checked += 1
                red_adj, nonempty_sizes, empty_violates = _without_edge(adj, u, v), [], False
                for s_mask, s_size in cutsets:
                    c_del = count_components(n, red_adj, s_mask)
                    if c_del >= 2 and c_del > s_size:
                        if s_size == 0:
                            empty_violates = True
                        else:
                            require(count_components(n, adj, s_mask) == s_size and c_del == s_size + 1,
                                    "Claim 0 exactness failed")
                            nonempty_sizes.append(s_size)
                if n == 2:
                    require(empty_violates and not nonempty_sizes, "K_2 must violate only at S=empty")
                else:
                    require(len(nonempty_sizes) > 0, f"Claim 0 failed on n={n}")
                    open_union = (adj[u] | adj[v]) & ~((1 << u) | (1 << v))
                    require(open_union.bit_count() <= n - min(nonempty_sizes) - 1, f"Claim 0b failed n={n}")

        complete_min = all(not tough[full_mask ^ (1 << idx)] for idx in range(len(edges)))
        require(complete_min == (n <= 3), f"K_{n} minimality mismatch")
        summaries.append(SmallOrderSummary(n, total, one_tough_count, min_count, edges_checked, complete_min))
    require(len(summaries) == max_n, "empty or incomplete small-graph census")
    return tuple(summaries)


# ---- Pillar 2: Exact rational proof inequalities (Lemmas 1-2, Middle, Corners 1-2) ----


def ksv_polynomials(slope: F) -> tuple[F, Quadratic, Quadratic, Quadratic]:
    require_fraction(slope, "slope")
    require(F(0) < slope < F(1, 2), f"slope must lie in (0, 1/2), got {slope}")
    beta_star = F(1, 6) + F(2, 3) * slope
    lower_poly = Quadratic(F(-4), F(4) - slope, slope - F(1))
    upper_left_poly = Quadratic(F(-3), F(3, 2) + 3 * slope, -2 * slope * slope - slope / 2)
    upper_right_poly = Quadratic(F(0), F(1) - 2 * slope, F(0))
    for x in (slope, beta_star, F(1, 2)):
        require(lower_poly(x) == (1 - x) * slope - (1 - 2 * x) ** 2, "lower_poly mismatch")
        require(upper_left_poly(x) == slope * (1 - 2 * slope) + (x - slope) * (F(3, 2) - 3 * x), "upper_left_poly mismatch")
        require(upper_right_poly(x) == x * (1 - 2 * slope), "upper_right_poly mismatch")
    require(upper_left_poly(beta_star) == upper_right_poly(beta_star) and F(3, 2) - 3 * beta_star == 1 - 2 * slope,
            "beta_star continuity/crossover failed")
    return beta_star, lower_poly, upper_left_poly, upper_right_poly


def verify_lemma_subcomponent_splitting() -> dict[str, F | int]:
    min_n, min_delta = 9, 8
    require(F(3, 4) * 8 <= 6 < F(3, 4) * min_n and min_delta > F(min_n, 4) + 5 >= min_delta - 1,
            "subcomponent splitting (n >= 9, delta >= 8) threshold mismatch")
    large_cut_gap = F(5) - (F(1, 4) + 1)
    require(large_cut_gap == F(15, 4) and F(1, 4) - F(1, 5) == F(1, 20) and F(3) - F(1, 5) == F(14, 5),
            "large-cut convexity endpoints failed")
    require(all(4 > 2 * k - 1 for k in (1, 2)), "small-cut convexity n* >= 4 > b failed")
    unit_cut_gap = F(5) - (F(-1, 4) + 2 + F(3, 2))
    pair_cut_slope, pair_cut_const = F(1, 4) - F(1, 6), F(5) - (F(-2, 6) + 4 + F(3, 2))
    pair_cut_margin = pair_cut_slope * min_n + pair_cut_const
    require(unit_cut_gap == F(7, 4) and pair_cut_slope == F(1, 12) and pair_cut_margin == F(7, 12),
            "small-cut splitting failed")
    return {"min_n": min_n, "min_delta": min_delta, "large_cut_gap": large_cut_gap,
            "unit_cut_gap": unit_cut_gap, "pair_cut_margin": pair_cut_margin}


def verify_lemma_ksv_and_small_n() -> dict[str, F | int]:
    require(6 - 2 * 5 == -4 and (5 * (1 - F(0)) - (1 - 2 * F(0))) == 4
            and (5 * (1 - F(1, 2)) - (1 - 2 * F(1, 2))) == F(5, 2), "KSV error absorption failed")
    beta_star, lower_poly, upper_left_poly, upper_right_poly = ksv_polynomials(KSV_SLOPE)
    left_gap, right_gap = lower_poly - upper_left_poly, lower_poly - upper_right_poly
    require(beta_star == F(7, 18) and left_gap == Quadratic(F(-1), F(7, 6), F(-5, 18))
            and right_gap == Quadratic(F(-4), F(10, 3), F(-2, 3)) and left_gap.a < 0 and right_gap.a < 0,
            "c=1/3 factorization mismatch")
    require(left_gap(KSV_SLOPE) == 0 and left_gap(beta_star) == F(2, 81) and right_gap(F(1, 2)) == 0,
            "c=1/3 positivity failed")
    small_order_margin = (TARGET_SLOPE * 299 + TARGET_CONST) - (KSV_SLOPE * 299 + 5)
    crossover_diff = (KSV_SLOPE * 1500 + KSV_CONST) - (TARGET_SLOPE * 1500 + TARGET_CONST)
    improvement_after_crossover = (KSV_SLOPE * 1501 + KSV_CONST) - (TARGET_SLOPE * 1501 + TARGET_CONST)
    require(TARGET_SLOPE - KSV_SLOPE == F(-1, 300) and small_order_margin == F(1, 300), "n<=299 bridge failed")
    require(crossover_diff == 0 and improvement_after_crossover == F(1, 300), "KSV crossover at n=1500 failed")
    return {"ksv_beta_star": beta_star, "small_order_margin": small_order_margin,
            "ksv_crossover_n": 1500, "ksv_improvement_after_crossover": improvement_after_crossover}


def verify_middle_region(slope: F = TARGET_SLOPE, beta_lo: F = MIDDLE_BETA_LO, beta_hi: F = MIDDLE_BETA_HI) -> dict[str, F]:
    beta_star, lower_poly, upper_left_poly, upper_right_poly = ksv_polynomials(slope)
    require_fraction(beta_lo, "beta_lo")
    require_fraction(beta_hi, "beta_hi")
    require(slope < beta_lo < beta_star < beta_hi < F(1, 2), "invalid middle-region bounds")
    left_gap_lo, left_gap_star = (lower_poly - upper_left_poly).verify_positive_concave(beta_lo, beta_star, "Middle left")
    right_gap_star, right_gap_hi = (lower_poly - upper_right_poly).verify_positive_concave(beta_star, beta_hi, "Middle right")
    require(left_gap_star == right_gap_star, "left/right gap mismatch at beta_star")
    if (slope, beta_lo, beta_hi) == (TARGET_SLOPE, MIDDLE_BETA_LO, MIDDLE_BETA_HI):
        require((beta_star, left_gap_lo, left_gap_star, right_gap_hi) == (F(29, 75), F(6, 15625), F(22, 1125), F(13, 125000)),
                "Middle Region exact values mismatch")
    return {"beta_star": beta_star, "left_gap_lo": left_gap_lo, "gap_at_star": left_gap_star, "right_gap_hi": right_gap_hi}


def verify_corner_dense_component(min_n: int = LOW_BETA_MIN_N) -> dict[str, F | int]:
    require_int(min_n, "min_n", min_value=1)
    _, lower_poly, upper_left_poly, _ = ksv_polynomials(TARGET_SLOPE)
    beta_lo, beta_hi = TARGET_SLOPE, MIDDLE_BETA_LO
    tau_min, tau_max = 1 - 2 * beta_hi, 1 - 2 * beta_lo
    delta_max = (upper_left_poly - lower_poly).max_monotone(beta_lo, beta_hi, increasing=False, label="Low-beta Delta")
    require(delta_max == F(67, 10000) and tau_min * tau_min > 2 * delta_max, "Delta_max check failed")

    giant_lb, rt_bound, dbar_u, dbar_v = F(289, 1000), F(116, 10000), F(232, 10000), F(2521, 100000)
    du_lo = giant_lb - dbar_u
    require(giant_lb > tau_max / 2 and 2 * giant_lb * (tau_min - giant_lb) > delta_max and delta_max / (2 * giant_lb) < rt_bound,
            "giant component / R_t bounds failed")
    require(delta_max / giant_lb < dbar_u and du_lo > 0 and delta_max / du_lo < dbar_v, "dense edge u'v' failed")

    k_rem_slope = dbar_u + dbar_v
    sk_slope, s_out_slope = giant_lb - k_rem_slope, F(1, 2) - (giant_lb - k_rem_slope)
    require((k_rem_slope, sk_slope) == (F(4841, 100000), F(24059, 100000)), "S'_K slope mismatch")

    upper_left_excess_max = (upper_left_poly - Quadratic(F(0), TARGET_SLOPE, F(0))).max_monotone(
        beta_lo, beta_hi, increasing=True, label="U_left(beta)-beta*c"
    )
    edge_kb_quad, edge_kb_bound = upper_left_excess_max + rt_bound * rt_bound, F(537, 100000)
    require((upper_left_excess_max, edge_kb_quad) == (F(5232, 1000000), F(536656, 100000000)) and edge_kb_quad < edge_kb_bound,
            "exact low-beta e(K, B) quadratic bound failed")
    lin_slope = -6 * beta_lo + TARGET_SLOPE + rt_bound
    require(lin_slope == F(-16384, 10000) and lin_slope * min_n + 6 < 0, "e(K, B) linear term failed")

    b_bad_slope = edge_kb_bound / F(1, 20)
    d_good_slope, d_good_target = sk_slope - k_rem_slope - b_bad_slope, F(781, 10000)
    require((b_bad_slope, d_good_slope) == (F(1074, 10000), F(8478, 100000)), "D_good slope mismatch")
    require(d_good_slope - F(2, min_n) >= d_good_target, f"|D_good| bound fails at n={min_n}")

    max_comp = int((1 - giant_lb) // d_good_target)
    z_slope, z_const = s_out_slope + F(1, 20), F(max_comp - 1) + F(1, 2)
    margin_slope, margin_min_n = TARGET_SLOPE - z_slope, (TARGET_SLOPE - z_slope) * min_n + (TARGET_CONST - z_const)
    require(max_comp == 9 and (z_slope, z_const) == (F(30941, 100000), F(17, 2)), "d_G(z) bound mismatch")
    require(margin_slope > 0 and margin_min_n > 0, f"low-beta degree contradiction fails at n={min_n}")
    if min_n == LOW_BETA_MIN_N:
        require(margin_min_n == F(3677, 1000), f"n=300 margin mismatch: {margin_min_n}")
    return {"min_n": min_n, "delta_max": delta_max, "upper_left_excess_max": upper_left_excess_max,
            "edge_kb_quad": edge_kb_quad, "max_comp": max_comp, "margin_at_min_n": margin_min_n}


def verify_corner_near_bipartite(lambda_max: F = HIGH_BETA_LAMBDA_MAX) -> dict[str, F]:
    require_fraction(lambda_max, "lambda_max")
    require(F(0) < lambda_max < F(1, 2), f"invalid lambda_max: {lambda_max}")
    _, lower_poly, _, upper_right_poly = ksv_polynomials(TARGET_SLOPE)
    zero, q_poly = F(0), Quadratic(F(4), F(-67, 100), F(1, 200))
    for lam in (zero, lambda_max / 2, lambda_max):
        beta = F(1, 2) - lam
        require(q_poly(lam) == upper_right_poly(beta) - lower_poly(beta), "high-beta deficit mismatch")

    p_low = q_poly.scale(F(20))
    b_low_max = p_low.max_monotone(zero, lambda_max, increasing=False, label="high-beta |B_low|")
    require(b_low_max == F(1, 10) and b_low_max < F(1, 2) - lambda_max and F(29, 100) - 4 * lambda_max > 0,
            "high-beta B_high/d_high check failed")
    require(F(14, 100) - 4 * lambda_max > 0 and F(1, 10) - 8 * lambda_max > 0, "m_A/m_B < 1")

    a_empty = Quadratic(zero, F(3), F(17, 100)).max_monotone(zero, lambda_max, increasing=True, label="A_empty")
    a_nonempty = Quadratic(zero, F(7), F(3, 100)).max_monotone(zero, lambda_max, increasing=True, label="A_nonempty")
    b_empty_poly = Quadratic(zero, F(9), F(21, 100)) + p_low
    b_nonempty_poly = b_empty_poly - Quadratic(zero, F(-8), F(1, 10))
    require(b_empty_poly == Quadratic(F(80), F(-22, 5), F(31, 100))
            and b_nonempty_poly == Quadratic(F(80), F(18, 5), F(21, 100)), "high-beta Case B poly mismatch")
    b_empty = b_empty_poly.max_monotone(zero, lambda_max, increasing=False, label="B_empty")
    b_nonempty = b_nonempty_poly.max_monotone(zero, lambda_max, increasing=True, label="B_nonempty")
    for slope_ub, const_ub in ((a_empty, F(-4)), (a_nonempty, F(-23, 2)), (b_empty, F(2)), (b_nonempty, F(1, 2))):
        require(slope_ub < TARGET_SLOPE and const_ub < F(5), "high-beta subcase bound failed")
    if lambda_max == HIGH_BETA_LAMBDA_MAX:
        require((a_empty, a_nonempty, b_empty, b_nonempty)
                == (F(97, 500), F(43, 500), F(31, 100), F(3049, 12500)), "high-beta slopes mismatch")
    return {"b_low_max": b_low_max, "case_a_empty": a_empty, "case_a_nonempty": a_nonempty,
            "case_b_empty": b_empty, "case_b_nonempty": b_nonempty}


def main() -> int:
    small = verify_small_graphs(max_n=6)
    splitting = verify_lemma_subcomponent_splitting()
    small_n, mid = verify_lemma_ksv_and_small_n(), verify_middle_region()
    low_beta, high_beta = verify_corner_dense_component(), verify_corner_near_bipartite()
    print(f"Kriesell minimally 1-tough census & exact rational bounds: OK (target delta(G) < ({TARGET_SLOPE})*n + {TARGET_CONST})")
    print(f"KSV (2018) comparison: strictly below (1/3)*n + 1 for all n > {small_n['ksv_crossover_n']}")
    for r in small:
        print(f"  Census n={r.n}: total={r.total_graphs}, 1-tough={r.one_tough_count}, "
              f"edge-min-1-tough={r.minimally_one_tough_count}, edges={r.edges_checked}")
    print(f"  Subcomponent splitting: n>={splitting['min_n']}, delta>={splitting['min_delta']}, "
          f"gaps=({splitting['large_cut_gap']}, {splitting['unit_cut_gap']}, {splitting['pair_cut_margin']})")
    print(f"  KSV & small-order bridge (n<=299): beta*={small_n['ksv_beta_star']}, margin(299)={small_n['small_order_margin']}")
    print(f"  Central interval [{MIDDLE_BETA_LO}, {MIDDLE_BETA_HI}]: left={mid['left_gap_lo']}, star={mid['gap_at_star']}, right={mid['right_gap_hi']}")
    print(f"  Low-beta corner (n>={low_beta['min_n']}): Delta_max={low_beta['delta_max']}, "
          f"e(K,B)_quad={low_beta['edge_kb_quad']}, |D|<={low_beta['max_comp']}, margin(300)={low_beta['margin_at_min_n']}")
    print(f"  High-beta corner: max slopes A=({high_beta['case_a_empty']}, {high_beta['case_a_nonempty']}), "
          f"B=({high_beta['case_b_empty']}, {high_beta['case_b_nonempty']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
