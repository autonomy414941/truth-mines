#!/usr/bin/env python3
"""Exact integer verifier for the Ear-Intersecting Kalai-Meagher Theorem.

Verifies the discrete Catalan-difference recurrence and induction bounds,
Range-Cover inequalities, exact polygon triangulation enumeration and weighted
ear-set hypergraph uniqueness (n = 4..8), cross-compression monotonicity on the
10-gon non-equality example, Step-1 exact weight identity (n = 6..10), and
Frankl's reflection injection on 2^{[d]} (d = 2..10).
"""
from __future__ import annotations

import math
from typing import Callable, Iterable


def _is_int_ge(x: object, minimum: int = 0) -> bool:
    return isinstance(x, int) and not isinstance(x, bool) and x >= minimum


def catalan(k: int) -> int:
    """Return the k-th Catalan number C_k = C(2k, k) / (k + 1) for k >= 0."""
    if not _is_int_ge(k, 0):
        raise ValueError(f"k must be int >= 0, got {k!r}")
    return math.comb(2 * k, k) // (k + 1)


def triangulation_count(m: int) -> int:
    """Return T_m = C_{m-2}, the number of triangulations of a convex m-gon (m >= 2)."""
    if not _is_int_ge(m, 2):
        raise ValueError(f"m must be int >= 2, got {m!r}")
    return catalan(m - 2)


def discrete_weight(a: int, b: int) -> int:
    """Return exact forward-difference weight w(a, b) = Delta^b C_a."""
    if not (_is_int_ge(a, 0) and _is_int_ge(b, 0)):
        raise ValueError(f"a, b must be ints >= 0, got ({a!r}, {b!r})")
    return sum((1 if (b - j) % 2 == 0 else -1) * math.comb(b, j) * catalan(a + j) for j in range(b + 1))


def verify_discrete_recurrence_and_bounds(
    max_a: int = 30, max_b: int = 30, weight_fn: Callable[[int, int], int] = discrete_weight
) -> dict[str, int]:
    """Verify the 3-term discrete recurrence and induction bounds for a in 1..max_a, b in 0..max_b."""
    if not (_is_int_ge(max_a, 1) and _is_int_ge(max_b, 0)):
        raise ValueError(f"invalid grid ({max_a!r}, {max_b!r})")
    pairs, ratios = 0, 0
    for a in range(1, max_a + 1):
        for b in range(0, max_b + 1):
            w_ab, w_a1b = weight_fn(a, b), weight_fn(a + 1, b)
            lhs = (a + b + 2) * w_a1b
            rhs = (4 * a + 2) * w_ab + (3 * b * weight_fn(a + 1, b - 1) if b > 0 else 0)
            if w_ab <= 0 or lhs != rhs:
                raise ValueError(f"positivity/recurrence failed at (a={a}, b={b}): w={w_ab}, {lhs} vs {rhs}")
            if (4 * a + 4 * b + 2) * w_ab > lhs or w_a1b > 4 * w_ab:
                raise ValueError(f"induction bound failed at (a={a}, b={b})")
            if a + b >= 7:
                if 3 * weight_fn(a, b + 1) < 7 * w_ab:
                    raise ValueError(f"7/3 ratio bound failed at (a={a}, b={b})")
                ratios += 1
            pairs += 1
    return {"pairs_checked": pairs, "ratio_checked": ratios}


def verify_range_cover_inequalities(n_min: int = 15, n_max: int = 100) -> int:
    """Verify all 5 strict Range-Cover Catalan inequalities for n in n_min..n_max."""
    if not (_is_int_ge(n_min, 5) and _is_int_ge(n_max, n_min)):
        raise ValueError(f"invalid range [{n_min!r}, {n_max!r}]")
    for n in range(n_min, n_max + 1):
        t1, t2, t3 = triangulation_count(n - 1), triangulation_count(n - 2), triangulation_count(n - 3)
        if not (
            3 * t2 + t3 < t1 and 7 * t2 + 12 * t3 < 3 * t1 and 456 * t2 + 325 * t3 < 156 * t1
            and 12 * t2 + 7 * t3 < 4 * t1 and 8 * t2 + 3 * t3 < 3 * t1
        ):
            raise ValueError(f"range-cover Catalan inequality failed at n={n}")
    return n_max - n_min + 1


def enumerate_triangulations(n: int) -> list[frozenset[tuple[int, int]]]:
    """Return all triangulations of a convex n-gon as frozensets of chords."""
    if not _is_int_ge(n, 3):
        raise ValueError(f"n must be int >= 3, got {n!r}")
    memo: dict[tuple[int, ...], list[frozenset[tuple[int, int]]]] = {}

    def gen(verts: tuple[int, ...]) -> list[frozenset[tuple[int, int]]]:
        m = len(verts)
        if m <= 3:
            return [frozenset()]
        if verts not in memo:
            v0, vm = verts[0], verts[-1]
            memo[verts] = [
                left | right | frozenset(
                    (min(u, v), max(u, v))
                    for cond, u, v in ((k >= 2, v0, verts[k]), (k <= m - 3, verts[k], vm)) if cond
                )
                for k in range(1, m - 1)
                for left in gen(verts[: k + 1])
                for right in gen(verts[k:])
            ]
        return memo[verts]

    tris, expected = gen(tuple(range(n))), triangulation_count(n)
    if len(tris) != expected or len(set(tris)) != expected:
        raise ValueError(f"triangulation enumeration mismatch at n={n}: got {len(tris)}, expected {expected}")
    return tris


def _is_separated(mask: int, n: int) -> bool:
    return (mask & ((mask << 1) & ((1 << n) - 1))) == 0 and not ((mask & 1) and ((mask >> (n - 1)) & 1))


def ear_set_weights(n: int) -> dict[int, int]:
    """Return exact multiplicity w_E(mask) over ear-index bitmasks of all n-gon triangulations."""
    if not _is_int_ge(n, 4):
        raise ValueError(f"n must be int >= 4, got {n!r}")
    ear_chords = tuple((min((i - 1) % n, (i + 1) % n), max((i - 1) % n, (i + 1) % n)) for i in range(n))
    weights: dict[int, int] = {}
    for tri in enumerate_triangulations(n):
        mask = sum(1 << i for i, ear in enumerate(ear_chords) if ear in tri)
        if mask.bit_count() < 2 or not _is_separated(mask, n):
            raise ValueError(f"invalid ear-set {bin(mask)} at n={n}")
        weights[mask] = weights.get(mask, 0) + 1
    if sum(weights.values()) != triangulation_count(n):
        raise ValueError(f"weight sum mismatch at n={n}")
    return weights


def check_ear_intersecting_family(n: int, ear_sets: Iterable[int]) -> int:
    """Validate an ear-intersecting family of positive-weight ear-sets on an n-gon and return its size."""
    weights, fam = ear_set_weights(n), list(dict.fromkeys(ear_sets))
    for m in fam:
        if not isinstance(m, int) or isinstance(m, bool) or m not in weights:
            raise ValueError(f"invalid or zero-weight ear-set {m!r} for n={n}")
    for i, a in enumerate(fam):
        for b in fam[i:]:
            if (a & b) == 0:
                raise ValueError(f"disjoint ear-sets {bin(a)} and {bin(b)} for n={n}")
    return sum(weights[m] for m in fam)


def _iter_bits(bits: int):
    while bits:
        lsb = bits & -bits
        yield lsb.bit_length() - 1, lsb
        bits ^= lsb


def find_max_intersecting_families(weights: dict[int, int], threshold: int) -> tuple[int, list[frozenset[int]]]:
    """Find the exact maximum weight (>= threshold) and all intersecting families achieving it."""
    items = sorted(weights.items(), key=lambda kv: (-kv[1], kv[0]))
    masks, wts = [k for k, _ in items], [v for _, v in items]
    compat = [sum(1 << j for j in range(len(items)) if masks[i] & masks[j]) for i in range(len(items))]
    best, hits = threshold, []

    def dfs(idx: int, cand: int, cur_w: int, chosen: list[int]) -> None:
        nonlocal best
        rem = cand >> idx
        if rem == 0:
            if cur_w >= best:
                if cur_w > best:
                    best, hits[:] = cur_w, []
                hits.append(frozenset(masks[i] for i in chosen))
            return
        if cur_w + sum(wts[idx + off] for off, _ in _iter_bits(rem)) < best:
            return
        first = idx + (rem & -rem).bit_length() - 1
        chosen.append(first)
        dfs(first + 1, cand & compat[first], cur_w + wts[first], chosen)
        chosen.pop()
        dfs(first + 1, cand ^ (1 << first), cur_w, chosen)

    dfs(0, (1 << len(items)) - 1, 0, [])
    return best, hits


def enumerate_maximal_intersecting_families(weights: dict[int, int]) -> tuple[int, int, list[frozenset[int]]]:
    """Enumerate all maximal intersecting families via Bron-Kerbosch with pivoting."""
    items = sorted(weights.items())
    masks, wts = [k for k, _ in items], [v for _, v in items]
    adj = [sum(1 << j for j in range(len(items)) if i != j and (masks[i] & masks[j])) for i in range(len(items))]
    total_maximal, best, hits = 0, 0, []

    def bk(r_bits: int, p_bits: int, x_bits: int, cur_w: int) -> None:
        nonlocal total_maximal, best
        if p_bits == 0 and x_bits == 0:
            total_maximal += 1
            if cur_w >= best:
                if cur_w > best:
                    best, hits[:] = cur_w, []
                hits.append(frozenset(masks[i] for i, _ in _iter_bits(r_bits)))
            return
        pivot = max((u for u, _ in _iter_bits(p_bits | x_bits)), key=lambda u: (p_bits & adj[u]).bit_count())
        for v, lsb in list(_iter_bits(p_bits & ~adj[pivot])):
            bk(r_bits | lsb, p_bits & adj[v], x_bits & adj[v], cur_w + wts[v])
            p_bits ^= lsb
            x_bits |= lsb

    bk(0, (1 << len(items)) - 1, 0, 0)
    return total_maximal, best, hits


def verify_small_polygons(max_n: int = 8, maximal_max_n: int = 7) -> dict[int, dict[str, int]]:
    """Exhaustively verify |F| <= T_{n-1} and full ear-star uniqueness on n = 4..max_n."""
    if not (_is_int_ge(max_n, 4) and _is_int_ge(maximal_max_n, 0)):
        raise ValueError(f"invalid polygon range: max_n={max_n!r}, maximal_max_n={maximal_max_n!r}")
    summary: dict[int, dict[str, int]] = {}
    for n in range(4, max_n + 1):
        weights, target = ear_set_weights(n), triangulation_count(n - 1)
        stars = {frozenset(mask for mask in weights if (mask >> i) & 1) for i in range(n)}
        if len(stars) != (2 if n == 4 else n) or any(sum(weights[m] for m in s) != target for s in stars):
            raise ValueError(f"full ear-star check failed at n={n}")
        best, hits = find_max_intersecting_families(weights, target)
        if best != target or set(hits) != stars:
            raise ValueError(f"extremizer check failed at n={n}: best={best}, hits={len(hits)}")
        entry = {"triangulations": triangulation_count(n), "ear_sets": len(weights), "max_size": best, "stars": len(stars)}
        if n <= maximal_max_n:
            maximal_count, bk_best, bk_hits = enumerate_maximal_intersecting_families(weights)
            if bk_best != target or set(bk_hits) != stars:
                raise ValueError(f"maximal enumeration mismatch at n={n}")
            entry["maximal_families"] = maximal_count
        summary[n] = entry
    return summary


def _projected_weights(weights: dict[int, int], has_e0: bool, e_mask: int) -> dict[int, int]:
    out: dict[int, int] = {}
    for mask, cnt in weights.items():
        if bool(mask & 1) == has_e0:
            out[mask & e_mask] = out.get(mask & e_mask, 0) + cnt
    return out


def _cross_compress_step(
    fam: set[int], pw: dict[int, int], ea: int, eb: int, ec: int | None, e_mask: int
) -> tuple[set[int], int]:
    ba, bb, bc = 1 << ea, 1 << eb, (1 << ec) if ec is not None else 0
    out: set[int] = set()
    for s in fam:
        if not (s & bb):
            out.add(s)
            continue
        s1, s2 = (s ^ bb) | ba, (((s ^ bb) | ba | bc) if bc else None)
        if s1 in fam or (s2 is not None and s2 in fam):
            out.add(s)
        else:
            out.update(c for c in (s1, s2) if c is not None and pw.get(c, 0) > 0)
    next_mask = e_mask ^ bb
    return {s & next_mask for s in out}, next_mask


def verify_cross_compression_counterexample() -> dict[str, int]:
    """Verify monotonicity (and non-equality) of cross-compression on the 10-gon example."""
    weights = ear_set_weights(10)
    generators = [sum(1 << i for i in g) for g in ((0, 5), (0, 2, 7), (3, 5, 7), (0, 3, 8), (2, 5, 8))]
    family = {m for m in weights if any((m & g) == g for g in generators)}
    total = check_ear_intersecting_family(10, family)
    if any(m not in family for m in weights if all(m & a for a in family)):
        raise ValueError("10-gon family is not maximal")
    degrees = [sum(weights[m] for m in family if (m >> i) & 1) for i in range(10)]
    h0, a0, t8, t9 = degrees[0], total - degrees[0], triangulation_count(8), triangulation_count(9)
    if (total, h0, degrees[5], a0) != (244, 188, 188, 56) or max(degrees[i] for i in range(10) if i not in (0, 5)) != 98:
        raise ValueError(f"unexpected 10-gon counts: total={total}, degrees={degrees}")
    if not (t8 < h0 < t9 - t8):
        raise ValueError("10-gon h0 is not in middle-degree range")

    e_mask = sum(1 << i for i in range(2, 9))
    u_fam, v_fam = {m & e_mask for m in family if m & 1}, {m & e_mask for m in family if not (m & 1)}
    pw_h, pw_a = _projected_weights(weights, True, e_mask), _projected_weights(weights, False, e_mask)
    if sum(pw_h[u] for u in u_fam) != h0 or sum(pw_a[v] for v in v_fam) != a0:
        raise ValueError("initial projection mismatch")
    for ea, eb, ec in ((2, 3, 4), (4, 5, 6), (6, 7, 8)):
        u_fam, e_mask = _cross_compress_step(u_fam, pw_h, ea, eb, ec, e_mask)
        v_fam, _ = _cross_compress_step(v_fam, pw_a, ea, eb, ec, e_mask | (1 << eb))
        pw_h, pw_a = _projected_weights(weights, True, e_mask), _projected_weights(weights, False, e_mask)
        if not all(u & v for u in u_fam for v in v_fam):
            raise ValueError(f"cross-intersection broken after {eb}->{ea}")

    w_u, w_v = sum(pw_h[u] for u in u_fam), sum(pw_a[v] for v in v_fam)
    if (w_u, w_v) != (203, 71) or not (w_u >= h0 and w_v >= a0) or not (h0 * a0 <= w_u * w_v <= t8 * (t9 - t8)):
        raise ValueError(f"compression/Borg check failed: ({w_u}, {w_v})")
    if [sorted({pw_a[s] for s in pw_a if s.bit_count() == r}) for r in range(1, 5)] != [[102], [43], [19], [9]]:
        raise ValueError("unexpected w_A level weights on E_0")
    reachable = {0}
    for s, w in pw_a.items():
        if s != 0:
            reachable |= {x + w for x in reachable}
    if a0 in reachable:
        raise ValueError(f"a0={a0} should be unreachable as a non-empty w_A subset sum")
    return {"total": total, "h0": h0, "a0": a0, "w_u": w_u, "w_v": w_v, "borg_rhs": t8 * (t9 - t8)}


def verify_step1_weight_identity(n_min: int = 6, n_max: int = 10) -> dict[int, int]:
    """Verify w_E(S_1(A)) + w_E(S_2(A)) == w_E(A) + w_E(A U {e_0}) for all separated A with 2 in A, 0 not in A."""
    if not (_is_int_ge(n_min, 6) and _is_int_ge(n_max, n_min)):
        raise ValueError(f"invalid Step-1 polygon range: n_min={n_min!r}, n_max={n_max!r}")
    counts: dict[int, int] = {}
    for n in range(n_min, n_max + 1):
        weights, checked = ear_set_weights(n), 0
        for mask in range(1 << n):
            if ((mask >> 2) & 1) and not (mask & 1) and _is_separated(mask, n):
                s1 = (mask ^ (1 << 2)) | (1 << 1)
                if weights.get(s1, 0) + weights.get(s1 | (1 << 3), 0) != weights.get(mask, 0) + weights.get(mask | 1, 0):
                    raise ValueError(f"Step-1 identity failed at n={n}, mask={bin(mask)}")
                checked += 1
        counts[n] = checked
    return counts


def _first_zero_return(mask: int, d: int) -> int | None:
    walk = 0
    for i in range(1, d + 1):
        walk += 1 if ((mask >> (i - 1)) & 1) else -1
        if walk == 0:
            return i
    return None


def frankl_reflect(mask: int, d: int) -> int | None:
    """Apply Frankl's prefix-walk reflection to A subset [d] with 1 not in A, or None if walk stays < 0."""
    if not (_is_int_ge(d, 2) and _is_int_ge(mask, 0) and mask < (1 << d) and (mask & 1) == 0):
        raise ValueError(f"invalid Frankl reflection input: mask={mask!r}, d={d!r}")
    t = _first_zero_return(mask, d)
    return None if t is None else mask ^ ((1 << t) - 1)


def verify_frankl_reflection(d_min: int = 2, d_max: int = 10) -> dict[int, tuple[int, int]]:
    """Exhaustively verify Frankl's reflection injection on 2^{[d]} for d in d_min..d_max."""
    if not (_is_int_ge(d_min, 2) and _is_int_ge(d_max, d_min)):
        raise ValueError(f"invalid Frankl dimension range: d_min={d_min!r}, d_max={d_max!r}")
    summary: dict[int, tuple[int, int]] = {}
    for d in range(d_min, d_max + 1):
        seen_images: dict[int, int] = {}
        never_zero, reflected = 0, 0
        for mask in range(0, 1 << d, 2):
            elems = [i for i in range(1, d + 1) if (mask >> (i - 1)) & 1]
            img = frankl_reflect(mask, d)
            if img is None:
                avail = [i for i in range(1, d + 1) if not ((mask >> (i - 1)) & 1)]
                if len(avail) < len(elems) or any(b >= a for b, a in zip(avail, elems)):
                    raise ValueError(f"greedy left-shift witness failed at d={d}, mask={bin(mask)}")
                never_zero += 1
            else:
                img_elems = [i for i in range(1, d + 1) if (img >> (i - 1)) & 1]
                if (img & 1) != 1 or img.bit_count() != mask.bit_count() or any(p > a for p, a in zip(img_elems, elems)):
                    raise ValueError(f"image invariant failed at d={d}, mask={bin(mask)}")
                if img in seen_images:
                    raise ValueError(f"Frankl reflection collision at d={d}: {bin(mask)} vs {bin(seen_images[img])}")
                seen_images[img] = mask
                t_back = _first_zero_return(img, d)
                if t_back is None or (img ^ ((1 << t_back) - 1)) != mask:
                    raise ValueError(f"inverse recovery failed at d={d}, mask={bin(mask)}")
                reflected += 1
        summary[d] = (never_zero, reflected)
    return summary


def main() -> int:
    rec = verify_discrete_recurrence_and_bounds(30, 30)
    rc_count = verify_range_cover_inequalities(15, 100)
    small = verify_small_polygons(8, 7)
    cx = verify_cross_compression_counterexample()
    step1 = verify_step1_weight_identity(6, 10)
    frankl = verify_frankl_reflection(2, 10)
    print("Exact Ear-Intersecting Kalai-Meagher Verifier: ALL CHECKS PASSED")
    print(f"  Discrete recurrence & bounds (a=1..30, b=0..30): {rec['pairs_checked']} pairs, {rec['ratio_checked']} ratio checks")
    print(f"  Range-Cover Catalan inequalities (n=15..100): 5 inequalities x {rc_count} values")
    print(
        "  Small polygons (n=4..8): "
        + ", ".join(f"n={n}(|T|={d['triangulations']}, max={d['max_size']}, stars={d['stars']})" for n, d in small.items())
    )
    print(
        f"  10-gon cross-compression monotonicity: (h0, a0)=({cx['h0']}, {cx['a0']}) -> "
        f"(w_H, w_A)=({cx['w_u']}, {cx['w_v']}), Borg {cx['h0'] * cx['a0']} <= {cx['w_u'] * cx['w_v']} <= {cx['borg_rhs']}"
    )
    print("  Step-1 exact weight identity (n=6..10): " + ", ".join(f"n={n}({c} sets)" for n, c in step1.items()))
    print(f"  Frankl reflection injection (d=2..10): {sum(a + b for a, b in frankl.values())} subsets verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
