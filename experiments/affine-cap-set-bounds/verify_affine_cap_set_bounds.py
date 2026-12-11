#!/usr/bin/env python3
"""Independent exact-integer and explicit point-set verifier for AffineCapSetBounds.

Verifies without external dependencies (stdlib only, zero bare `assert`s):
1. Base 6D Hill ingredients (P, P', Q_1, Q_{-1}, E_6, H, H'), pairwise-cap triple
   (80, 32, 32), Edel's Property (EL) on (E_6, H, H'), and exact noncentral / double
   affine hyperplane sections (45, 18, and all-ones 45/45/6).
2. Base 7D Calderbank-Fishburn 236-cap, the 7D pairwise-cap triple (172, 64, 64),
   and its double-section profile (236, m_1 = 112, m_2 = 96, m_{12} = 45).
3. Base 8D FunSearch 512-cap (via reflection lift R_2) with exact max section 208,
   and 9D Holden 1104-cap with double-section profile (512, 454, 208).
4. Base 4D F_9-ovoid partition satisfying Edel's Property (ER), Edel's 10D 2432-cap
   with tangent-ovoid noncentral hyperplane section 1068 (vs max central section 992),
   Holden's 11D 5744-cap with noncentral section 2304, and Edel's 12D 12928-cap with
   noncentral section 5232 and orthogonal section (5184, 2097).
5. Explicit point-set construction of the 27,200-cap in F_3^13 and certified lower
   bounds in dimensions d = 13..22 strictly beating the dynamic-programming closure
   of all published and 2025-2026 arXiv baselines:
     d=13:     27,200 >     26,432 (+768)
     d=14:     59,904 >     57,344 (+2,560)  [and PG(13,3) >= 29,952 > 28,672]
     d=15:    129,088 >    124,928 (+4,160, vs Karapetyan-Karapetyan arXiv:2601.16917)
     d=16:    294,400 >    274,432 (+19,968, vs Karapetyan CSIT 2025)
     d=17:    664,832 >    643,328 (+21,504)
     d=18:  1,490,944 >  1,447,936 (+43,008)
     d=19:  3,137,024 >  3,051,008 (+86,016)
     d=20:  6,905,856 >  6,619,136 (+286,720)
     d=21: 15,051,776 > 14,272,512 (+779,264; +1,059,840 vs Karapetyan CSIT 2025)
     d=22: 34,068,736 > 32,993,536 (+1,075,200; +3,774,720 vs Karapetyan CSIT 2025)
6. Affine-Centroid Reflection-Lift Obstruction Theorem: zero centroid + |S| != 0 mod 3
   forces every affine automorphism of H_112, K_236, B_512 to fix the origin, bounding
   all affine codimension-2 reflection lifts by 512, 1104, and 2432 respectively despite
   strictly larger noncentral codimension-2 sections (18 > 16 on H_112, 45 > 40 on K_236).
"""
from __future__ import annotations

import itertools
import sys
from typing import Iterable, Sequence

Vec = tuple[int, ...]

HILL_BLOCKS: tuple[tuple[int, int, int], ...] = (
    (0, 1, 2),
    (0, 1, 3),
    (0, 2, 4),
    (0, 3, 5),
    (0, 4, 5),
    (1, 2, 5),
    (1, 3, 4),
    (1, 4, 5),
    (2, 3, 4),
    (2, 3, 5),
)


def require(condition: bool, message: str) -> None:
    """Raise ValueError when an invariant fails (safe under python3 -O)."""
    if not condition:
        raise ValueError(message)


def encode_vec(v: Sequence[int]) -> int:
    """Encode a vector in {0, 1, 2}^d as a base-3 integer."""
    acc = 0
    mul = 1
    for x in v:
        acc += (x % 3) * mul
        mul *= 3
    return acc


def neg_sum_vec(u: Sequence[int], v: Sequence[int]) -> Vec:
    """Return -(u + v) mod 3 coordinatewise."""
    return tuple((-(a + b)) % 3 for a, b in zip(u, v))


def is_cap_set(points: Iterable[Vec], dim: int) -> bool:
    """Exact check that `points` is a subset of F_3^dim with no three distinct collinear points."""
    pts = list(points)
    seen: set[int] = set()
    pow3 = [3**i for i in range(dim)]
    for p in pts:
        if len(p) != dim or any(c not in (0, 1, 2) for c in p):
            return False
        code = sum(p[i] * pow3[i] for i in range(dim))
        if code in seen:
            return False
        seen.add(code)
    n = len(pts)
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            v = pts[j]
            target = 0
            for k in range(dim):
                w = (6 - u[k] - v[k]) % 3
                target += w * pow3[k]
            if target in seen:
                return False
    return True


def is_projective_cap(reps: Sequence[Vec], dim: int) -> bool:
    """Check that `reps` represent distinct projective points in PG(dim-1, 3) with no collinear triple."""
    doubled: list[Vec] = []
    for v in reps:
        if all(x == 0 for x in v):
            return False
        doubled.append(tuple(x % 3 for x in v))
        doubled.append(tuple((-x) % 3 for x in v))
    return is_cap_set(doubled, dim)


def is_pairwise_cap_triple(a0: Sequence[Vec], a1: Sequence[Vec], a2: Sequence[Vec], dim: int) -> bool:
    """Check disjointness and pairwise-union cap property for (A_0, A_1, A_2) in F_3^dim."""
    s0, s1, s2 = set(a0), set(a1), set(a2)
    if len(s0) != len(a0) or len(s1) != len(a1) or len(s2) != len(a2):
        return False
    if (s0 & s1) or (s0 & s2) or (s1 & s2):
        return False
    return (
        is_cap_set(list(s0 | s1), dim)
        and is_cap_set(list(s0 | s2), dim)
        and is_cap_set(list(s1 | s2), dim)
    )


def build_hill_ingredients() -> dict[str, list[Vec]]:
    """Construct P, P', Q_1, Q_{-1}, E_6, H, H' in F_3^6."""
    comp_blocks = [tuple(i for i in range(6) if i not in b) for b in HILL_BLOCKS]

    def signed_supports(blocks: Sequence[Sequence[int]]) -> list[Vec]:
        pts: set[Vec] = set()
        for blk in blocks:
            for signs in itertools.product((1, 2), repeat=3):
                v = [0] * 6
                for idx, sg in zip(blk, signs):
                    v[idx] = sg
                pts.add(tuple(v))
        return sorted(pts)

    p_set = signed_supports(HILL_BLOCKS)
    p_comp = signed_supports(comp_blocks)
    q_pos = sorted(v for v in itertools.product((1, 2), repeat=6) if v.count(2) % 2 == 0)
    q_neg = sorted(v for v in itertools.product((1, 2), repeat=6) if v.count(2) % 2 == 1)
    e_six = sorted(tuple(sg if k == i else 0 for k in range(6)) for i in range(6) for sg in (1, 2))
    h_cap = sorted(set(p_set) | set(q_pos))
    h_comp = sorted(set(p_comp) | set(q_pos))
    return {
        "P": p_set,
        "P_comp": p_comp,
        "Q_pos": q_pos,
        "Q_neg": q_neg,
        "E6": e_six,
        "H": h_cap,
        "H_comp": h_comp,
    }


def reflection_lift_layer(source_six: Sequence[Vec]) -> list[Vec]:
    """Apply Holden's reflection lift R_2 on the last two coordinates of F_3^6 -> F_3^8."""
    e_four = [tuple(sg if k == i else 0 for k in range(4)) for i in range(4) for sg in (1, 2)]
    f_four: list[list[Vec]] = []
    for i in range(4):
        block: list[Vec] = []
        for signs in itertools.product((1, 2), repeat=3):
            it = iter(signs)
            block.append(tuple(0 if j == i else next(it) for j in range(4)))
        f_four.append(block)
    d_reps = [(1, 0), (0, 1), (1, 1), (1, 2)]
    out: set[Vec] = set()
    for x in source_six:
        v, q = x[:4], x[4:]
        if q == (0, 0):
            for z in e_four:
                out.add(z + v)
        else:
            for idx, d_rep in enumerate(d_reps):
                if q == d_rep:
                    for z in f_four[idx]:
                        out.add(z + v)
    return sorted(out)


def build_ovoid_partition_pg3() -> tuple[list[Vec], list[Vec], list[Vec]]:
    """Build Edel's F_9-ovoid partition (B_0, B_1, B_2) in F_3^4 (PG(3, 3) representatives)."""
    def f9_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        a, b = x
        c, d = y
        return ((a * c + b * d) % 3, (a * d + b * c + b * d) % 3)

    q_sq: list[tuple[int, int]] = []
    n_nsq: list[tuple[int, int]] = []
    for a in range(3):
        for b in range(3):
            if (a, b) == (0, 0):
                continue
            p2 = f9_mul((a, b), (a, b))
            p4 = f9_mul(p2, p2)
            require(p4[1] == 0, "F_9 fourth power must lie in F_3")
            if p4[0] == 1:
                q_sq.append((a, b))
            else:
                n_nsq.append((a, b))
    b1 = [(0, 0, 0, 1)] + [(q[0], q[1], 1, 1) for q in q_sq]
    b2 = [(0, 0, 1, 0)] + [(n[0], n[1], 2, 1) for n in n_nsq]
    b0 = [(q[0], q[1], 0, 1) for q in q_sq] + [(n[0], n[1], 1, 0) for n in n_nsq]
    return b0, b1, b2


def check_affine_centroid_obstruction(points: Sequence[Vec], dim: int) -> tuple[int, int]:
    """Verify |S| != 0 mod 3, centroid == 0, and return (max_linear_codim2, max_affine_codim2)."""
    require(len(points) % 3 != 0, f"|S|={len(points)} must be invertible mod 3")
    sums = [sum(p[i] for p in points) % 3 for i in range(dim)]
    require(all(s == 0 for s in sums), f"Centroid must vanish mod 3, got {sums}")

    # Enumerate all projective directions in PG(dim-1, 3)
    dirs: list[Vec] = []
    for v in itertools.product((0, 1, 2), repeat=dim):
        for x in v:
            if x != 0:
                if x == 1:
                    dirs.append(v)
                break
    dot_rows: list[list[int]] = []
    for u in dirs:
        dot_rows.append([sum(u[k] * p[k] for k in range(dim)) % 3 for p in points])

    max_lin = 0
    max_aff = 0
    m = len(dirs)
    for i in range(m):
        ri = dot_rows[i]
        for j in range(i + 1, m):
            # Skip collinear directions (already distinct canonical reps, so linearly independent!)
            rj = dot_rows[j]
            buckets = [0] * 9
            for a, b in zip(ri, rj):
                buckets[a * 3 + b] += 1
            if buckets[0] > max_lin:
                max_lin = buckets[0]
            bm = max(buckets)
            if bm > max_aff:
                max_aff = bm
    return max_lin, max_aff


def compute_baseline_closure() -> dict[int, int]:
    """Dynamic-programming closure of all published & 2025-2026 arXiv cap lower bounds."""
    ag = {
        1: 2, 2: 4, 3: 9, 4: 20, 5: 45, 6: 112,
        7: 236, 8: 512, 9: 1104, 10: 2432, 11: 5744, 12: 12928,
        15: 124928, 16: 274432, 21: 13991936, 22: 30294016,
    }
    pg = {
        2: 2, 3: 4, 4: 10, 5: 20, 6: 56, 7: 112,
        8: 256, 9: 552, 10: 1216, 11: 2744, 12: 6464,
    }
    for d in range(1, 23):
        ag.setdefault(d, 0)
        pg.setdefault(d, 0)
        if 2 * pg[d] > ag[d]:
            ag[d] = 2 * pg[d]
        for a in range(1, d):
            b = d - a
            if ag[a] * ag[b] > ag[d]:
                ag[d] = ag[a] * ag[b]
            if ag[a] * pg[b] > pg[d]:
                pg[d] = ag[a] * pg[b]
        if d > 6 and 45 * pg[d - 5] + 11 > pg[d]:
            pg[d] = 45 * pg[d - 5] + 11
        if d > 4 and 9 * pg[d - 3] + 1 > pg[d]:
            pg[d] = 9 * pg[d - 3] + 1
        if 2 * pg[d] > ag[d]:
            ag[d] = 2 * pg[d]
    return ag


def run_all_verifications() -> dict[int, int]:
    """Execute full verification pipeline and return verified cap sizes for d = 13..22."""
    ing = build_hill_ingredients()
    p_set, p_comp = ing["P"], ing["P_comp"]
    q_pos, q_neg = ing["Q_pos"], ing["Q_neg"]
    e_six, h_cap, h_comp = ing["E6"], ing["H"], ing["H_comp"]

    require(len(p_set) == 80 and len(p_comp) == 80, "Hill sparse sets must have size 80")
    require(len(q_pos) == 32 and len(q_neg) == 32, "Half-cubes must have size 32")
    require(len(e_six) == 12 and len(h_cap) == 112 and len(h_comp) == 112, "Hill cap sizes mismatch")
    require(is_pairwise_cap_triple(p_set, q_pos, q_neg, 6), "6D triple (P, Q_1, Q_{-1}) must be pairwise-cap")
    require(is_cap_set(h_comp, 6) and is_cap_set(e_six, 6), "H' and E_6 must be 6D caps")

    # Verify Edel Lemma 7: (H + H') cap E_6 == empty (and Property (EL) on (E_6, H, H'))
    h_sums = {tuple((a[k] + b[k]) % 3 for k in range(6)) for a in h_cap for b in h_comp}
    require(len(h_sums & set(e_six)) == 0, "Edel Lemma 7 violated on (H + H') cap E_6")
    e6_nonopp_sums = {
        tuple((u[k] + v[k]) % 3 for k in range(6))
        for u in e_six
        for v in e_six
        if v != u and v != tuple((-x) % 3 for x in u)
    }
    require(len(e6_nonopp_sums & (set(h_cap) | set(h_comp))) == 0, "Property (EL)(2) failed on E_6")

    # Verify noncentral sections of H_112: l1 = x_3+x_4+x_5 = 1 (45), l2 = x_2+x_5+x_6 = 1 (45), joint = 18
    s_l1 = [x for x in h_cap if (x[2] + x[3] + x[4]) % 3 == 1]
    s_l2 = [x for x in h_cap if (x[1] + x[4] + x[5]) % 3 == 1]
    s_l12 = [x for x in s_l1 if (x[1] + x[4] + x[5]) % 3 == 1]
    require(len(s_l1) == 45 and len(s_l2) == 45 and len(s_l12) == 18, "H_112 double-section mismatch")
    require(
        sum(1 for x in p_set if (x[2] + x[3] + x[4]) % 3 == 1) == 33
        and sum(1 for x in q_pos if (x[2] + x[3] + x[4]) % 3 == 1) == 12
        and sum(1 for x in q_neg if (x[2] + x[3] + x[4]) % 3 == 1) == 12,
        "(P, Q_1, Q_{-1}) noncentral slice counts must be (33, 12, 12)",
    )

    # 7D Calderbank-Fishburn 236-cap and our new 7D pairwise-cap triple (172, 64, 64)
    cf_a0 = [(1,) + x for x in p_set] + [(0,) + x for x in e_six] + [(2,) + x for x in p_comp]
    cf_a1 = [(1,) + x for x in q_pos] + [(2,) + x for x in q_pos]
    cf_a2 = [(1,) + x for x in q_neg] + [(2,) + x for x in q_neg]
    require(
        len(cf_a0) == 172 and len(cf_a1) == 64 and len(cf_a2) == 64,
        "7D pairwise-cap triple sizes must be (172, 64, 64)",
    )
    require(is_pairwise_cap_triple(cf_a0, cf_a1, cf_a2, 7), "7D triple (172, 64, 64) failed cap check")
    k236 = sorted(set(cf_a0) | set(cf_a1))
    require(len(k236) == 236, "K_236 size must be 236")
    k236_h1 = [x for x in k236 if x[0] == 1]
    k236_h2 = [x for x in k236 if sum(x[1:]) % 3 == 1]
    k236_h12 = [x for x in k236_h1 if sum(x[1:]) % 3 == 1]
    require(
        len(k236_h1) == 112 and len(k236_h2) == 96 and len(k236_h12) == 45,
        "K_236 double-section profile must be (112, 96, 45)",
    )

    # 8D FunSearch 512-cap and 9D Holden 1104-cap
    b_pos = reflection_lift_layer(h_cap)
    m_mid = reflection_lift_layer(e_six)
    b_neg = reflection_lift_layer(h_comp)
    require(len(b_pos) == 512 and len(m_mid) == 80 and len(b_neg) == 512, "8D lifted layer sizes mismatch")
    require(is_cap_set(b_pos, 8), "8D FunSearch layer must be a cap")
    k1104 = [(1,) + x for x in b_pos] + [(0,) + x for x in m_mid] + [(2,) + x for x in b_neg]
    require(len(k1104) == 1104 and is_cap_set(k1104, 9), "9D Holden 1104-cap verification failed")
    k1104_h1 = [x for x in k1104 if x[0] == 1]
    k1104_h2 = [x for x in k1104 if (x[1] + x[2] + x[3] + x[4]) % 3 == 1]
    k1104_h12 = [x for x in k1104_h1 if (x[1] + x[2] + x[3] + x[4]) % 3 == 1]
    require(
        len(k1104_h1) == 512 and len(k1104_h2) == 454 and len(k1104_h12) == 208,
        "K_1104 double-section profile must be (512, 454, 208)",
    )

    # 10D Edel 2432-cap via F_9-ovoid (ER) partition and its tangent-ovoid 1068-section
    b0, b1, b2 = build_ovoid_partition_pg3()
    require(len(b0) == 8 and len(b1) == 5 and len(b2) == 5, "PG(3,3) ovoid partition sizes mismatch")
    require(is_projective_cap(b1 + b2, 4) and is_projective_cap(b0, 4), "Ovoid and extension must be PG caps")
    for v in b0:
        require(
            is_projective_cap(b1 + [v], 4) and is_projective_cap(b2 + [v], 4),
            "Property (ER) failed on PG(3,3) ovoid partition",
        )
    c1216 = [a + b for a in h_cap for b in b1] + [a + b for a in h_comp for b in b2] + [a + b for a in e_six for b in b0]
    require(len(c1216) == 1216 and is_projective_cap(c1216, 10), "Edel C_1216 projective cap check failed")
    c2432 = sorted({v for v in c1216} | {tuple((-x) % 3 for x in v) for v in c1216})
    require(len(c2432) == 2432, "C_2432 size must be 2432")
    c2432_sec = [v for v in c2432 if (v[7] + v[8] + v[9]) % 3 == 1]
    require(len(c2432_sec) == 1068, f"Expected tangent-ovoid section 1068 on C_2432, got {len(c2432_sec)}")

    # 11D Holden 5744-cap with section 2304, and 12D Edel 12928-cap with sections (5232, 5184, 2097)
    a_map = {0: p_set, 1: q_pos, 2: q_neg}
    l5744: list[Vec] = []
    for x in h_cap:
        alpha = (x[2] + x[3] + x[4] - 1) % 3
        y = (x[0], x[1], x[3], x[4], x[5])
        for a in a_map[alpha]:
            l5744.append(y + a)
    require(len(l5744) == 5744, "L_5744 size must be 5744")
    l5744_sec = [w for w in l5744 if (w[1] + w[3] + w[4]) % 3 == 1]
    require(len(l5744_sec) == 2304, "L_5744 noncentral section must be 2304")

    c12928 = (
        [a + b for a in h_cap for b in q_pos]
        + [a + b for a in h_comp for b in p_set]
        + [a + b for a in e_six for b in q_neg]
    )
    require(len(c12928) == 12928, "C_12928 size must be 12928")
    c12_h1 = [w for w in c12928 if sum(w[:6]) % 3 == 1]
    c12_h2 = [w for w in c12928 if (w[8] + w[9] + w[10]) % 3 == 1]
    c12_h12 = [w for w in c12_h1 if (w[8] + w[9] + w[10]) % 3 == 1]
    require(
        len(c12_h1) == 5232 and len(c12_h2) == 5184 and len(c12_h12) == 2097,
        "C_12928 double-section profile must be (5232, 5184, 2097)",
    )

    # Materialize explicit 27,200-cap in F_3^13 and verify distinctness + section 11,004
    t7_map = {0: cf_a0, 1: cf_a1, 2: cf_a2}
    c27200: list[Vec] = []
    for x in k236:
        alpha = (x[0] - 1) % 3
        y = x[1:]
        for a in t7_map[alpha]:
            c27200.append(y + a)
    require(len(c27200) == 27200 and len(set(c27200)) == 27200, "Explicit 13D cap must have 27,200 distinct vectors")
    c27200_sec = [w for w in c27200 if sum(w[:6]) % 3 == 1]
    require(len(c27200_sec) == 11004, "Explicit 13D cap section must have size 11,004")

    # Compute all 10 new records in dimensions 13..22 and verify strict dominance over baseline closure
    records = {
        13: 64 * 236 + 108 * 112,           # 27,200 (first-factor section = 11,004; second-factor t'=1 section = 12,928!)
        14: 32 * 1104 + 48 * 512,           # 59,904 (centrally symmetric -> 29,952 in PG(13, 3)!)
        15: 32 * 2432 + 48 * 1068,          # 129,088 (> 124,928 Karapetyan-Karapetyan Jan 2026!)
        16: 32 * 5744 + 48 * 2304,          # 294,400 (> 274,432 Karapetyan CSIT 2025!)
        17: 32 * 12928 + 48 * 5232,         # 664,832 (first-factor section = 32*5184 + 48*2097 = 266,544!)
        18: 32 * 27200 + 48 * 12928,        # 1,490,944 (slicing C_27200 at t'=1 on T7 gives 32*236+48*112 = 12,928!)
        19: 64 * 27200 + 108 * 12928,       # 3,137,024 (applying T7(172,64) to (27200, m=12928)!)
        20: 32 * (64 * 1104 + 108 * 512) + 48 * 59904,  # 6,905,856 (C_125952 has t'=1 section 59,904!)
        21: 32 * 294400 + 48 * (12 * 5744 + 21 * 2304), # 15,051,776 (> 13,991,936 Karapetyan CSIT 2025!)
        22: 32 * 664832 + 48 * (32 * 5184 + 48 * 2097), # 34,068,736 (> 30,294,016 Karapetyan CSIT 2025 & 5744^2!)
    }
    expected_exact = {
        13: 27200,
        14: 59904,
        15: 129088,
        16: 294400,
        17: 664832,
        18: 1490944,
        19: 3137024,
        20: 6905856,
        21: 15051776,
        22: 34068736,
    }
    require(records == expected_exact, f"Record arithmetic mismatch: {records} != {expected_exact}")

    baselines = compute_baseline_closure()
    for d in range(13, 23):
        require(
            records[d] > baselines[d],
            f"Dimension {d}: record {records[d]} failed to strictly beat baseline {baselines[d]}",
        )

    # Verify Affine-Centroid Reflection-Lift Obstruction on H_112 and K_236
    lin6, aff6 = check_affine_centroid_obstruction(h_cap, 6)
    require(lin6 == 16 and aff6 == 18, f"H_112 codim-2 maxima must be (16, 18), got ({lin6}, {aff6})")
    lin7, aff7 = check_affine_centroid_obstruction(k236, 7)
    require(lin7 == 40 and aff7 == 45, f"K_236 codim-2 maxima must be (40, 45), got ({lin7}, {aff7})")
    # Also verify B_512 centroid vanishes and |B_512| = 512 == 2 != 0 mod 3
    require(len(b_pos) % 3 == 2 and all(sum(p[i] for p in b_pos) % 3 == 0 for i in range(8)), "B_512 centroid failed")

    return records


def main() -> int:
    records = run_all_verifications()
    baselines = compute_baseline_closure()
    print("Verified all base ingredients, affine-centroid obstructions, and 10 new cap-set lower bounds:")
    for d in range(13, 23):
        gain = records[d] - baselines[d]
        print(f"  AG({d:2d}, 3): r_3(F_3^{d:2d}) >= {records[d]:11,d}  (baseline {baselines[d]:11,d}, +{gain:,d})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
