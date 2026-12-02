#!/usr/bin/env python3
"""Exact integer/rational companion verifier for our tolerant Tverberg lower bound:

    N(d, k, t) >= k * (t + d + 1) - (d - 2)   for all d >= 2, k >= 3, t >= 1,
    with planar base N(2, k, t) >= k * (t + 3).

Checks finite companion certificates (the 11-point pentagon multiset, an 11-point
strict-GP planar witness, finite bound comparisons, parabola face-killing samples,
and 3D general-position + sample hyperplane-lifting certificates); the universal
all-(d, k, t) theorem is formally proved in Lean 4 in TruthMines/TolerantTverberg/.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from typing import Sequence

Point = tuple[int, ...]
PlanarPoint = tuple[int, int]
SpatialPoint = tuple[int, int, int]

PENTAGON_VERTICES: tuple[PlanarPoint, ...] = ((100, 0), (31, 95), (-81, 59), (-81, -59), (31, -95))
PENTAGON_ORIGIN: PlanarPoint = (0, 0)
PLANAR_ELEVEN_WITNESS: tuple[PlanarPoint, ...] = (
    (50, -1), (50, 1), (14, 48), (12, 48), (-43, 26), (-44, 25),
    (-36, -35), (-35, -36), (24, -44), (25, -43), (1, 0),
)
SPATIAL_THIRTEEN_WITNESS: tuple[SpatialPoint, ...] = (
    (-30, 900, -27000), (-29, 841, -24389), (-18, 324, -5832), (-17, 289, -4913),
    (-6, 36, -216), (-5, 25, -125), (5, 25, 125), (6, 36, 216),
    (17, 289, 4913), (18, 324, 5832), (29, 841, 24389), (30, 900, 27000), (1, 450, 7),
)


def _require_ints(*values: int) -> None:
    if any(isinstance(v, bool) or not isinstance(v, int) for v in values):
        raise ValueError(f"expected integers, got {values!r}")


def orient_planar(a: PlanarPoint, b: PlanarPoint, c: PlanarPoint) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def orient_spatial(a: SpatialPoint, b: SpatialPoint, c: SpatialPoint, d: SpatialPoint) -> int:
    bx, by, bz = b[0] - a[0], b[1] - a[1], b[2] - a[2]
    cx, cy, cz = c[0] - a[0], c[1] - a[1], c[2] - a[2]
    dx, dy, dz = d[0] - a[0], d[1] - a[1], d[2] - a[2]
    return bx * (cy * dz - cz * dy) + by * (cz * dx - cx * dz) + bz * (cx * dy - cy * dx)


def verify_general_position_planar(points: Sequence[PlanarPoint]) -> int:
    n = len(points)
    if n < 3 or len(set(points)) != n:
        raise ValueError(f"need at least 3 distinct planar points, got {n}")
    triples = list(combinations(range(n), 3))
    for i, j, k in triples:
        if orient_planar(points[i], points[j], points[k]) == 0:
            raise ValueError(f"collinear triple at ({i}, {j}, {k})")
    return len(triples)


def verify_general_position_spatial(points: Sequence[SpatialPoint]) -> int:
    n = len(points)
    if n < 4 or len(set(points)) != n:
        raise ValueError(f"need at least 4 distinct spatial points, got {n}")
    quads = list(combinations(range(n), 4))
    for i, j, k, l in quads:
        if orient_spatial(points[i], points[j], points[k], points[l]) == 0:
            raise ValueError(f"coplanar quadruple at ({i}, {j}, {k}, {l})")
    return len(quads)


def verify_farkas_triple(
    points: Sequence[Point],
    parts: tuple[Sequence[int], Sequence[int], Sequence[int]],
    weights: tuple[Point, Point, Point],
) -> int:
    if len(parts) != 3 or len(weights) != 3:
        raise ValueError(f"Farkas triple requires exactly 3 parts and 3 weights, got {len(parts)} and {len(weights)}")
    if not points or any(not part for part in parts):
        raise ValueError("Farkas triple requires non-empty points and three non-empty parts")
    dim = len(points[0])
    if dim == 0 or any(len(pt) != dim for pt in points):
        raise ValueError("Farkas triple requires uniform positive point dimension")
    if any(i < 0 or i >= len(points) for part in parts for i in part):
        raise ValueError("Farkas triple point index out of range")
    if any(len(w) != dim for w in weights) or any(sum(w[c] for w in weights) != 0 for c in range(dim)):
        raise ValueError(f"invalid or non-zero-sum Farkas weights: {weights}")
    margin = sum(min(sum(w[c] * points[i][c] for c in range(dim)) for i in p) for p, w in zip(parts, weights))
    if margin <= 0:
        raise ValueError(f"Farkas margin must be positive, got {margin}")
    return margin


def _convex_hull_pts(pts: Sequence[PlanarPoint]) -> list[PlanarPoint]:
    ordered = sorted(set(pts))
    if len(ordered) <= 2:
        return ordered
    hull: list[PlanarPoint] = []
    for p in ordered:
        while len(hull) >= 2 and orient_planar(hull[-2], hull[-1], p) <= 0:
            hull.pop()
        hull.append(p)
    lower = len(hull)
    for p in reversed(ordered[:-1]):
        while len(hull) > lower and orient_planar(hull[-2], hull[-1], p) <= 0:
            hull.pop()
        hull.append(p)
    hull.pop()
    return hull


def _minkowski_separator(
    points: Sequence[PlanarPoint], left: Sequence[int], right: Sequence[int]
) -> PlanarPoint | None:
    hull = _convex_hull_pts([(points[a][0] - points[b][0], points[a][1] - points[b][1]) for a in left for b in right])
    if (0, 0) in hull:
        return None
    if len(hull) == 1:
        return (-hull[0][0], -hull[0][1])
    if len(hull) == 2:
        s, e = hull
        if orient_planar(s, e, (0, 0)) == 0:
            if min(s[0], e[0]) <= 0 <= max(s[0], e[0]) and min(s[1], e[1]) <= 0 <= max(s[1], e[1]):
                return None
            cands = ((-s[0], -s[1]), (-e[0], -e[1]))
        else:
            nx, ny = -(e[1] - s[1]), e[0] - s[0]
            cands = ((nx, ny), (-nx, -ny))
        for w in cands:
            if max(w[0] * points[a][0] + w[1] * points[a][1] for a in left) < min(
                w[0] * points[b][0] + w[1] * points[b][1] for b in right
            ):
                return w
        return None
    for i in range(len(hull)):
        s, e = hull[i], hull[(i + 1) % len(hull)]
        if orient_planar(s, e, (0, 0)) < 0:
            return (e[1] - s[1], -(e[0] - s[0]))
    return None


def _hull_halfspaces(points: Sequence[PlanarPoint], indices: Sequence[int]) -> list[tuple[int, int, int]]:
    hull = _convex_hull_pts([points[i] for i in indices])
    m = len(hull)
    if m == 1:
        x, y = hull[0]
        return [(1, 0, x), (-1, 0, -x), (0, 1, y), (0, -1, -y)]
    if m == 2:
        s, e = hull
        dx, dy = e[0] - s[0], e[1] - s[1]
        c = -dy * s[0] + dx * s[1]
        return [(-dy, dx, c), (dy, -dx, -c), (dx, dy, dx * s[0] + dy * s[1]), (-dx, -dy, -dx * e[0] - dy * e[1])]
    return [
        (-(hull[(i + 1) % m][1] - hull[i][1]), hull[(i + 1) % m][0] - hull[i][0],
         -(hull[(i + 1) % m][1] - hull[i][1]) * hull[i][0] + (hull[(i + 1) % m][0] - hull[i][0]) * hull[i][1])
        for i in range(m)
    ]


def find_farkas_triple_planar(
    points: Sequence[PlanarPoint], parts: tuple[Sequence[int], Sequence[int], Sequence[int]]
) -> tuple[PlanarPoint, PlanarPoint, PlanarPoint] | None:
    part_a, part_b, part_c = parts
    for pair, build in (
        ((part_a, part_b), lambda w: ((-w[0], -w[1]), w, (0, 0))),
        ((part_a, part_c), lambda w: ((-w[0], -w[1]), (0, 0), w)),
        ((part_b, part_c), lambda w: ((0, 0), (-w[0], -w[1]), w)),
    ):
        sep = _minkowski_separator(points, pair[0], pair[1])
        if sep is not None:
            weights = build(sep)
            verify_farkas_triple(points, parts, weights)
            return weights
    half_a, half_b, half_c = (_hull_halfspaces(points, p) for p in parts)
    for ax, ay, ba in half_a:
        for bx, by, bb in half_b:
            det = ax * by - ay * bx
            if det == 0:
                continue
            sign, lam_c = (1, det) if det > 0 else (-1, -det)
            for cx, cy, bc in half_c:
                lam_a, lam_b = -sign * (cx * by - cy * bx), -sign * (ax * cy - ay * cx)
                if lam_a > 0 and lam_b > 0 and lam_a * ba + lam_b * bb + lam_c * bc > 0:
                    weights = ((lam_a * ax, lam_a * ay), (lam_b * bx, lam_b * by), (lam_c * cx, lam_c * cy))
                    verify_farkas_triple(points, parts, weights)
                    return weights
    return None


def universal_lower_bound(d: int, k: int, t: int) -> int:
    _require_ints(d, k, t)
    if d < 2 or k < 3 or t < 1:
        raise ValueError(f"domain requires d >= 2, k >= 3, t >= 1; got ({d}, {k}, {t})")
    return k * (t + d + 1) - (d - 2)


def planar_lower_bound(k: int, t: int) -> int:
    return universal_lower_bound(2, k, t)


def soberon_lower_bound(d: int, k: int, t: int) -> int:
    _require_ints(d, k, t)
    if d < 1 or k < 2 or t < 1:
        raise ValueError(f"invalid parameters ({d}, {k}, {t})")
    return k * (t + d // 2 + 1)


def bereg_haghpanah_planar_bound(k: int, t: int) -> int:
    _require_ints(k, t)
    if k < 2 or t < 1:
        raise ValueError(f"invalid planar parameters ({k}, {t})")
    return k * (t + 2) + min(t, k // 2)


def mulzer_stein_lifted_bound(d: int, k: int, t: int) -> int:
    _require_ints(d, k, t)
    if d < 1 or k < 2 or t < 1:
        raise ValueError(f"invalid parameters ({d}, {k}, {t})")
    return k * (t + d + 1) - d


def verify_pentagon_multiset() -> dict[str, int]:
    """Verify all 7,776 multiset 3-partitions of the doubled integer pentagon + origin."""
    pts, all_idx = list(PENTAGON_VERTICES) + [PENTAGON_ORIGIN], list(range(6))
    for r in range(5):
        a, b, c = PENTAGON_VERTICES[r], PENTAGON_VERTICES[(r + 1) % 5], PENTAGON_VERTICES[(r + 2) % 5]
        if orient_planar(a, b, c) <= 0 or orient_planar(a, b, PENTAGON_ORIGIN) <= 0:
            raise ValueError(f"pentagon convexity or interior origin failed at rotation {r}")
    v_certs, e_pair_certs, e_triple_certs, chord_certs = [], [], [], []
    for r in range(5):
        nxt = (r + 1) % 5
        miss_r, miss_nxt = [i for i in all_idx if i != r], [i for i in all_idx if i != nxt]
        miss_both = [i for i in all_idx if i not in (r, nxt)]
        chord_parts = ([5, r, (r + 2) % 5], [r, (r + 3) % 5, (r + 4) % 5], [(r + d) % 5 for d in (1, 2, 3, 4)])
        certs = (
            find_farkas_triple_planar(pts, ([r], miss_r, miss_r)),
            find_farkas_triple_planar(pts, ([r, nxt], miss_both, miss_both)),
            find_farkas_triple_planar(pts, ([r, nxt], miss_r, miss_nxt)),
            find_farkas_triple_planar(pts, chord_parts),
        )
        if any(c is None for c in certs):
            raise ValueError(f"missing pentagon certificate at rotation {r}")
        v_certs.append(certs[0])
        e_pair_certs.append(certs[1])
        e_triple_certs.append(certs[2])
        chord_certs.append(certs[3])

    def face_kill(parts: list[list[int]]) -> bool:
        for p_idx in range(3):
            first, second = (q for q in range(3) if q != p_idx)
            for drop in range(len(parts[p_idx])):
                rem_p = parts[p_idx][:drop] + parts[p_idx][drop + 1 :]
                supp = set(rem_p)
                if 5 in supp or len(supp) > 2:
                    continue
                if len(supp) == 1:
                    v = next(iter(supp))
                    miss, other = (first, second) if v not in parts[first] else (second, first)
                    verify_farkas_triple(pts, (rem_p, parts[miss], parts[other]), (v_certs[v][0], v_certs[v][1], (0, 0)))
                    return True
                u, v = sorted(supp)
                if (v - u) % 5 in (1, 4):
                    es = u if (u + 1) % 5 == v else v
                    ee = (es + 1) % 5
                    for qa, qb in ((first, second), (second, first)):
                        if es not in parts[qa] and ee not in parts[qa]:
                            w = (e_pair_certs[es][0], e_pair_certs[es][1], (0, 0))
                            verify_farkas_triple(pts, (rem_p, parts[qa], parts[qb]), w)
                            return True
                        if es not in parts[qa] and ee not in parts[qb]:
                            verify_farkas_triple(pts, (rem_p, parts[qa], parts[qb]), e_triple_certs[es])
                            return True
        return False

    empty_deletion = face_killed = chord_triple = 0
    for cfg in product(((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)), repeat=5):
        parts: list[list[int]] = [[5], [], []]
        for r, (left, right) in enumerate(cfg):
            parts[left].append(r)
            parts[right].append(r)
        if min(len(p) for p in parts) <= 1:
            empty_deletion += 1
        elif face_kill(parts):
            face_killed += 1
        else:
            vs_origin = [x for x in parts[0] if x < 5]
            if len(vs_origin) != 2:
                raise ValueError(f"unexpected surviving origin part: {parts[0]}")
            rot = vs_origin[0] if (vs_origin[0] + 2) % 5 == vs_origin[1] else vs_origin[1]
            t_a, t_b = {5, rot, (rot + 2) % 5}, {rot, (rot + 3) % 5, (rot + 4) % 5}
            t_c = {(rot + d) % 5 for d in (1, 2, 3, 4)}
            matched = False
            for p_del in range(3):
                for drop in range(len(parts[p_del])):
                    rem = [list(parts[q]) for q in range(3)]
                    rem[p_del].pop(drop)
                    for qa, qb in ((1, 2), (2, 1)):
                        if set(rem[0]) <= t_a and set(rem[qa]) <= t_b and set(rem[qb]) <= t_c:
                            verify_farkas_triple(pts, (rem[0], rem[qa], rem[qb]), chord_certs[rot])
                            matched = True
                            break
                    if matched:
                        break
                if matched:
                    break
            if not matched:
                raise ValueError(f"uncovered pentagon partition: {parts}")
            chord_triple += 1
    return {
        "total": empty_deletion + face_killed + chord_triple,
        "empty_deletion": empty_deletion,
        "face_killed": face_killed,
        "chord_triple": chord_triple,
        "rotations_certified": 5,
    }


def _precompute_halfplanes(points: Sequence[PlanarPoint]) -> list[tuple[int, PlanarPoint]]:
    n, full, masks = len(points), (1 << len(points)) - 1, set()
    for i, j in combinations(range(n), 2):
        pos = sum((1 << r) for r in range(n) if r != i and r != j and orient_planar(points[i], points[j], points[r]) > 0)
        neg = full ^ pos ^ (1 << i) ^ (1 << j)
        for bits in range(4):
            add = ((1 << i) if (bits & 1) else 0) | ((1 << j) if (bits & 2) else 0)
            masks.update(m for m in (pos | add, neg | add) if 0 < m < full)
    out: list[tuple[int, PlanarPoint]] = []
    for m in sorted(masks):
        left, right = [i for i in range(n) if m & (1 << i)], [i for i in range(n) if not (m & (1 << i))]
        w = _minkowski_separator(points, left, right)
        if w is None:
            raise ValueError(f"half-plane mask {m} is not separable")
        verify_farkas_triple(points, (left, right, right), ((-w[0], -w[1]), w, (0, 0)))
        out.append((m, w))
    return out


def verify_planar_eleven_witness(points: Sequence[PlanarPoint] = PLANAR_ELEVEN_WITNESS) -> dict[str, int]:
    """Certify that every unordered 3-partition of the planar witness fails 1-tolerance."""
    n = len(points)
    if n < 4:
        raise ValueError(f"need at least 4 points for 3-partition certification, got {n}")
    if tuple(points) == PLANAR_ELEVEN_WITNESS and any(not (-44 <= x <= 50 and -44 <= y <= 50) for x, y in points):
        raise ValueError("default planar witness outside [-44, 50]^2")
    triples_checked = verify_general_position_planar(points)
    halfplanes, full = _precompute_halfplanes(points), (1 << n) - 1
    total = empty_deletion = two_way = three_way = 0
    for mask_a in range(1, 1 << n, 2):
        rem = full ^ mask_a
        if rem == 0:
            continue
        lead = (rem & -rem).bit_length() - 1
        rest = sub = rem ^ (1 << lead)
        while True:
            mask_b, mask_c = sub | (1 << lead), rem ^ (sub | (1 << lead))
            if mask_c:
                total += 1
                if mask_a.bit_count() <= 1 or mask_b.bit_count() <= 1 or mask_c.bit_count() <= 1:
                    empty_deletion += 1
                else:
                    certified, masks = False, (mask_a, mask_b, mask_c)
                    for ai, bi in ((0, 1), (0, 2), (1, 2)):
                        if any(((masks[ai] & ~m) | (masks[bi] & m)).bit_count() <= 1 for m, _w in halfplanes):
                            two_way += 1
                            certified = True
                            break
                    if not certified:
                        parts = tuple([i for i in range(n) if mask & (1 << i)] for mask in masks)
                        for drop in range(n):
                            if find_farkas_triple_planar(points, tuple([i for i in p if i != drop] for p in parts)) is not None:
                                three_way += 1
                                certified = True
                                break
                    if not certified:
                        raise ValueError(f"found 1-tolerant 3-partition: masks={masks}")
            if sub == 0:
                break
            sub = (sub - 1) & rest
    return {
        "points": n,
        "triples_checked": triples_checked,
        "halfplanes_certified": len(halfplanes),
        "total_partitions": total,
        "empty_deletion": empty_deletion,
        "two_way": two_way,
        "three_way": three_way,
    }


def verify_bounds_and_parabola_capacity(max_d: int = 10, max_k: int = 25, max_t: int = 25) -> dict[str, int]:
    """Verify strict bound improvements, parabola capacity, and exact parabola face-killing."""
    _require_ints(max_d, max_k, max_t)
    if max_d < 2 or max_k < 3 or max_t < 1:
        raise ValueError(f"empty verification range: max_d={max_d}, max_k={max_k}, max_t={max_t}")
    triples_compared = 0
    for d in range(2, max_d + 1):
        for k in range(3, max_k + 1):
            for t in range(1, max_t + 1):
                ours = universal_lower_bound(d, k, t)
                if ours != planar_lower_bound(k, t) + (d - 2) * (k - 1):
                    raise ValueError(f"lifting recurrence failed at ({d}, {k}, {t})")
                if ours != mulzer_stein_lifted_bound(d, k, t) + 2:
                    raise ValueError(f"+2 improvement over Mulzer-Stein+lift failed at ({d}, {k}, {t})")
                if ours <= soberon_lower_bound(d, k, t) or (d == 2 and ours <= bereg_haghpanah_planar_bound(k, t)):
                    raise ValueError(f"strict dominance failed at ({d}, {k}, {t})")
                triples_compared += 1
    exceptions = [
        (k, t) for k in range(3, max_k + 1) for t in range(1, max_t + 1) if (2 * t + 3) * (k - 1) < k * (t + 3) - 1
    ]
    if exceptions != [(3, 1)]:
        raise ValueError(f"expected unique capacity exception [(3, 1)], got {exceptions}")
    parabola_faces = 0
    for m in (5, 7):
        parabola, all_idx = [(r, r * r) for r in range(m)], list(range(m))
        for a in range(m):
            others = [r for r in all_idx if r != a]
            verify_farkas_triple(parabola, ([a], others, others), ((2 * a, -1), (-2 * a, 1), (0, 0)))
            parabola_faces += 1
        for a in range(m - 1):
            miss_a, miss_b = [r for r in all_idx if r != a], [r for r in all_idx if r != a + 1]
            verify_farkas_triple(parabola, ([a, a + 1], miss_a, miss_b), ((4 * a + 2, -2), (-2 * a, 1), (-2 * a - 2, 1)))
            parabola_faces += 1
        if any(Fraction(m - 1 - r, m - 1) + Fraction(r, m - 1) != 1 for r in range(m)):
            raise ValueError("wrap-around barycentric identity failed")
        wrap_w = ((-2 * (m - 1) ** 2, 2 * (m - 1)), ((m - 1) ** 2 + 1, -(m - 1)), ((m - 1) ** 2 - 1, -(m - 1)))
        verify_farkas_triple(parabola, ([0, m - 1], list(range(1, m)), list(range(0, m - 1))), wrap_w)
        parabola_faces += 1
    return {
        "triples_compared": triples_compared,
        "capacity_pairs_passing": (max_k - 2) * max_t - len(exceptions),
        "capacity_exceptions": len(exceptions),
        "parabola_faces_certified": parabola_faces,
    }


def lift_planar_farkas_to_spatial(
    points_spatial: Sequence[SpatialPoint],
    planar_parts: tuple[Sequence[int], Sequence[int], Sequence[int]],
    apex_parts: tuple[Sequence[int], Sequence[int], Sequence[int]],
    planar_weights: tuple[PlanarPoint, PlanarPoint, PlanarPoint],
) -> tuple[SpatialPoint, SpatialPoint, SpatialPoint]:
    """Lift a planar Farkas triple across H = {z = 0} with apexes strictly in {z > 0}."""
    apex_free = next((idx for idx in range(3) if not apex_parts[idx]), None)
    if apex_free is None:
        raise ValueError("hyperplane lifting requires at least one apex-free part")
    needed_z = 0
    for idx in range(3):
        if idx == apex_free or not apex_parts[idx]:
            continue
        wx, wy = planar_weights[idx]
        planar_min = min(wx * points_spatial[i][0] + wy * points_spatial[i][1] for i in planar_parts[idx])
        for a in apex_parts[idx]:
            ax, ay, az = points_spatial[a]
            if az <= 0:
                raise ValueError(f"apex point {a} must have z > 0, got {az}")
            deficit = planar_min - (wx * ax + wy * ay)
            if deficit > 0:
                needed_z = max(needed_z, (deficit + az - 1) // az)
    z_slope = needed_z + 1
    lifted = tuple((planar_weights[i][0], planar_weights[i][1], -2 * z_slope if i == apex_free else z_slope) for i in range(3))
    verify_farkas_triple(points_spatial, tuple(list(planar_parts[i]) + list(apex_parts[i]) for i in range(3)), lifted)
    return lifted


def verify_spatial_lifting_and_witness() -> dict[str, int]:
    """Verify strict 3D general position of the 13-point witness and hyperplane lifting."""
    spatial_quads = verify_general_position_spatial(SPATIAL_THIRTEEN_WITNESS)
    lifted_plane: list[SpatialPoint] = [(x, y, 0) for x, y in PLANAR_ELEVEN_WITNESS] + [(0, 0, 100), (1, 0, 100)]
    scale = 10000
    perturbed_lifted: list[SpatialPoint] = [
        (scale * x, scale * y, (i + 1) ** 3) for i, (x, y) in enumerate(PLANAR_ELEVEN_WITNESS)
    ] + [(0, 0, 10**8), (scale, scale, 10**8 + 1)]
    perturbed_quads = verify_general_position_spatial(perturbed_lifted)
    samples = (
        ([0, 4, 10], [1, 2, 6, 7], [3, 5, 8, 9]), ([0, 5, 10], [1, 2, 6, 8], [3, 4, 7, 9]),
        ([0, 6, 10], [1, 3, 5, 8], [2, 4, 7, 9]), ([0, 2, 7, 10], [1, 4, 6, 9], [3, 5, 8]),
        ([0, 3, 8, 10], [1, 5, 7], [2, 4, 6, 9]),
    )
    lifted_certified = 0
    for sample in samples:
        found = None
        for drop in range(len(PLANAR_ELEVEN_WITNESS)):
            surv = tuple([i for i in p if i != drop] for p in sample)
            if all(surv):
                cert = find_farkas_triple_planar(PLANAR_ELEVEN_WITNESS, surv)
                if cert is not None:
                    found = (surv, cert)
                    break
        if found is None:
            raise ValueError(f"sample planar partition failed to certify: {sample}")
        rem_parts, planar_cert = found
        for apex_left, apex_right in (([11, 12], []), ([11], [12]), ([12], [11]), ([], [11, 12])):
            apex_parts = ([], apex_left, apex_right)
            weights_spatial = lift_planar_farkas_to_spatial(lifted_plane, rem_parts, apex_parts, planar_cert)
            verify_farkas_triple(perturbed_lifted, tuple(rem_parts[i] + apex_parts[i] for i in range(3)), weights_spatial)
            lifted_certified += 1
    return {
        "spatial_witness_quadruples": spatial_quads,
        "lifted_partitions_certified": lifted_certified,
        "perturbed_lifted_quadruples": perturbed_quads,
    }


def main() -> int:
    pentagon = verify_pentagon_multiset()
    planar = verify_planar_eleven_witness()
    bounds = verify_bounds_and_parabola_capacity()
    spatial = verify_spatial_lifting_and_witness()
    print(f"Pentagon multiset: {pentagon['total']} certified (empty={pentagon['empty_deletion']}, face={pentagon['face_killed']}, chord_triple={pentagon['chord_triple']})")
    print(f"Planar 11-point witness: {planar['triples_checked']} triples GP, {planar['total_partitions']} 3-partitions certified (empty={planar['empty_deletion']}, 2-way={planar['two_way']}, 3-way={planar['three_way']})")
    print(f"Bounds & parabola (finite check): {bounds['triples_compared']} (d,k,t) triples strictly improved, {bounds['capacity_pairs_passing']} capacity pairs pass (unique exception (3,1)), {bounds['parabola_faces_certified']} parabola faces certified")
    print(f"Spatial 13-point GP & sample lifting: {spatial['spatial_witness_quadruples']} quadruples GP on 13-point set, {spatial['lifted_partitions_certified']} sample lifted 3D Farkas certs verified ({spatial['perturbed_lifted_quadruples']} perturbed-lift quadruples GP; full N(3,3,1)>=14 proved via Lean lifting)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
