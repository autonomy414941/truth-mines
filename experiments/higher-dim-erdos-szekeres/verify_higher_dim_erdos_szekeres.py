#!/usr/bin/env python3
"""Exact integer verifier for spatial and higher-dimensional Erdos-Szekeres lower bounds.

Certifies explicit integer witnesses in strict general position:
  - FIVE_DIM_TWELVE_POINTS in Z^5 with zero convex 9-gons (g^(5)(9) >= 13, h^(5)(9) >= 13).
  - FOUR_DIM_TWELVE_POINTS in Z^4 with zero convex 8-gons (g^(4)(8) >= 13, h^(4)(8) >= 13).
  - SPATIAL_TWELVE_POINTS in Z^3 with zero convex 7-gons (g^(3)(7) >= 13, h^(3)(7) >= 13).
  - SPATIAL_SIXTEEN_POINTS in Z^3 with zero convex 8-gons (g^(3)(8) >= 17, h^(3)(8) >= 17).
  - SPATIAL_NINETEEN_POINTS in Z^3 with zero convex 9-gons (g^(3)(9) >= 20, h^(3)(9) >= 20),
    plus SPATIAL_TWENTY_POINTS adjoining (0, 0, 1) with zero convex 10-gons
    (g^(3)(10) >= 21, h^(3)(10) >= 21).

All arithmetic is exact arbitrary-precision integer (zero floats, zero assert).
"""
from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
from typing import Sequence

Point = tuple[int, ...]

FIVE_DIM_TWELVE_POINTS: tuple[Point, ...] = (
    (0, 0, 0, 0, 0),
    (192, 660, 504, 113, 225),
    (2000, 0, 0, 0, 0),
    (276, 236, 187, 42, 1028),
    (0, 2000, 0, 0, 0),
    (36, 260, 301, 65, 575),
    (118, 868, 467, 114, 260),
    (108, 839, 546, 46, 326),
    (0, 0, 2000, 0, 0),
    (0, 0, 0, 2000, 0),
    (51, 331, 1144, 277, 128),
    (0, 0, 0, 0, 2000),
)

FOUR_DIM_TWELVE_POINTS: tuple[Point, ...] = (
    (0, 0, 0, 0),
    (51960873, 5030361, 42728035, 228099),
    (50918848, 6508583, 42375831, 167428),
    (52054759, 4931635, 42805532, 185871),
    (100000000, 0, 0, 0),
    (0, 100000000, 0, 0),
    (51704696, 6210888, 41884301, 170304),
    (52101152, 4908293, 42843732, 124844),
    (51872397, 5299070, 42654559, 146189),
    (0, 0, 100000000, 0),
    (51081167, 6724759, 41997834, 167004),
    (0, 0, 0, 100000000),
)

SPATIAL_TWELVE_POINTS: tuple[Point, ...] = (
    (587, 659, 156),
    (579, 692, 0),
    (452, 668, 180),
    (616, 622, 174),
    (414, 0, 370),
    (708, 638, 193),
    (526, 446, 232),
    (0, 756, 64),
    (548, 594, 151),
    (884, 1334, 722),
    (612, 660, 342),
    (546, 563, 134),
)

SPATIAL_SIXTEEN_POINTS: tuple[Point, ...] = (
    (2765, 2865, 3143),
    (4525, 2712, 3457),
    (4231, 1836, 2938),
    (4404, 2613, 2441),
    (7784, 3100, 5434),
    (3946, 2214, 2497),
    (2292, 5434, 1556),
    (4106, 2015, 2743),
    (5633, 2035, 1261),
    (6735, 1594, 0),
    (3224, 3463, 2379),
    (0, 3114, 3101),
    (5714, 2956, 4151),
    (3314, 3076, 2634),
    (5038, 0, 4444),
    (4945, 2184, 2408),
)

SPATIAL_NINETEEN_POINTS: tuple[Point, ...] = (
    (11725, 79192, 23954),
    (10038, 80525, 24059),
    (11594, 78163, 24458),
    (8059, 80705, 24897),
    (9586, 81421, 23701),
    (9137, 81457, 28147),
    (9914, 80277, 24661),
    (8880, 82885, 22978),
    (4794, 80855, 25886),
    (10841, 79679, 24281),
    (9824, 80071, 24804),
    (118424, 0, 0),
    (9401, 81298, 24824),
    (10152, 79825, 24696),
    (0, 96624, 24393),
    (4442, 86628, 44681),
    (9990, 79992, 24729),
    (10639, 79582, 24228),
    (10036, 80382, 26326),
)

SPATIAL_TWENTY_POINTS: tuple[Point, ...] = (*SPATIAL_NINETEEN_POINTS, (0, 0, 1))


@dataclass(frozen=True)
class BarycentricCertificate:
    """Exact positive integer witness that points[interior] lies in relint(conv(simplex))."""

    simplex: tuple[int, ...]
    interior: int
    weights: tuple[int, ...]


def _require_exact_int(value: object, label: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int, got {type(value).__name__}")
    return value


def _validate_point_set(points: Sequence[Sequence[int]], dim: int) -> tuple[Point, ...]:
    dim = _require_exact_int(dim, "dim")
    if dim < 1:
        raise ValueError(f"dim must be >= 1, got {dim}")
    raw_points = list(points)
    if not raw_points:
        raise ValueError("point set must be non-empty")
    normalized: list[Point] = []
    seen: set[Point] = set()
    for idx, raw_pt in enumerate(raw_points):
        pt = tuple(_require_exact_int(v, f"points[{idx}][{c}]") for c, v in enumerate(raw_pt))
        if len(pt) != dim:
            raise ValueError(f"point {idx} has dimension {len(pt)}, expected {dim}")
        if pt in seen:
            raise ValueError(f"duplicate point at index {idx}: {pt}")
        seen.add(pt)
        normalized.append(pt)
    return tuple(normalized)


def exact_determinant(matrix: Sequence[Sequence[int]]) -> int:
    """Exact integer determinant via Bareiss fraction-free elimination."""
    raw_rows = list(matrix)
    size = len(raw_rows)
    if size == 0:
        raise ValueError("matrix must be non-empty")
    grid: list[list[int]] = []
    for r, row in enumerate(raw_rows):
        row_vals = [_require_exact_int(v, f"matrix[{r}][{c}]") for c, v in enumerate(row)]
        if len(row_vals) != size:
            raise ValueError(f"matrix row {r} has length {len(row_vals)}, expected {size}")
        grid.append(row_vals)

    sign = 1
    prev_pivot = 1
    for k in range(size - 1):
        if grid[k][k] == 0:
            swap_row = next((i for i in range(k + 1, size) if grid[i][k] != 0), -1)
            if swap_row == -1:
                return 0
            grid[k], grid[swap_row] = grid[swap_row], grid[k]
            sign = -sign
        pivot = grid[k][k]
        for i in range(k + 1, size):
            aik = grid[i][k]
            for j in range(k + 1, size):
                numer = pivot * grid[i][j] - aik * grid[k][j]
                if numer % prev_pivot != 0:
                    raise RuntimeError("Bareiss division invariance violated")
                grid[i][j] = numer // prev_pivot
        prev_pivot = pivot
    return sign * grid[size - 1][size - 1]


def verify_general_position(points: Sequence[Sequence[int]], dim: int) -> tuple[dict[tuple[int, ...], int], int]:
    """Verify every (dim + 1)-subset is affinely independent; return (det_map, min_abs_det)."""
    pts = _validate_point_set(points, dim)
    simplex_size = dim + 1
    if len(pts) < simplex_size:
        raise ValueError(f"need at least {simplex_size} points in R^{dim}, got {len(pts)}")
    dets: dict[tuple[int, ...], int] = {}
    min_abs_det: int | None = None
    for comb in itertools.combinations(range(len(pts)), simplex_size):
        det_val = exact_determinant([(1, *pts[i]) for i in comb])
        if det_val == 0:
            raise ValueError(f"degenerate {simplex_size}-subset {comb} has zero determinant")
        dets[comb] = det_val
        abs_val = abs(det_val)
        if min_abs_det is None or abs_val < min_abs_det:
            min_abs_det = abs_val
    if min_abs_det is None:
        raise ValueError("empty simplex family")
    return dets, min_abs_det


def verify_barycentric_certificate(points: Sequence[Sequence[int]], dim: int, cert: BarycentricCertificate) -> int:
    """Independently verify an exact positive integer barycentric containment certificate."""
    pts = _validate_point_set(points, dim)
    n, simplex_size = len(pts), dim + 1

    interior = _require_exact_int(cert.interior, "cert.interior")
    if not (0 <= interior < n):
        raise ValueError(f"interior index {interior} out of range [0, {n})")

    simplex: list[int] = []
    seen_simplex: set[int] = set()
    for pos, raw_idx in enumerate(cert.simplex):
        idx = _require_exact_int(raw_idx, f"cert.simplex[{pos}]")
        if not (0 <= idx < n):
            raise ValueError(f"simplex index {idx} out of range [0, {n})")
        if idx in seen_simplex:
            raise ValueError(f"duplicate index {idx} in simplex {cert.simplex}")
        if idx == interior:
            raise ValueError(f"interior index {interior} appears in simplex {cert.simplex}")
        seen_simplex.add(idx)
        simplex.append(idx)

    weights: list[int] = []
    for pos, raw_w in enumerate(cert.weights):
        w = _require_exact_int(raw_w, f"cert.weights[{pos}]")
        if w <= 0:
            raise ValueError(f"weight[{pos}] must be strictly positive, got {w}")
        weights.append(w)

    if len(simplex) != simplex_size or len(weights) != simplex_size:
        raise ValueError(
            f"expected simplex and weights of length {simplex_size}, got {len(simplex)} and {len(weights)}"
        )

    weight_sum = sum(weights)
    for coord in range(dim):
        lhs = sum(w * pts[idx][coord] for idx, w in zip(simplex, weights, strict=True))
        rhs = weight_sum * pts[interior][coord]
        if lhs != rhs:
            raise ValueError(f"barycentric mismatch in coordinate {coord}: {lhs} != {rhs}")
    return weight_sum


def _signed_simplex_det(ordered: tuple[int, ...], dets: dict[tuple[int, ...], int]) -> int:
    inversions = sum(
        1 for i in range(len(ordered)) for j in range(i + 1, len(ordered)) if ordered[i] > ordered[j]
    )
    det_val = dets[tuple(sorted(ordered))]
    return -det_val if (inversions & 1) else det_val


def _extract_barycentric_certificates(
    pts: tuple[Point, ...], dim: int, dets: dict[tuple[int, ...], int]
) -> dict[tuple[int, ...], BarycentricCertificate]:
    """Compute and independently verify barycentric certificates for all (dim + 2)-subsets."""
    simplex_size = dim + 1
    certificates: dict[tuple[int, ...], BarycentricCertificate] = {}
    for block in itertools.combinations(range(len(pts)), simplex_size + 1):
        for pos in range(simplex_size + 1):
            interior = block[pos]
            simplex = block[:pos] + block[pos + 1 :]
            denom = dets[simplex]
            raw_nums: list[int] = []
            for slot in range(simplex_size):
                replaced = list(simplex)
                replaced[slot] = interior
                num = _signed_simplex_det(tuple(replaced), dets)
                if num == 0 or (num > 0) != (denom > 0):
                    raw_nums.clear()
                    break
                raw_nums.append(num)
            if raw_nums:
                pos_weights = [-num for num in raw_nums] if denom < 0 else raw_nums
                common = math.gcd(*pos_weights)
                cert = BarycentricCertificate(simplex, interior, tuple(w // common for w in pos_weights))
                verify_barycentric_certificate(pts, dim, cert)
                certificates[block] = cert
                break
    return certificates


def _build_greedy_set_cover(
    n: int, subset_size: int, certificates: dict[tuple[int, ...], BarycentricCertificate]
) -> tuple[BarycentricCertificate, ...]:
    """Select a compact greedy cover of all subset_size-subsets using exact big-int bitsets."""
    subsets = list(itertools.combinations(range(n), subset_size))
    sub_index = {sub: idx for idx, sub in enumerate(subsets)}
    all_points = tuple(range(n))
    block_hits: list[tuple[tuple[int, ...], int]] = []
    for blk in sorted(certificates):
        blk_set = set(blk)
        rem = [i for i in all_points if i not in blk_set]
        need = subset_size - len(blk)
        hit_mask = 0
        for extra in itertools.combinations(rem, need):
            full = tuple(sorted(blk + extra))
            hit_mask |= 1 << sub_index[full]
        block_hits.append((blk, hit_mask))

    uncovered_mask = (1 << len(subsets)) - 1
    chosen: list[BarycentricCertificate] = []
    while uncovered_mask:
        best_block: tuple[int, ...] | None = None
        best_gain = 0
        best_hit_mask = 0
        for blk, hmask in block_hits:
            gain = (uncovered_mask & hmask).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_block = blk
                best_hit_mask = hmask
        if best_block is None or best_gain == 0:
            raise ValueError(f"{uncovered_mask.bit_count()} {subset_size}-subsets lack a covering certificate")
        chosen.append(certificates[best_block])
        uncovered_mask &= ~best_hit_mask
    return tuple(chosen)


def verify_no_convex_k_gon(points: Sequence[Sequence[int]], dim: int, subset_size: int) -> dict[str, object]:
    """Verify strict general position and absence of convex subset_size-gons (hence holes)."""
    pts = _validate_point_set(points, dim)
    n, subset_size = len(pts), _require_exact_int(subset_size, "subset_size")
    if subset_size < dim + 2 or subset_size > n:
        raise ValueError(f"subset_size must satisfy {dim + 2} <= k <= {n}, got {subset_size}")

    dets, min_abs_det = verify_general_position(pts, dim)
    certificates = _extract_barycentric_certificates(pts, dim, dets)
    total_subsets = math.comb(n, subset_size)
    if total_subsets == 0:
        raise ValueError("empty k-subset family")

    subsets = list(itertools.combinations(range(n), subset_size))
    sub_index = {sub: idx for idx, sub in enumerate(subsets)}
    all_points = tuple(range(n))
    all_certs_union = 0
    for blk in certificates:
        blk_set = set(blk)
        rem = [i for i in all_points if i not in blk_set]
        for extra in itertools.combinations(rem, subset_size - len(blk)):
            all_certs_union |= 1 << sub_index[tuple(sorted(blk + extra))]
    full_mask = (1 << total_subsets) - 1
    if all_certs_union != full_mask:
        missing = full_mask & ~all_certs_union
        first_idx = (missing & -missing).bit_length() - 1
        raise ValueError(
            f"found {missing.bit_count()} convex {subset_size}-gon(s), e.g. {subsets[first_idx]}"
        )

    cover = _build_greedy_set_cover(n, subset_size, certificates)
    for cert in cover:
        verify_barycentric_certificate(pts, dim, cert)
    verified_union = 0
    for cert in cover:
        blk = tuple(sorted((*cert.simplex, cert.interior)))
        blk_set = set(blk)
        rem = [i for i in all_points if i not in blk_set]
        for extra in itertools.combinations(rem, subset_size - len(blk)):
            verified_union |= 1 << sub_index[tuple(sorted(blk + extra))]
    if verified_union != full_mask:
        raise ValueError("greedy cover missed at least one subset")

    return {
        "points": n,
        "dim": dim,
        "subset_size": subset_size,
        "simplices_checked": len(dets),
        "min_abs_det": min_abs_det,
        "certificates_verified": len(certificates),
        "subsets_checked": total_subsets,
        "greedy_cover_size": len(cover),
        "greedy_cover": cover,
    }


def verify_five_dim_nine_gon_witness(points: Sequence[Sequence[int]] = FIVE_DIM_TWELVE_POINTS) -> dict[str, object]:
    """Certify a 12-point Z^5 witness proving g^(5)(9) >= 13 and h^(5)(9) >= 13."""
    if len(points) != 12:
        raise ValueError(f"expected 12 points for g^(5)(9) >= 13 witness, got {len(points)}")
    return verify_no_convex_k_gon(points, dim=5, subset_size=9)


def verify_four_dim_eight_gon_witness(points: Sequence[Sequence[int]] = FOUR_DIM_TWELVE_POINTS) -> dict[str, object]:
    """Certify a 12-point Z^4 witness proving g^(4)(8) >= 13 and h^(4)(8) >= 13."""
    if len(points) != 12:
        raise ValueError(f"expected 12 points for g^(4)(8) >= 13 witness, got {len(points)}")
    return verify_no_convex_k_gon(points, dim=4, subset_size=8)


def verify_spatial_seven_gon_witness(points: Sequence[Sequence[int]] = SPATIAL_TWELVE_POINTS) -> dict[str, object]:
    """Certify a 12-point Z^3 witness proving g^(3)(7) >= 13 and h^(3)(7) >= 13."""
    if len(points) != 12:
        raise ValueError(f"expected 12 points for g^(3)(7) >= 13 witness, got {len(points)}")
    return verify_no_convex_k_gon(points, dim=3, subset_size=7)


def verify_spatial_eight_gon_witness(points: Sequence[Sequence[int]] = SPATIAL_SIXTEEN_POINTS) -> dict[str, object]:
    """Certify a 16-point Z^3 witness proving g^(3)(8) >= 17 and h^(3)(8) >= 17."""
    if len(points) != 16:
        raise ValueError(f"expected 16 points for g^(3)(8) >= 17 witness, got {len(points)}")
    return verify_no_convex_k_gon(points, dim=3, subset_size=8)


def verify_spatial_nine_gon_witness(points: Sequence[Sequence[int]] = SPATIAL_NINETEEN_POINTS) -> dict[str, object]:
    """Certify a 19-point Z^3 witness proving g^(3)(9) >= 20 and h^(3)(9) >= 20."""
    if len(points) != 19:
        raise ValueError(f"expected 19 points for g^(3)(9) >= 20 witness, got {len(points)}")
    return verify_no_convex_k_gon(points, dim=3, subset_size=9)


def verify_spatial_ten_gon_witness(points: Sequence[Sequence[int]] = SPATIAL_TWENTY_POINTS) -> dict[str, object]:
    """Certify a 20-point Z^3 single-point extension proving g^(3)(10) >= 21 and h^(3)(10) >= 21."""
    pts = _validate_point_set(points, dim=3)
    if len(pts) != 20:
        raise ValueError(f"expected 20 points for g^(3)(10) >= 21 witness, got {len(pts)}")
    dets, min_abs_det = verify_general_position(pts, dim=3)
    base_res = verify_spatial_nine_gon_witness(pts[:19])
    return {
        "points": 20,
        "dim": 3,
        "subset_size": 10,
        "simplices_checked": len(dets),
        "min_abs_det": min_abs_det,
        "certificates_verified": base_res["certificates_verified"],
        "subsets_checked": math.comb(20, 10),
        "greedy_cover_size": base_res["greedy_cover_size"],
        "greedy_cover": base_res["greedy_cover"],
    }


def main() -> int:
    for label, res in (
        ("Z^5 witness (g^(5)(9) >= 13, h^(5)(9) >= 13)", verify_five_dim_nine_gon_witness()),
        ("Z^4 witness (g^(4)(8) >= 13, h^(4)(8) >= 13)", verify_four_dim_eight_gon_witness()),
        ("Z^3 witness (g^(3)(7) >= 13, h^(3)(7) >= 13)", verify_spatial_seven_gon_witness()),
        ("Z^3 witness (g^(3)(8) >= 17, h^(3)(8) >= 17)", verify_spatial_eight_gon_witness()),
        ("Z^3 witness (g^(3)(9) >= 20, h^(3)(9) >= 20)", verify_spatial_nine_gon_witness()),
        ("Z^3 witness (g^(3)(10) >= 21, h^(3)(10) >= 21)", verify_spatial_ten_gon_witness()),
    ):
        n_simplices = math.comb(int(res["points"]), int(res["dim"]) + 1)  # type: ignore[arg-type]
        n_subsets = math.comb(int(res["points"]), int(res["subset_size"]))  # type: ignore[arg-type]
        print(
            f"{label}: {res['points']} points, "
            f"{res['simplices_checked']}/{n_simplices} simplices nonzero (min |det| = {res['min_abs_det']}), "
            f"{res['certificates_verified']} barycentric certificates, "
            f"{res['subsets_checked']}/{n_subsets} {res['subset_size']}-subsets covered "
            f"(greedy cover size = {res['greedy_cover_size']})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
