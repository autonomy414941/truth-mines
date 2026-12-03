#!/usr/bin/env python3
"""Exact verifier for the hexagonal multi-witness percolation certificate.

Model: unit-range Poisson (Gilbert) graph.  Hexagons of side a <= 1/2 sit on a
triangular lattice; each is cut into 6 * N^2 equilateral microtriangles.  The
Poisson process is thinned so that every microtriangle is empty with the exact
rational probability z.  Every probability below is then an integer polynomial
in z, evaluated with outward-rounded fixed-point enclosures of z^n, so a PASS
is a certified strict inequality.

Example:
    python3 verify.py --N 48 --a 39/100 --l 9/4 --D 96 --workers 32 --json final.json

AUDIT.md gives the proof chain and the meaning of every check.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import multiprocessing as mp
import sys
import time
from dataclasses import dataclass
from fractions import Fraction

import numpy as np

LIMB_BITS = 31
MAX_D = 1024  # keeps every int64 limb dot product below 2**61


class CertificateError(Exception):
    """An internal consistency check failed, so no verdict can be given."""


# ----------------------------------------------------------------------------
# The cube {0,1}^3.  Coordinate k of the outgoing vector belongs to forward
# direction r = k - 1.  A point is the bit mask of its coordinates equal to 1;
# a family of points is an 8-bit mask over the 8 points.

def popcount(x: int) -> int:
    return bin(x).count("1")


def is_upset(fam: int) -> bool:
    return all(fam >> (x | 1 << k) & 1 for x in range(8) if fam >> x & 1 for k in range(3))


def upset_coef(fam: int, t: int) -> int:
    """c with P(X in fam) = sum over t of c * P(X_k = 0 for every k in t)."""
    return sum((-1) ** popcount(t & o) for o in range(8) if fam >> o & 1 and (o | t) == 7)


def describe(fam: int) -> str:
    """Minimal elements of an upset, each written as bits for r = -1, 0, +1."""
    mins = [o for o in range(8) if fam >> o & 1
            and not any(fam >> p & 1 and p != o and p & o == p for p in range(8))]
    return "up{" + ",".join("".join(str(o >> k & 1) for k in range(3)) for o in mins) + "}"


ALL_UPSETS = [f for f in range(256) if is_upset(f)]
UPSETS = [f for f in ALL_UPSETS if f not in (0, 255)]
SIZE = [popcount(f) for f in UPSETS]
COEF = [[upset_coef(f, t) for t in range(8)] for f in UPSETS]
# CHECK[u] . H = 8 * D^3 * (P(X in U, E) - |U|/8 * P(E)); the test is CHECK . H > 0.
CHECK = [[8 * COEF[u][t] - (SIZE[u] if t == 0 else 0) for t in range(8)] for u in range(len(UPSETS))]
ATOM = [[upset_coef(1 << o, t) for t in range(8)] for o in range(8)]

if len(ALL_UPSETS) != 20 or len(UPSETS) != 18:
    raise CertificateError("upset enumeration of {0,1}^3 is wrong")
if [upset_coef(255, t) for t in range(8)] != [1, 0, 0, 0, 0, 0, 0, 0]:
    raise CertificateError("Moebius coefficients do not sum to the identity")


def mirror_set(t: int) -> int:
    """Swap the coordinates of r = -1 and r = +1."""
    return (t & 1) << 2 | (t & 2) | (t >> 2 & 1)


def prob_upset(fam: int, p: Fraction) -> Fraction:
    return sum((p ** popcount(o) * (1 - p) ** (3 - popcount(o)) for o in range(8) if fam >> o & 1),
               Fraction(0))


# ----------------------------------------------------------------------------
# Thinned vacancy model (bit-for-bit replay rule)

@dataclass(frozen=True)
class Model:
    N: int
    a: Fraction
    l: Fraction
    D: int
    S: int
    sqrt3: Fraction
    x: int
    zn: int  # vacancy of one microtriangle: z = zn / S

    @property
    def M(self) -> int:
        return 6 * self.N * self.N


def make_model(N: int, a: Fraction, l: Fraction, D: int, S: int = 10 ** 14,
               sqrt3: Fraction = Fraction(1732050807, 10 ** 9)) -> Model:
    if N < 1:
        raise ValueError("N must be at least 1")
    if not 1 <= D <= MAX_D:
        raise ValueError(f"D must lie in 1..{MAX_D}")
    if not 0 < a <= Fraction(1, 2):
        raise ValueError("the hexagon side a must satisfy 0 < a <= 1/2")
    if l <= 0:
        raise ValueError("the intensity l must be positive")
    if S < 2:
        raise ValueError("S must be at least 2")
    if not (sqrt3 > 0 and sqrt3 * sqrt3 < 3):
        raise ValueError("the sqrt(3) bound s must satisfy s > 0 and s^2 < 3")
    x = math.floor(S * l * a * a * sqrt3 / (4 * N * N))
    zn = S - x - (-(x * x) // (2 * S))
    if not 0 < zn < S:
        raise ValueError("the thinned vacancy z must lie strictly between 0 and 1")
    # z >= 1 - y + y^2/2 >= exp(-y) with y = x/S <= l a^2 s / (4 N^2) < true mean.
    if 2 * S * zn < 2 * S * S - 2 * S * x + x * x:
        raise CertificateError("z is below 1 - y + y^2/2")
    return Model(N, a, l, D, S, sqrt3, x, zn)


def bin_table(model: Model) -> list[int]:
    """b(m) = floor(D * (1 - U_m / S)) with U_0 = S and U_{m+1} = ceil(U_m * z)."""
    out, u = [], model.S
    for _ in range(model.M + 1):
        out.append(model.D * (model.S - u) // model.S)
        u = -(-u * model.zn // model.S)
    return out


def power_enclosure(model: Model, bits: int) -> tuple[list[int], list[int]]:
    """lo[n] <= 2^bits * z^n <= hi[n] for n = 0..M, by outward rounding."""
    lo, hi = [], []
    low = high = 1 << bits
    for _ in range(model.M + 1):
        lo.append(low)
        hi.append(high)
        low = low * model.zn // model.S
        high = -(-high * model.zn // model.S)
    return lo, hi


def check_bins(model: Model, bins: list[int], hi: list[int], bits: int) -> None:
    """Every bin must satisfy b(m) / D <= 1 - z^m (the thinning probability is <= 1)."""
    one = 1 << bits
    for m, b in enumerate(bins):
        if not 0 <= b < model.D or b * one > model.D * (one - hi[m]):
            raise CertificateError(f"bin b({m}) = {b} is not certified below D * (1 - z^{m})")


def to_limbs(values: list[int], k: int) -> np.ndarray:
    mask = (1 << LIMB_BITS) - 1
    return np.array([[v >> (LIMB_BITS * j) & mask for v in values] for j in range(k)], dtype=np.int64)


def dot_limbs(cnt: np.ndarray, limbs: np.ndarray) -> int:
    parts = limbs @ cnt
    return sum(int(p) << (LIMB_BITS * j) for j, p in enumerate(parts))


# ----------------------------------------------------------------------------
# Geometry in the oblique basis e1 = (1, 0), e2 = (1/2, sqrt(3)/2), unit a/N.
# Microtriangle (x, y, 0) has vertices (x,y), (x+1,y), (x,y+1);
# microtriangle (x, y, 1) has vertices (x+1,y), (x,y+1), (x+1,y+1).

def tri_vertices(t: tuple[int, int, int]) -> tuple[tuple[int, int], ...]:
    x, y, o = t
    if o == 0:
        return (x, y), (x + 1, y), (x, y + 1)
    return (x + 1, y), (x, y + 1), (x + 1, y + 1)


def tri_key(vertices) -> tuple[int, int, int]:
    vs = set(vertices)
    x = min(v[0] for v in vs)
    y = min(v[1] for v in vs)
    key = (x, y, 0 if (x, y) in vs else 1)
    if set(tri_vertices(key)) != vs:
        raise CertificateError(f"{sorted(vs)} is not a lattice microtriangle")
    return key


def rot60(p: tuple[int, int]) -> tuple[int, int]:
    return -p[1], p[0] + p[1]


def mirror(p: tuple[int, int]) -> tuple[int, int]:
    """Reflection in the axis through the hexagon centre and (N, N)."""
    return p[1], p[0]


def map_tri(f, t):
    return tri_key(f(v) for v in tri_vertices(t))


@dataclass
class Geometry:
    N: int
    tris: list
    V: np.ndarray       # (M, 3, 2) vertex coordinates
    CU: np.ndarray      # (M, 3) first coordinate of the vertices of the forward neighbour
    CV: np.ndarray      # (M, 3) second coordinate of the same
    rot: np.ndarray     # (6, M): rot[k][j] = index of rot60^k(microtriangle j)
    mirror: np.ndarray  # (M,)


def build_geometry(N: int) -> Geometry:
    sector = ([(x, y, 0) for x in range(N) for y in range(N - x)]
              + [(x, y, 1) for x in range(N - 1) for y in range(N - 1 - x)])
    tris, cur = [], sector
    for _ in range(6):
        tris.extend(cur)
        cur = [map_tri(rot60, t) for t in cur]
    if cur != sector:
        raise CertificateError("six rotations of the sector do not return to the sector")
    index = {t: i for i, t in enumerate(tris)}
    M = 6 * N * N
    if len(tris) != M or len(index) != M:
        raise CertificateError("the six sectors overlap")
    for x, y, o in tris:  # 3 * centroid lies in the hexagon |u|, |v|, |u + v| <= 3N
        cu, cv = 3 * x + 1 + o, 3 * y + 1 + o
        if max(abs(cu), abs(cv), abs(cu + cv)) > 3 * N:
            raise CertificateError(f"microtriangle {(x, y, o)} leaves the hexagon")
    rot1 = np.array([index[map_tri(rot60, t)] for t in tris], dtype=np.int64)
    rot = np.empty((6, M), dtype=np.int64)
    rot[0] = np.arange(M)
    for k in range(1, 6):
        rot[k] = rot1[rot[k - 1]]
    mir = np.array([index[map_tri(mirror, t)] for t in tris], dtype=np.int64)
    V = np.array([tri_vertices(t) for t in tris], dtype=np.int64)
    return Geometry(N, tris, V, V[:, :, 0] + N, V[:, :, 1] + N, rot, mir)


def qmax_of(model: Model) -> int:
    """Largest integer Q with Q * (a/N)^2 <= 1; squared distance is Q (a/N)^2."""
    return math.floor(Fraction(model.N * model.N) / (model.a * model.a))


def entrance_mask(geom: Geometry, qmax: int, i: int) -> np.ndarray:
    """A_i in the forward neighbour's own coordinates: microtriangles all of whose
    vertices lie within distance 1 of all three vertices of parent microtriangle i."""
    ok = np.ones(len(geom.tris), dtype=bool)
    for pu, pv in geom.V[i]:
        du = geom.CU - pu
        dv = geom.CV - pv
        ok &= ((du * du + du * dv + dv * dv) <= qmax).all(axis=1)
    return ok


# ----------------------------------------------------------------------------
# Per-state moments

def prefix3(h: np.ndarray) -> np.ndarray:
    return h.cumsum(0).cumsum(1).cumsum(2)


def tslice(arr: np.ndarray, t: int) -> np.ndarray:
    """Restrict a 3-d prefix table to the axes in t; other axes take their last cell,
    which carries no constraint."""
    return np.ravel(arr[tuple(slice(None) if t >> k & 1 else arr.shape[k] - 1 for k in range(3))])


def tweights(w: list, t: int) -> np.ndarray:
    """Number of thresholds v in {0..D-1}^t represented by each cell of the grid of t."""
    arr = np.ones(1, dtype=np.float64)
    for k in range(3):
        if t >> k & 1:
            arr = np.multiply.outer(arr, w[k])
    return arr.ravel()


def weighted_count(n: np.ndarray, wt: np.ndarray, size: int) -> np.ndarray:
    """Exact integer histogram of exponents n with integer weights (all sums < 2^53)."""
    f = np.bincount(n, weights=wt, minlength=size)
    cnt = f.astype(np.int64)
    if not np.array_equal(cnt, f):
        raise CertificateError("weighted exponent count is not an exact integer")
    return cnt


@dataclass
class Context:
    model: Model
    geom: Geometry
    qmax: int
    m0: np.ndarray      # |A_i| for every i
    bins: list
    btrip: np.ndarray   # (M, 3): b[j, r] for r = -1, 0, +1
    shape: tuple        # cells per axis after compression to the b-values present
    codes: np.ndarray   # flat cell of each microtriangle
    wts: list           # per t: thresholds represented by each cell
    nP: list            # per t: M - c_t(v) over the cells of t
    S_lo: list
    S_hi: list
    LO: np.ndarray
    HI: np.ndarray
    bits: int


_SHARED = {}


def _sizes_chunk(rng):
    geom, qmax = _SHARED["geom"], _SHARED["qmax"]
    return [int(entrance_mask(geom, qmax, i).sum()) for i in range(*rng)]


def _chunks(n: int, size: int) -> list[tuple[int, int]]:
    return [(s, min(s + size, n)) for s in range(0, n, size)]


def prepare(model: Model, limbs: int = 4, workers: int = 1, compress: bool = True) -> Context:
    if limbs < 2:
        raise ValueError("at least two limbs are required")
    N, D, M = model.N, model.D, model.M
    geom = build_geometry(N)
    qmax = qmax_of(model)
    if workers > 1:
        _SHARED.update(geom=geom, qmax=qmax)
        with mp.get_context("fork").Pool(workers) as pool:
            m0 = np.array([s for part in pool.map(_sizes_chunk, _chunks(M, 256)) for s in part],
                          dtype=np.int64)
    else:
        m0 = np.array([int(entrance_mask(geom, qmax, i).sum()) for i in range(M)], dtype=np.int64)
    if not np.array_equal(m0[geom.mirror], m0):
        raise CertificateError("entrance sizes are not mirror symmetric")
    bits = LIMB_BITS * limbs - 1
    bins = bin_table(model)
    lo, hi = power_enclosure(model, bits)
    check_bins(model, bins, hi, bits)
    g = np.array(bins, dtype=np.int64)
    btrip = np.stack([g[m0[geom.rot[1]]], g[m0], g[m0[geom.rot[5]]]], axis=1)
    # Prefix counts change only at b-values that occur, so threshold v_k is replaced by
    # the cell [B_k[c], B_k[c+1] - 1] of breakpoints B_k (B_k[0] = 0, end D), weighted
    # by its width.  Without compression every cell is one threshold.
    ranks, w = [], []
    for k in range(3):
        B = np.unique(np.concatenate([[0], btrip[:, k]])) if compress else np.arange(D)
        ranks.append(np.searchsorted(B, btrip[:, k]))
        w.append(np.diff(np.append(B, D)).astype(np.float64))
    shape = tuple(len(x) for x in w)
    codes = (ranks[0] * shape[1] + ranks[1]) * shape[2] + ranks[2]
    ccum = prefix3(np.bincount(codes, minlength=math.prod(shape)).reshape(shape))
    LO, HI = to_limbs(lo, limbs), to_limbs(hi, limbs)
    wts, nP, S_lo, S_hi = [], [], [], []
    for t in range(8):
        wts.append(tweights(w, t))
        n = M - tslice(ccum, t)
        cnt = weighted_count(n, wts[t], M + 1)
        nP.append(n)
        S_lo.append(dot_limbs(cnt, LO))
        S_hi.append(dot_limbs(cnt, HI))
    return Context(model, geom, qmax, m0, bins, btrip, shape, codes, wts, nP, S_lo, S_hi, LO, HI, bits)


def state_H(ctx: Context, i: int):
    """H_t = D^3 * P(X_k = 0 for k in t, E_i), as an interval in units of 2^-bits.

    P(beta <= v, E_i) = z^(M - c(v)) - z^(M - c(v) + a_i(v)) with c, a_i the prefix
    counts of b-triples over the hexagon and over A_i; summing over the thresholds
    v in {0..D-1}^t gives D^|t| * P(all of t fail, E_i)."""
    D, M = ctx.model.D, ctx.model.M
    idx = np.flatnonzero(entrance_mask(ctx.geom, ctx.qmax, i))
    if idx.size == 0:
        return i, 0, None, None
    acum = prefix3(np.bincount(ctx.codes[idx], minlength=math.prod(ctx.shape)).reshape(ctx.shape))
    Hlo, Hhi = [], []
    for t in range(8):
        cnt = weighted_count(ctx.nP[t] + tslice(acum, t), ctx.wts[t], M + 1)
        r_lo, r_hi = dot_limbs(cnt, ctx.LO), dot_limbs(cnt, ctx.HI)
        w = D ** (3 - popcount(t))
        Hlo.append(w * (ctx.S_lo[t] - r_hi))
        Hhi.append(w * (ctx.S_hi[t] - r_lo))
    return i, int(idx.size), Hlo, Hhi


def _states_chunk(states):
    return [state_H(_SHARED["ctx"], i) for i in states]


def lin_bound(coefs, Hlo, Hhi, lower: bool) -> int:
    return sum(c * (Hlo[t] if (c > 0) == lower else Hhi[t]) for t, c in enumerate(coefs) if c)


def judge(Hlo, Hhi):
    """Per upset: (certified pass, lower bound of P(U | E) - |U|/8, upper bound of P(U | E))."""
    if Hlo[0] <= 0:
        raise CertificateError("P(E_i) is not certified positive")
    for o in range(8):
        if lin_bound(ATOM[o], Hlo, Hhi, lower=False) < 0:
            raise CertificateError("an atom of the outgoing law has negative upper bound")
    out = []
    for u in range(len(UPSETS)):
        c_lo = lin_bound(CHECK[u], Hlo, Hhi, lower=True)
        slack_lo = Fraction(c_lo, 8 * (Hhi[0] if c_lo >= 0 else Hlo[0]))
        p_hi = lin_bound(COEF[u], Hlo, Hhi, lower=False)
        prob_hi = Fraction(p_hi, Hlo[0] if p_hi >= 0 else Hhi[0])
        out.append((c_lo > 0, slack_lo, prob_hi))
    return out


def explicit_p(low: list[Fraction]) -> Fraction | None:
    """Largest dyadic p found with P_p(U) <= low[u] for all 18 upsets (None if p = 1/2 fails)."""
    half = Fraction(1, 2)
    if any(prob_upset(f, half) >= low[u] for u, f in enumerate(UPSETS)):
        return None
    lo, hi = half, Fraction(1)
    for _ in range(400):
        mid = (lo + hi) / 2
        if all(prob_upset(f, mid) <= low[u] for u, f in enumerate(UPSETS)):
            lo = mid
        else:
            hi = mid
        if lo > half and hi - lo < Fraction(1, 2 ** 40):
            break
    return lo if lo > half else None


# ----------------------------------------------------------------------------

def run(model: Model, workers: int = 1, scope: str = "all", limbs: int = 4,
        max_states: int | None = None, per_state: str | None = None, compress: bool = True) -> dict:
    t0 = time.time()
    ctx = prepare(model, limbs, workers, compress)
    t1 = time.time()
    M, D = model.M, model.D
    nonempty = [i for i in range(M) if ctx.m0[i] >= 1]
    states = nonempty
    if max_states is not None and max_states < len(nonempty):
        step = len(nonempty) / max_states
        states = sorted({nonempty[int(k * step)] for k in range(max_states)})
    if workers > 1:
        _SHARED["ctx"] = ctx
        size = max(1, min(64, len(states) // (4 * workers) or 1))
        with mp.get_context("fork").Pool(workers) as pool:
            raw = [r for part in pool.imap(_states_chunk, [states[s:e] for s, e in _chunks(len(states), size)])
                   for r in part]
    else:
        raw = [state_H(ctx, i) for i in states]
    t2 = time.time()

    H = {i: (lo, hi) for i, _, lo, hi in raw}
    sym_pairs = 0
    for i, (lo, hi) in H.items():
        j = int(ctx.geom.mirror[i])
        if j in H:
            lo2, hi2 = H[j]
            if any(lo2[t] != lo[mirror_set(t)] or hi2[t] != hi[mirror_set(t)] for t in range(8)):
                raise CertificateError(f"mirror symmetry fails between states {i} and {j}")
            sym_pairs += 1

    in_R = {i: ctx.bins[int(ctx.m0[i])] >= 1 for i in states}
    digest = hashlib.sha256()
    rows, worst = [], []
    low = {"all": [None] * 18, "reachable": [None] * 18}
    failed = {"all": 0, "reachable": 0}
    tests = {"all": 0, "reachable": 0}
    passing = []
    for i, mA, lo, hi in raw:
        x, y, o = ctx.geom.tris[i]
        digest.update(f"{i},{x},{y},{o},{mA},{','.join(map(str, lo))},{','.join(map(str, hi))}\n".encode())
        res = judge(lo, hi)
        n_fail = sum(1 for ok, _, _ in res if not ok)
        u_min = min(range(18), key=lambda u: res[u][1])
        for sc in ("all", "reachable"):
            if sc == "reachable" and not in_R[i]:
                continue
            tests[sc] += 18
            failed[sc] += n_fail
            for u in range(18):
                cand = Fraction(SIZE[u], 8) + res[u][1]
                if low[sc][u] is None or cand < low[sc][u]:
                    low[sc][u] = cand
        if n_fail == 0:
            passing.append(i)
        worst.append((res[u_min][1], i, u_min))
        rows.append((i, x, y, o, mA, ctx.bins[mA], int(in_R[i]), float(res[u_min][1]),
                     describe(UPSETS[u_min]), n_fail))
    worst.sort()

    partial = len(states) < len(nonempty)
    verdicts = {}
    p_val = {}
    for sc in ("all", "reachable"):
        p = explicit_p(low[sc]) if tests[sc] and failed[sc] == 0 else None
        p_val[sc] = p
        if partial:
            verdicts[sc] = "PARTIAL"
        else:
            verdicts[sc] = "PASS" if tests[sc] and failed[sc] == 0 and p is not None else "FAIL"

    seed = None
    pool_seed = [i for i in passing if scope == "all" or in_R[i]]
    if pool_seed:
        best = max(pool_seed, key=lambda i: int(ctx.m0[i]))
        seed = {"state": list(ctx.geom.tris[best]), "entrance_size": int(ctx.m0[best]),
                "root_microtriangles": [list(ctx.geom.tris[int(ctx.geom.rot[k][best])]) for k in range(6)]}

    if per_state:
        with open(per_state, "w") as fh:
            fh.write("index,x,y,o,entrance_size,bin,reachable,min_slack_lower,worst_upset,failed_tests\n")
            for r in rows:
                fh.write(",".join(str(v) for v in r) + "\n")

    def frac(q):
        return None if q is None else {"fraction": f"{q.numerator}/{q.denominator}", "float": float(q)}

    return {
        "verdict": verdicts[scope],
        "scope": scope,
        "verdicts": verdicts,
        "parameters": {"N": model.N, "a": str(model.a), "l": str(model.l), "D": model.D},
        "thinning": {"S": model.S, "sqrt3_lower": str(model.sqrt3), "x": model.x,
                     "z": f"{model.zn}/{model.S}", "qmax": ctx.qmax},
        "precision_bits": ctx.bits,
        "threshold_cells": list(ctx.shape),
        "microtriangles": M,
        "states_with_empty_entrance": M - len(nonempty),
        "states_verified": len(states),
        "states_reachable": sum(1 for i in states if in_R[i]),
        "tests": tests,
        "tests_failed": failed,
        "states_failing": sum(1 for r in rows if r[-1] > 0),
        "min_slack_lower_bound": float(worst[0][0]) if worst else None,
        "worst": [{"state": list(ctx.geom.tris[i]), "entrance_size": int(ctx.m0[i]), "upset": describe(UPSETS[u]),
                   "slack_lower_bound": float(s)} for s, i, u in worst[:10]],
        "min_conditional_prob_lower": {sc: [float(v) if v is not None else None for v in low[sc]]
                                       for sc in low},
        "upsets": [describe(f) for f in UPSETS],
        "explicit_p": {sc: frac(p_val[sc]) for sc in p_val},
        "seed": seed,
        "mirror_pairs_checked": sym_pairs,
        "digest_sha256": digest.hexdigest(),
        "seconds": {"prepare": round(t1 - t0, 2), "states": round(t2 - t1, 2), "total": round(time.time() - t0, 2)},
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--a", type=Fraction, required=True, help="hexagon side, rational, at most 1/2")
    ap.add_argument("--l", type=Fraction, required=True, help="intensity, rational")
    ap.add_argument("--D", type=int, required=True, help="outgoing probability resolution")
    ap.add_argument("--S", type=int, default=10 ** 14)
    ap.add_argument("--sqrt3-lower", type=Fraction, default=Fraction(1732050807, 10 ** 9))
    ap.add_argument("--scope", choices=("all", "reachable"), default="all",
                    help="all: every state with a nonempty entrance set; reachable: states with b >= 1")
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--limbs", type=int, default=4, help="31-bit limbs of the fixed-point enclosures")
    ap.add_argument("--max-states", type=int, default=None, help="timing aid; verdict becomes PARTIAL")
    ap.add_argument("--no-compress", action="store_true", help="sum over all D^3 thresholds (same digest, slower)")
    ap.add_argument("--json", default=None)
    ap.add_argument("--per-state", default=None, help="CSV with one row per verified state")
    args = ap.parse_args(argv)
    try:
        model = make_model(args.N, args.a, args.l, args.D, args.S, args.sqrt3_lower)
        res = run(model, args.workers, args.scope, args.limbs, args.max_states, args.per_state,
                  not args.no_compress)
    except (ValueError, CertificateError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if args.json:
        with open(args.json, "w") as fh:
            json.dump(res, fh, indent=1)
    p = res["explicit_p"][args.scope]
    print(f"N={args.N} a={args.a} l={args.l} D={args.D}  z={res['thinning']['z']}")
    print(f"states verified {res['states_verified']} (empty entrance {res['states_with_empty_entrance']}, "
          f"reachable {res['states_reachable']})")
    for sc in ("all", "reachable"):
        print(f"  scope {sc:9s}: tests {res['tests'][sc]}, failed {res['tests_failed'][sc]}, "
              f"verdict {res['verdicts'][sc]}")
    if res["worst"]:
        w = res["worst"][0]
        print(f"min slack lower bound {w['slack_lower_bound']:.6e} at state {tuple(w['state'])} "
              f"(|A|={w['entrance_size']}), {w['upset']}")
    if p:
        print(f"explicit p = {p['float']:.12f} > 1/2")
    print(f"threshold cells {tuple(res['threshold_cells'])}; mirror pairs checked {res['mirror_pairs_checked']}; "
          f"digest {res['digest_sha256'][:16]}")
    print(f"time {res['seconds']}")
    print(f"VERDICT ({args.scope}): {res['verdict']}")
    return {"PASS": 0, "FAIL": 1, "PARTIAL": 3}[res["verdict"]]


if __name__ == "__main__":
    sys.exit(main())
