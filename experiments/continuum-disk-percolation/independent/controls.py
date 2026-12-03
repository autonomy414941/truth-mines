#!/usr/bin/env python3
"""Controls for verify.py.  Small parameters only; the suite runs in under a minute.

Each control prints PASS or FAIL.  A mutation control passes when the planted
fault is detected.  Exit status is 0 only if every control passes.
"""
from __future__ import annotations

import itertools
import math
import random
import sys
from contextlib import contextmanager
from decimal import Decimal, getcontext
from fractions import Fraction as F
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as V  # noqa: E402

A39 = F(39, 100)
# Mutations need bins that vary across microtriangles (here b takes 1..4); with
# saturated bins a wrong direction map changes nothing and proves nothing.
MUT = (2, A39, F(9, 4), 8)
RESULTS = []


def record(name: str, ok: bool, detail: str = "") -> None:
    RESULTS.append((name, ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f": {detail}" if detail else ""), flush=True)


@contextmanager
def patched(obj, name, value):
    old = getattr(obj, name)
    setattr(obj, name, value)
    try:
        yield
    finally:
        setattr(obj, name, old)


# ----------------------------------------------------------------------------
# Independent reference: pure Python, exact integers, no rotation maps, no
# threshold sums, no Moebius table.  The hexagon is every lattice unit triangle
# whose centroid lies in |u|, |v|, |u+v| <= N; forward neighbours are placed at
# their own centres (2N,-N), (N,N), (-N,2N); the outgoing law is obtained from
# the joint law of beta by finite differences of its distribution function.

class Reference:
    CENTRES = ((2, -1), (1, 1), (-1, 2))  # times N; directions r = -1, 0, +1

    def __init__(self, N, a, l, D, S=10 ** 14, s=F(1732050807, 10 ** 9)):
        self.N, self.D, self.S = N, D, S
        x = math.floor(S * l * a * a * s / (4 * N * N))
        self.zn = S - x + math.ceil(F(x * x, 2 * S))
        self.M = M = 6 * N * N
        self.bins, u = [], S
        for _ in range(M + 1):
            self.bins.append(math.floor(F(D * (S - u), S)))
            u = math.ceil(F(u * self.zn, S))
        self.tris = [(x0, y0, o) for x0 in range(-N - 1, N + 1) for y0 in range(-N - 1, N + 1) for o in (0, 1)
                     if max(abs(3 * x0 + 1 + o), abs(3 * y0 + 1 + o), abs(3 * x0 + 3 * y0 + 2 + 2 * o)) <= 3 * N]
        assert len(self.tris) == M
        an, ad = a.numerator, a.denominator
        lim = N * N * ad * ad

        def verts(t):
            x0, y0, o = t
            return [(x0 + 1, y0), (x0, y0 + 1), (x0, y0) if o == 0 else (x0 + 1, y0 + 1)]

        def within(p_tri, c_tri, cu, cv):
            for pu, pv in verts(p_tri):
                for qu, qv in verts(c_tri):
                    du, dv = qu + cu - pu, qv + cv - pv
                    if (du * du + du * dv + dv * dv) * an * an > lim:
                        return False
            return True

        self.A = {}
        self.btrip = {}
        for t in self.tris:
            sizes = []
            for k, (cu, cv) in enumerate(self.CENTRES):
                members = [c for c in self.tris if within(t, c, cu * N, cv * N)]
                sizes.append(len(members))
                if k == 1:
                    self.A[t] = set(members)
            self.btrip[t] = tuple(self.bins[m] for m in sizes)
        self.zp = [self.zn ** k for k in range(M + 1)]
        self.sp = [S ** k for k in range(M + 1)]

    def law_numerators(self, key):
        """Integers L[x] and P with P(X = x | E_key) = L[x] / P."""
        M, D, A = self.M, self.D, self.A[key]
        zp, sp = self.zp, self.sp
        cdf = {}
        for w in itertools.product(range(-1, D), repeat=3):
            if min(w) < 0:
                cdf[w] = 0
                continue
            inside = [c for c in self.tris if all(self.btrip[c][k] <= w[k] for k in range(3))]
            out, ain = M - len(inside), sum(1 for c in inside if c in A)
            # z^out (1 - z^ain) over the common denominator S^M
            cdf[w] = zp[out] * (sp[ain] - zp[ain]) * sp[M - out - ain]
        law = [0] * 8
        for w in itertools.product(range(D), repeat=3):
            pm = sum((-1) ** sum(e) * cdf[(w[0] - e[0], w[1] - e[1], w[2] - e[2])]
                     for e in itertools.product((0, 1), repeat=3))
            if pm:
                for xb in range(8):
                    law[xb] += pm * math.prod(w[k] if xb >> k & 1 else D - w[k] for k in range(3))
        pe = (sp[len(A)] - zp[len(A)]) * sp[M - len(A)] * D ** 3
        return law, pe

    def upset_probs(self, key):
        law, pe = self.law_numerators(key)
        return [F(sum(law[o] for o in range(8) if f >> o & 1), pe) for f in V.UPSETS]

    def enumeration_probs(self, key):
        """Second exact method: sum over every occupancy pattern (only for tiny M)."""
        M, D, S, zn = self.M, self.D, self.S, self.zn
        assert M <= 12
        order = self.tris
        law = [0] * 8
        pe = 0
        for pat in range(1 << M):
            occ = [order[j] for j in range(M) if pat >> j & 1]
            if not any(c in self.A[key] for c in occ):
                continue
            weight = (S - zn) ** len(occ) * zn ** (M - len(occ))
            pe += weight
            beta = [max(self.btrip[c][k] for c in occ) for k in range(3)]
            for xb in range(8):
                law[xb] += weight * math.prod(beta[k] if xb >> k & 1 else D - beta[k] for k in range(3))
        return [F(sum(law[o] for o in range(8) if f >> o & 1), pe * D ** 3) for f in V.UPSETS]


def verifier_intervals(ctx, i):
    _, mA, Hlo, Hhi = V.state_H(ctx, i)
    if mA == 0:
        return mA, None
    res = V.judge(Hlo, Hhi)
    return mA, [(F(V.SIZE[u], 8) + res[u][1], res[u][2], res[u][0]) for u in range(18)]


def compare_with_reference(N, a, l, D, method="law", ref=None):
    """Return (ok, detail): verifier intervals versus exact reference values, state by state."""
    model = V.make_model(N, a, l, D)
    ctx = V.prepare(model)
    ref = ref or Reference(N, a, l, D)
    bad_b = bad_a = outside = sign = checked = 0
    for i, key in enumerate(ctx.geom.tris):
        if tuple(int(b) for b in ctx.btrip[i]) != ref.btrip[key]:
            bad_b += 1
        mA, iv = verifier_intervals(ctx, i)
        if mA != len(ref.A[key]):
            bad_a += 1
            continue
        if mA == 0:
            continue
        exact = ref.upset_probs(key) if method == "law" else ref.enumeration_probs(key)
        for u in range(18):
            lo, hi, ok = iv[u]
            checked += 1
            outside += not (lo <= exact[u] <= hi)
            sign += ok != (exact[u] > F(V.SIZE[u], 8))
    good = bad_b == bad_a == outside == sign == 0 and checked > 0
    return good, (f"{checked} tests; b-triple mismatches {bad_b}, entrance-size mismatches {bad_a}, "
                  f"outside interval {outside}, verdict mismatches {sign}")


# ----------------------------------------------------------------------------

def control_upsets():
    rng = random.Random(7)
    ok = len(V.ALL_UPSETS) == 20 and len(V.UPSETS) == 18
    for _ in range(300):
        w = [F(rng.randint(0, 50)) for _ in range(8)]
        tot = sum(w) or F(1)
        mu = [v / tot for v in w]
        G = [sum(mu[o] for o in range(8) if o & t == 0) for t in range(8)]
        for u, f in enumerate(V.UPSETS):
            direct = sum(mu[o] for o in range(8) if f >> o & 1)
            ok &= sum(V.COEF[u][t] * G[t] for t in range(8)) == direct
    record("C1 upsets of {0,1}^3 and Moebius coefficients", ok, "20 upsets, 18 nontrivial, 300 random laws")


def euclid(a, N, u, v):
    s = float(a) / N
    return s * (u + v / 2), s * v * math.sqrt(3) / 2


def control_geometry():
    ok = True
    for N in (1, 2, 3, 5):
        g = V.build_geometry(N)
        a = 1.0
        for j, t in enumerate(g.tris):
            vs = [euclid(a, N, *p) for p in V.tri_vertices(t)]
            rv = sorted((round(x * 0.5 - y * math.sqrt(3) / 2, 9), round(x * math.sqrt(3) / 2 + y * 0.5, 9))
                        for x, y in vs)
            rt = sorted((round(x, 9), round(y, 9)) for x, y in
                        (euclid(a, N, *p) for p in V.tri_vertices(g.tris[g.rot[1][j]])))
            mv = sorted((round(x * 0.5 + y * math.sqrt(3) / 2, 9), round(x * math.sqrt(3) / 2 - y * 0.5, 9))
                        for x, y in vs)
            mt = sorted((round(x, 9), round(y, 9)) for x, y in
                        (euclid(a, N, *p) for p in V.tri_vertices(g.tris[g.mirror[j]])))
            cx = sum(x for x, _ in vs) / 3
            cy = sum(y for _, y in vs) / 3
            inside = all(cx * math.cos(math.radians(30 + 60 * k)) + cy * math.sin(math.radians(30 + 60 * k))
                         <= math.sqrt(3) / 2 + 1e-12 for k in range(6))
            ok &= rv == rt and mv == mt and inside
        cx, cy = euclid(a, N, N, N)
        ok &= abs(math.hypot(cx, cy) - math.sqrt(3)) < 1e-12 and abs(math.atan2(cy, cx) - math.pi / 6) < 1e-12
    record("C2 Euclidean geometry: hexagon, 60-degree rotation, mirror, neighbour at distance a*sqrt(3)", ok,
           "N = 1, 2, 3, 5")


def control_entrance_euclid():
    rng = np.random.default_rng(3)
    ok, ties, pairs = True, 0, 0
    for N, a in ((3, A39), (5, F(1, 2)), (4, F(1, 3))):
        model = V.make_model(N, a, F(9, 4), 8)
        g = V.build_geometry(N)
        qmax = V.qmax_of(model)
        s = float(a) / N
        T = np.array([[1, 0.5], [0, math.sqrt(3) / 2]]) * s
        child = (g.V + N).astype(float) @ T.T          # (M, 3, 2) Euclidean
        for i in range(len(g.tris)):
            mask = V.entrance_mask(g, qmax, i)
            par = g.V[i].astype(float) @ T.T
            d = np.linalg.norm(child[:, :, None, :] - par[None, None, :, :], axis=-1).max(axis=(1, 2))
            tie = np.abs(d - 1) < 1e-9
            ties += int(tie.sum())
            ok &= bool(np.array_equal(mask[~tie], d[~tie] <= 1))
            for c in rng.choice(np.flatnonzero(mask), size=min(5, int(mask.sum())), replace=False):
                for _ in range(4):
                    w1, w2 = rng.dirichlet([1, 1, 1]), rng.dirichlet([1, 1, 1])
                    ok &= float(np.linalg.norm(w1 @ par - w2 @ child[c])) <= 1 + 1e-12
                    pairs += 1
    record("C3 entrance sets against Euclidean distances", ok,
           f"three (N, a) cases, {pairs} random point pairs, {ties} exact ties handled")


def control_directions():
    ok = True
    for N in (2, 3, 4):
        model = V.make_model(N, A39, F(9, 4), 16)
        ctx = V.prepare(model)
        g, qmax = ctx.geom, ctx.qmax
        for k in range(6):
            cu, cv = N, N
            for _ in range(k):
                cu, cv = V.rot60((cu, cv))
            CU, CV = g.V[:, :, 0] + cu, g.V[:, :, 1] + cv
            for j in range(len(g.tris)):
                ok_mask = np.ones(len(g.tris), dtype=bool)
                for pu, pv in g.V[j]:
                    du, dv = CU - pu, CV - pv
                    ok_mask &= ((du * du + du * dv + dv * dv) <= qmax).all(axis=1)
                ok &= int(ok_mask.sum()) == int(ctx.m0[g.rot[(6 - k) % 6][j]])
    record("C4 entrance sizes in all six directions equal the rotated forward sizes", ok, "N = 2, 3, 4")


def control_compression():
    ok = True
    for N, l, D in ((3, F(9, 4), 8), (4, F(20), 12), (3, F(5), 5)):
        model = V.make_model(N, A39, l, D)
        d1 = V.run(model, compress=True)["digest_sha256"]
        d2 = V.run(model, compress=False)["digest_sha256"]
        ok &= d1 == d2
    record("C5 threshold-cell compression is bit-exact (identical digests)", ok, "three parameter sets")


def control_bins():
    ok = True
    for N, l, D in ((2, F(9, 4), 4), (3, F(20), 8), (3, F(9, 4), 96)):
        model = V.make_model(N, A39, l, D)
        bins = V.bin_table(model)
        ref = Reference(N, A39, l, D)
        z = F(model.zn, model.S)
        ok &= bins == ref.bins
        for m, b in enumerate(bins):
            ok &= F(b, D) <= 1 - z ** m
        ok &= all(bins[m] <= bins[m + 1] for m in range(len(bins) - 1))
    # Target parameters: bins and enclosures only (no geometry).
    model = V.make_model(48, A39, F(9, 4), 96)
    bits = 123
    lo, hi = V.power_enclosure(model, bits)
    bins = V.bin_table(model)
    V.check_bins(model, bins, hi, bits)
    ok &= all(0 <= h - l_ <= 2 * (m + 1) for m, (l_, h) in enumerate(zip(lo, hi)))
    record("C6 bins b(m) <= D(1 - z^m) exactly; enclosure width; target model bins certified", ok,
           f"target bins range 0..{max(bins)}")


def control_thinning():
    getcontext().prec = 60
    ok = True
    details = []
    for N, a, l in ((48, A39, F(9, 4)), (48, A39, F(223, 100)), (3, A39, F(9, 4))):
        model = V.make_model(N, a, l, 96)
        nu_true = Decimal(l.numerator) / Decimal(l.denominator) * (Decimal(a.numerator) / Decimal(a.denominator)) ** 2 \
            * Decimal(3).sqrt() / Decimal(4 * N * N)
        z = Decimal(model.zn) / Decimal(model.S)
        ok &= z > (-nu_true).exp() and z < 1
        details.append(f"N={N} l={l}: -ln z / nu = {float(-z.ln() / nu_true):.9f}")
    try:
        V.make_model(48, A39, F(9, 4), 96, sqrt3=F(1732050808, 10 ** 9))
        ok = False
    except ValueError:
        pass
    for bad in (dict(a=F(51, 100)), dict(l=F(0)), dict(D=0)):
        kw = dict(N=3, a=A39, l=F(9, 4), D=8) | bad
        try:
            V.make_model(**kw)
            ok = False
        except ValueError:
            pass
    record("C7 thinned vacancy z lies in (exp(-nu_true), 1); unsound inputs are rejected", ok, "; ".join(details))


def control_reference():
    for N, l, D in ((2, F(9, 4), 4), (2, F(20), 5), (3, F(20), 6), (3, F(9, 4), 4)):
        ok, detail = compare_with_reference(N, A39, l, D)
        record(f"C8 independent exact reference (beta-law), N={N} l={l} D={D}", ok, detail)


def control_enumeration():
    for l, D in ((F(9, 4), 4), (F(5), 8)):
        ok, detail = compare_with_reference(1, F(1, 2), l, D, method="enum")
        record(f"C9 occupancy enumeration over all 2^6 patterns, N=1 a=1/2 l={l} D={D}", ok, detail)


def control_monte_carlo(samples=20000):
    N, a, l, D = 3, A39, F(9, 4), 8
    model = V.make_model(N, a, l, D)
    ctx = V.prepare(model)
    g = ctx.geom
    index = {t: i for i, t in enumerate(g.tris)}
    lam = -math.log(model.zn / model.S)
    rng = np.random.default_rng(11)
    member = np.array([[f >> o & 1 for o in range(8)] for f in V.UPSETS], dtype=float)
    states = sorted(range(len(g.tris)), key=lambda i: -int(ctx.m0[i]))[:2] + [int(np.argsort(ctx.m0)[len(g.tris) // 2])]
    worst_z = 0.0
    sf = float(a)
    for i in states:
        A = V.entrance_mask(g, ctx.qmax, i)
        vals = []
        while len(vals) < samples:
            n = rng.poisson(len(g.tris) * lam)
            pts = []
            while len(pts) < n:
                X, Y = rng.uniform(-sf, sf), rng.uniform(-sf, sf)
                v = Y * 2 / math.sqrt(3) * N / sf
                u = X * N / sf - v / 2
                if max(abs(u), abs(v), abs(u + v)) <= N:
                    fu, fv = math.floor(u), math.floor(v)
                    pts.append(index[(fu, fv, 0 if (u - fu) + (v - fv) < 1 else 1)])
            if not pts or not A[pts].any():
                continue
            q = ctx.btrip[pts].max(axis=0) / D
            atoms = np.array([np.prod([q[k] if o >> k & 1 else 1 - q[k] for k in range(3)]) for o in range(8)])
            vals.append(member @ atoms)
        vals = np.array(vals)
        mean, se = vals.mean(axis=0), vals.std(axis=0) / math.sqrt(samples) + 1e-12
        _, iv = verifier_intervals(ctx, i)
        exact = np.array([float(lo) for lo, _, _ in iv])
        worst_z = max(worst_z, float(np.max(np.abs(mean - exact) / se)))
    record("C10 continuum Monte Carlo of the conditioned Poisson process", worst_z < 5,
           f"3 states x {samples} samples, max |z-score| {worst_z:.2f}")


def control_verdicts():
    neg = [(3, A39, F(1), 8), (4, A39, F(1), 8), (3, A39, F(20), 1)]
    ok = all(V.run(V.make_model(*p))["verdict"] == "FAIL" for p in neg)
    record("C11 negative controls fail (l = 1 is subcritical; D = 1 has no outgoing mass)", ok,
           "(N,l,D) = (3,1,8), (4,1,8), (3,20,1)")
    res = V.run(V.make_model(3, A39, F(20), 8))
    p = res["explicit_p"]["all"]
    ok = res["verdict"] == "PASS" and p is not None and F(p["fraction"]) > F(1, 2)
    low = res["min_conditional_prob_lower"]["all"]
    if ok:
        pf = F(p["fraction"])
        ok &= all(float(V.prob_upset(f, pf)) <= low[u] + 1e-15 for u, f in enumerate(V.UPSETS))
    record("C12 positive control passes with explicit p > 1/2", ok,
           f"N=3 l=20 D=8, p = {p['float'] if p else None}")


def mutation(name, fn):
    try:
        detected, how = fn()
    except V.CertificateError as exc:
        detected, how = True, f"CertificateError: {exc}"
    record(f"M  {name}", detected, how)


def mutations():
    orig_bins, orig_geom, orig_tslice, orig_mask, orig_state = (
        V.bin_table, V.build_geometry, V.tslice, V.entrance_mask, V.state_H)

    def inflated():
        # Raise one bin by one at the largest entrance size, leaving b(0) = 0 alone.
        def bins(m):
            out = orig_bins(m)
            out[-1] += 1
            return out
        with patched(V, "bin_table", bins):
            V.prepare(V.make_model(*MUT))
        return False, "not detected"

    def untranslated():
        def geom(N):
            g = orig_geom(N)
            g.CU, g.CV = g.V[:, :, 0].copy(), g.V[:, :, 1].copy()
            return g
        with patched(V, "build_geometry", geom):
            ok, d = compare_with_reference(*MUT)
        return not ok, d

    def wrong_rotation():
        def geom(N):
            g = orig_geom(N)
            g.rot = g.rot[[0, 2, 4, 0, 2, 4]]
            return g
        with patched(V, "build_geometry", geom):
            ok, d = compare_with_reference(*MUT)
        return not ok, d

    def wrong_cell():
        def ts(arr, t):
            return np.ravel(arr[tuple(slice(None) if t >> k & 1 else max(arr.shape[k] - 2, 0) for k in range(3))])
        with patched(V, "tslice", ts):
            ok, d = compare_with_reference(*MUT)
        return not ok, d

    def whole_hex():
        with patched(V, "entrance_mask", lambda g, q, i: np.ones(len(g.tris), dtype=bool)):
            ok, d = compare_with_reference(*MUT)
        return not ok, d

    def asymmetry():
        def st(ctx, i):
            r = orig_state(ctx, i)
            if i == 5:
                r[2][3] += 1
            return r
        with patched(V, "state_H", st):
            V.run(V.make_model(2, A39, F(9, 4), 4))
        return False, "not detected"

    mutation("inflated bins b + 1 are rejected by the bin guard", inflated)
    mutation("child frame not translated by (N, N) is detected by the reference", untranslated)
    mutation("120-degree instead of 60-degree side directions is detected", wrong_rotation)
    mutation("unconstrained axis taking the wrong cell is detected", wrong_cell)
    mutation("conditioning on the whole hexagon instead of A_i is detected", whole_hex)
    mutation("a one-unit asymmetry in one state is caught by the mirror check", asymmetry)
    assert (V.bin_table, V.build_geometry, V.tslice, V.entrance_mask, V.state_H) == (
        orig_bins, orig_geom, orig_tslice, orig_mask, orig_state)


def main() -> int:
    control_upsets()
    control_geometry()
    control_entrance_euclid()
    control_directions()
    control_compression()
    control_bins()
    control_thinning()
    control_reference()
    control_enumeration()
    control_monte_carlo()
    control_verdicts()
    mutations()
    failed = [n for n, ok in RESULTS if not ok]
    print(f"\n{len(RESULTS) - len(failed)}/{len(RESULTS)} controls passed")
    for n in failed:
        print(f"  failed: {n}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
