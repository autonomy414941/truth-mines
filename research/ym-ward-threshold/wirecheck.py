#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent checks for Sparse observations on a Wilson cylinder.

Requires NumPy, SciPy and mpmath. No files or sampling data required.
All tests run even under python -O. Use OPENBLAS_NUM_THREADS=1.
"""
import json
from collections import Counter
from itertools import combinations, product
from math import asinh, exp, log, pi

import mpmath as mp
import numpy as np
from scipy import sparse
from scipy.integrate import quad
from scipy.sparse.linalg import eigsh
from scipy.special import ive

rng = np.random.default_rng(30012026)
axes = range(4)
pairs = tuple(combinations(axes, 2))


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def step(x, i, n=1):
    return tuple(y + n * (j == i) for j, y in enumerate(x))


def points(side):
    return product(*map(range, side))


def squared(x):
    return float(np.sum(x * x))


def box(r, normal):
    """Free boundaries. Build boundary maps independently of any gauge."""
    side = [r] * 4
    side[normal] *= 2
    v = {x: j for j, x in enumerate(points(side))}
    edges = {}
    for x in v:
        for i in axes:
            if step(x, i) in v:
                edges[x, i] = len(edges)
    row, col, val = [], [], []
    for (x, i), e in edges.items():
        row.extend((e, e))
        col.extend((v[x], v[step(x, i)]))
        val.extend((-1, 1))
    d = sparse.csr_matrix((val, (row, col)), shape=(len(edges), len(v)))
    row, col, val = [], [], []
    f = 0
    for x in v:
        for i, j in pairs:
            if step(step(x, i), j) not in v:
                continue
            row.extend([f] * 4)
            col.extend([edges[x, i], edges[step(x, i), j],
                        edges[step(x, j), i], edges[x, j]])
            val.extend((1, 1, -1, -1))
            f += 1
    curl = sparse.csr_matrix((val, (row, col)), shape=(f, len(edges)))
    check((curl @ d).nnz == 0, "curl gradient")
    lap = curl.T @ curl + d @ d.T
    for (x, i), e in edges.items():
        expected = {e: 2}
        for j in axes:
            for sign in (-1, 1):
                y = step(x, j, sign)
                if (y, i) in edges:
                    expected[edges[y, i]] = -1
                    expected[e] += int(j != i)
        rr = lap.getrow(e)
        check(dict(zip(rr.indices, rr.data)) == expected, "free Hodge Laplacian")

    def tree(x, i):
        y = tuple(t % r for t in x)
        return y[i] < r - 1 and not any(y[i + 1:])

    def pin(x, i):
        return i == normal and x == step((0,) * 4, i, r - 1)

    cols = [e for (x, i), e in edges.items() if not tree(x, i) and not pin(x, i)]
    dc = curl[:, cols]
    check(len(cols) == len(edges) - len(v) + 1, "pinned count")
    q = (dc.T @ dc).astype(float)
    # Shift-invert avoids resolving a small eigenvalue by subtractions.
    lam, vec = eigsh(q, k=1, sigma=0, which="LM", v0=rng.normal(size=len(cols)))
    check(lam[0] > 0 and squared(q @ vec[:, 0] - lam[0] * vec[:, 0]) < 1e-20,
          "pinned energy")
    check(lam[0] * r**4 >= 1e-4, "small box curl")
    # Drop the last pin. A jump between the two entire blocks is now free.
    a = d @ np.array([int(x[normal] >= r) for x in v])
    check(squared(a) == r**3 and squared(curl @ a) == 0, "missing pin mode")
    check(all(a[e] == 0 for (x, i), e in edges.items() if tree(x, i)),
          "jump satisfies forest")
    return round(float(lam[0] * r**4), 8)


def power_witness(r):
    """Construct B only on the eight paths, with an independent curl sum."""
    o = (0,) * 4
    b = Counter()
    for i in axes:
        for t in range(r):
            b[step(o, i, t), i] = -1
            b[step(o, i, -1 - t), i] = 1
    cur = Counter()
    for (x, i), n in b.items():
        for j in axes:
            if i == j:
                continue
            a, c = sorted([i, j])
            sign = 1 if i == a else -1
            cur[x, a, c] += sign * n
            cur[step(x, j, -1), a, c] -= sign * n
    cost = sum(v * v for v in cur.values())
    check(0 < cost <= 96 * r, "line cost")

    # Independent tree integration on the selected crossings.
    def f(c, y):
        z = c
        k = r if c == o else 0
        for i in axes:
            for _ in range(y[i]):
                k += b[z, i]
                z = step(z, i)
        return k

    for t in {1, r//2, r-1}:
        y = (t, r-1, r-2, 1)
        yy = (t, 0, r-2, 1)
        check(f(o, y) == r-t and f(step(o, 1, r), yy) == 0, "sharp jumps")
    lower = r**2 * sum((r-t)**2 for t in range(1, r//2 + 1))
    check(lower * 1200 >= cost * r**4, "sharp witness")
    return [r, cost, lower, round(lower / (cost*r**4), 7)]


def slides(r):
    """Count exact multiplicities of every face in the interior slides."""
    use = Counter()
    for y in points([r]*4):
        for i in axes:
            if y[i] >= r - 1:
                continue
            for j in range(i+1, 4):
                for u in range(y[j]):
                    face = (y[:j] + (u,) + (0,) * (3-j), i, j)
                    use[face] += 1
    check(all(n <= r**(4-j) for (x, i, j), n in use.items()), "multiplicity")
    check(max(use.values()) == (r-1)*r*r, "largest multiplicity")
    return max(use.values())


def trace_bound(r):
    k = np.arange(r)
    lam = 4 * np.sin(pi*k/(2*r))**2
    w = (2 - (k == 0).astype(int)) / r * np.cos(pi*k/(2*r))**2
    a = sum(np.sum(w[:, None] * w[None, :] * q /
                   (lam[:, None] + lam[None, :] + t + r**(-2)))
            for q, t in zip(w, lam))
    if r <= 5:
        n = r**3
        d = np.diff(np.eye(r), axis=0)
        idr = np.eye(r)
        lap = np.eye(n)/r**2
        for i in range(3):
            z = np.array([[1.]])
            for j in range(3):
                z = np.kron(z, d.T @ d if i == j else idr)
            lap += z
        check(abs(np.linalg.inv(lap)[0, 0] - a) < 1e-12, "cosine trace")
    check(0 < a <= 3, "trace size")
    return round(float(a), 9)


def rank2(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def binary():
    """Cochains on an actual cubical three-torus times a finite interval."""
    shape = (3, 3, 3, 9)

    def plus(x, j):
        y = list(step(x, j))
        y[j] %= shape[j]
        return tuple(y)

    def cells(k):
        return {(x, s): n for n, (x, s) in enumerate(
            (x, s) for x in points(shape) for s in combinations(axes, k)
            if x[-1] < shape[-1]-1 or 3 not in s)}

    def rows(a, c):
        for x, s in c:
            bits = 0
            for j in s:
                t = tuple(i for i in s if i != j)
                bits ^= (1 << a[x, t]) ^ (1 << a[plus(x, j), t])
            yield bits

    c0, c1, c2, c3 = map(cells, range(4))
    d0, d1, d2 = [list(rows(s, t)) for s, t in ((c0,c1), (c1,c2), (c2,c3))]
    r0, r1, r2 = map(rank2, [d0,d1,d2])
    check(len(c1)-r1-r0 == 3 and len(c2)-r2-r1 == 3, "torus cohomology")
    for j in range(3):
        line = sum(1 << i for (x, s), i in c1.items()
                   if s == (j,) and sum(x) == x[j])
        sheet = sum(1 << i for (x, s), i in c1.items()
                    if s == (j,) and x[j] == 0)
        check(all((p & sheet).bit_count() % 2 == 0 for p in d1), "flat sheet")
        check((line & sheet).bit_count() % 2 == 1, "winding changes")
    groups = [{0, 1, 7, 8}, {3, 4}]
    dims = []
    for times in [*groups, groups[0] | groups[1]]:
        support = sum(1 << i for (x, s), i in c2.items() if x[-1] in times)
        num = support.bit_count()
        closed = num-rank2(row & support for row in d2)
        exact = r1-rank2(row for i, row in enumerate(d1) if not (1 << i) & support)
        check(closed == exact, "group exactness")
        dims.append(closed)
    check(dims[0]+dims[1] == dims[2], "separate sign choices")
    return {"H1": len(c1)-r1-r0, "H2": len(c2)-r2-r1,
            "outer_central_union": dims}


def qmul(a, b):
    sa, x = a[..., :1], a[..., 1:]
    sb, y = b[..., :1], b[..., 1:]
    return np.concatenate([sa*sb - (x*y).sum(axis=-1, keepdims=True),
                           sa*y + sb*x + np.cross(x, y)], axis=-1)


one = np.array([1., 0., 0., 0.])


def inv(q):
    return q * np.array([1., -1., -1., -1.])


def unit(q):
    return q / np.linalg.norm(q, axis=-1, keepdims=True)


def tr(q, i, n=1):
    return np.roll(q, -n, axis=i)


def plaquette(u, i, j):
    return qmul(qmul(u[i], tr(u[j], i)),
                inv(qmul(u[j], tr(u[i], j))))


def framed(u):
    # 2 Re(U) Im(U) is the axial vector up to a constant.
    def axis(j):
        q = plaquette(u, 0, j)
        return q[..., 0:1] * q[..., 1:]

    a = unit(axis(1))
    c = unit(np.cross(a, axis(2)))
    b = np.cross(c, a)
    f = np.stack([a, b, c], axis=-2)
    fquat = np.concatenate([np.zeros_like(f[..., :1]), f], axis=-1)
    readings = []
    for i in axes:
        qi = u[i][..., None, :]
        rot = qmul(qmul(qi, tr(fquat, i)), inv(qi))[..., 1:]
        readings.append(f @ rot.swapaxes(-1, -2))
    return np.array(readings)


def coarse(u, r):
    grid = (slice(None, None, r),)*4
    out = []
    for i in axes:
        q = one
        for j in range(r):
            q = qmul(q, tr(u[i], i, j)[grid])
        out.append(q)
    return np.array(out)


def field_test(r):
    """Nonlinear SU(2), no linearization or fixed endpoint frames."""
    n = 3
    l = n*r
    shape = (l,)*4
    eps = 1e-4
    g = unit(rng.normal(size=shape+(4,)))
    v = unit(one + eps * rng.normal(size=(4,)+shape+(4,)))
    u = np.array([qmul(qmul(g, v[i]), inv(tr(g, i))) for i in axes])
    signs = rng.choice([-1, 1], size=u.shape[:-1]+(1,))
    reference = framed(coarse(v, r))
    changed = framed(coarse(u*signs, r))
    err = np.max(abs(reference-changed))
    check(err < 1e-9, "frame quotient")
    p = plaquette(u, 0, 1)
    changed_p = plaquette(signs*u, 0, 1)
    check(np.any(abs(p - changed_p) > 1.99), "signed lift ambiguity")
    faces = np.stack([plaquette(u, i, j) for i, j in pairs])
    zeta = np.max(np.linalg.norm(faces-one, axis=-1))

    # Each prefix is computed by appending the edge pointing into the child.
    prefix = np.broadcast_to(one, shape+(4,)).copy()
    for i in axes:
        for j in range(1, r):
            child = tuple([slice(None)]*i+[slice(j, None, r)]+[slice(0, None, r)]*(3-i))
            parent = tuple([slice(None)]*i+[slice(j-1, None, r)]+[slice(0, None, r)]*(3-i))
            prefix[child] = qmul(prefix[parent], u[i][parent])
    treefixed = np.stack([qmul(qmul(prefix, u[i]), inv(tr(prefix, i))) for i in axes])
    paths = coarse(u, r)
    max_ratio = 0.
    for i in axes:
        all_tree = tuple([slice(None)]*i+[slice(0, None, r)]*(4-i))
        for j in range(r):
            key = list(all_tree)
            key[i] = slice(j, None, r)
            at = treefixed[i][tuple(key)]
            if j < r-1:
                check(np.max(abs(at-one)) < 1e-12, "tree")
            else:
                ends = tuple(slice(0, None, r) if m < i else slice(None) for m in axes)
                check(np.max(abs(at[ends]-paths[i])) < 1e-12, "distinguished")
        onface = np.indices(shape)[i] % r == r-1
        w = paths[i]
        for j in axes:
            w = np.repeat(w, r, axis=j)
        w[~onface] = one
        delta = np.linalg.norm(treefixed[i]-w, axis=-1)
        check(np.max(delta[~onface]) <= 3*r*zeta, "interior slides")
        check(np.max(delta[onface]) <= (3*r+3*r*r)*zeta, "crossing slides")
        max_ratio = max(max_ratio, np.max(delta)/(r*r*zeta))
    return {"r": r, "frame_error": float(err), "chord_over_r2zeta": float(max_ratio)}


def nonlinear():
    """High-precision second differences of the actual exponential charts."""
    mp.mp.dps = 45

    def mul(a, b):
        return [a[0]*b[0]-sum(a[i]*b[i] for i in (1, 2, 3))] + [
            a[0]*b[i]+b[0]*a[i]+a[j]*b[k]-a[k]*b[j]
            for i, j, k in [(1, 2, 3), (2, 3, 1), (3, 1, 2)]]

    def dot(a, b):
        return sum(u*v for u, v in zip(a, b))

    def qe(a):
        r = mp.sqrt(dot(a, a))
        return [mp.cos(r)]+[x*mp.sinc(r) for x in a]

    def cutoff(t):
        if t <= 2:
            return 1
        if t >= 3:
            return 0
        return 1/(1+mp.exp(1/(3-t)-1/(t-2)))

    def evalface(z, zeta, eta):
        # Positive, positive, inverse, inverse, with identity reference.
        u = [1, 0, 0, 0]
        a = [0]*4
        for s, v in zip((1, 1, -1, -1), z):
            u = mul(u, qe([s*t for t in v]))
            for j in range(3):
                a[j+1] += s*v[j]
        raw = 1-u[0]
        u[0] -= 1
        r = [x-y for x, y in zip(u, a)]
        t = mp.sqrt(dot(a, a)) / zeta
        chi = cutoff(t)
        clipped = (dot(a, a)+dot(r, r))/2+chi*dot(a, r)+(
            (1-chi)*16*eta**2*mp.sqrt(zeta**2+dot(a, a)))
        return raw, clipped, t

    checked = Counter()
    largest = -1e100
    for zeta in map(mp.mpf, ("1e-7", "1e-9")):
        eta = 100*zeta
        for j in range(60):
            a = [[mp.mpf(x) for x in row] for row in rng.normal(size=(4, 3))]
            z = [[eta*mp.mpf(x)/10 for x in row] for row in rng.normal(size=(4, 3))]
            if j % 3 != 2:
                t = 0.3 if j % 3 == 0 else 2.5
                z[3] = [z[0][i]+z[1][i]-z[2][i]-
                        (t*zeta if i == 0 else 0) for i in range(3)]
            if j % 2:
                a[3] = [a[0][i]+a[1][i]-a[2][i] for i in range(3)]
            check(all(dot(v, v) < eta**2 for v in z), "ball")

            def along(h):
                return evalface([[x+h*y for x, y in zip(u, v)]
                                 for u, v in zip(z, a)], zeta, eta)

            raw, clip, t = along(0)
            check(clip+mp.mpf("1e-40") >= raw, "nonnegative split")
            if raw*2 <= zeta**2:
                checked["equal"] += 1
                check(abs(clip-raw) < mp.mpf("1e-40"), "exact at small chord")
            elif 2 < t < 3:
                checked["transition"] += 1
            else:
                checked["outside"] += 1
            cr = [a[0][i]+a[1][i]-a[2][i]-a[3][i] for i in range(3)]
            d2 = mp.diff(lambda h: along(h)[1], 0, 2)
            loss = float((dot(cr, cr)/2-d2)/(zeta*sum(dot(v,v) for v in a)))
            largest = max(largest, loss)
            check(loss < 100, "sample second variation")
    # Violates a putative zero-curvature lower bound on the full product ball.
    eta = mp.mpf("1e-5")
    zeta = eta/100

    def bad(t):
        z = [[t, 0, -eta/2], [0, t, 0], [t, 0, 0], [0, t, 0]]
        return evalface(z, zeta, eta)

    raw = mp.diff(lambda h: bad(h)[0], 0, 2)
    clip = mp.diff(lambda h: bad(h)[1], 0, 2)
    check(raw < -eta and abs(clip) < 10*eta**2, "negative tangent example")
    return dict(checked) | {"max_scaled_loss": largest,
                            "raw_d2": float(raw), "extended_d2": float(clip)}



def character():
    """Quadrature against S^3 without using Bessel recurrence for the integral."""
    worst = 0.
    for x in (0.2, 1., 6., 120., 600., 6000.):
        inu = ive(1, x)
        den = quad(lambda t: exp(-2*x*np.sin(t/2)**2)*np.sin(t)**2, 0., pi,
                   epsabs=1e-20, epsrel=1e-12, limit=300)[0]
        for j in range(1, 15):
            num = quad(lambda t: exp(-2*x*np.sin(t/2)**2)*np.sin(t)*np.sin(j*t),
                       0., pi, epsabs=3e-13*den, epsrel=1e-12, limit=300)[0]
            err = abs(num/(den*j) - ive(j, x)/inu)
            check(err < 2e-11, "character coefficient")
            worst = max(worst, err)
    rates = []
    for b in (1, 3, 8, 100, 1000, 10000):
        alpha = asinh(1/(4*b)) + asinh(5/(12*b))
        x = 6*b
        s = ive(3, x)/ive(1, x)
        rates.append([b, round(8*b*alpha, 8), round(-8*b*log(s), 8)])
        for m in range(1, 81):
            check(ive(2*m+1, x)/ive(1, x) < exp(-m*alpha), "path contraction")
        for r in (6*b+2, 12*b+2, 48*b+2):
            rho = (r-2)*alpha
            q = exp(-2*rho)
            closed = (9*q - 2*q*q + q**3)/(1-q)**3
            direct = sum((2*m+1)**2 * q**m for m in range(1, 50))
            check(abs(direct/closed-1) < 1e-13, "geometric sum")
            exact = sum((2*m+1)**2*(ive(2*m+1, x)/ive(1, x))**(2*(r-2))
                        for m in range(1, 50))
            check(exact < closed, "Plancherel")
    check(abs(rates[-1][2]-16/3)<6e-5, "leading coefficient")
    return {"quadrature_max": float(worst), "eight_b_alpha_and_exact": rates}


def binary_graph():
    """Exhaust gauge averaging and edge-subset conditions on a finite graph."""
    edge = [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 2), (3, 6)]
    src, tgt = np.array(edge).T
    signs = np.array(list(product((-1, 1), repeat=len(edge))))
    gauges = np.array(list(product((-1, 1), repeat=7)))
    changes = gauges[:,src]*gauges[:,tgt]
    weights = (signs+1)//2
    even = []
    core = []
    for row in weights:
        deg = Counter(x for bit, p in zip(row, edge) if bit for x in p)
        if 1 not in deg.values():
            core.append(sum(row))
        if all(not i % 2 for i in deg.values()):
            even.append(sum(row))
    check(sorted(even) == [0, 4, 4, 6], "cycle space")
    check(all(i == 0 or i >= 4 for i in core), "girth")
    for t in (.09, .23, .45, .85):
        projected = np.mean(np.prod(1+t*signs[:, None, :]*changes[None, :, :],
                                      axis=-1), axis=-1)
        v = np.mean(projected**2)
        check(abs(v - sum(t**(2*i) for i in even)) < 1e-13, "orthogonal terms")
        check(v <= sum(t**(2*i) for i in core)+1e-13, "leaf bound")
        check(np.mean(projected*np.log(projected)) <= log(v)+1e-13, "Renyi")
    # Without gauge averaging even a single noisy edge has positive divergence.
    t = .45
    check((1+t)*log(1+t)+(1-t)*log(1-t) > 0, "unaveraged edge")
    return {"surviving_binary_sizes": list(map(int, sorted(even))),
            "no_leaf_sizes": list(map(int, sorted(core)))}


def info_check():
    """Test the two-terminal inequality and an erased middle on finite kernels."""
    tol = 1e-11

    def info(p):
        return np.sum(p*np.log(p/(p.sum(0, keepdims=True)*p.sum(1, keepdims=True))))

    def entropy(p):
        return -np.sum(p*np.log(p))

    for j in range(48):
        a = rng.uniform(.005, 1, size=(6, 6))
        p = a @ a.T + np.eye(6)*rng.uniform(.1, 12)
        swap = np.eye(6)[[1, 0, 3, 2, 5, 4]]
        p = p+swap @ p @ swap
        q = (np.eye(6)+swap)/2
        k = q @ np.linalg.matrix_power(p, 2)
        z = np.trace(q @ np.linalg.matrix_power(p, 4))
        lam = np.linalg.eigvalsh(p)[-1]
        law = k**2/z
        check(abs(law.sum()-1) < tol, "projected law")
        h = info(law)
        check(h+tol >= log(z/lam**4), "heat lower")
        # A and B opposite. One arc supplies the single central state C.
        raw = np.einsum("ac,cb,ba->abc", p, p, k)/z
        if j == 0:
            check(np.max(abs(raw.sum(-1)-law)) > tol, "raw states differ")
        joint = np.einsum("ac,cb,ba->abc", q @ p, p, k)/z
        check(np.max(abs(joint.sum(-1)-law)) < tol, "split projection")
        ac, bc = joint.sum(1), joint.sum(0)
        conditional = entropy(ac)+entropy(bc)-entropy(ac.sum(0))-entropy(joint)
        check(conditional+info(ac)+tol >= h, "conditional chain")
    # Demonstrate that a small conditional residue is compatible with
    # almost full memory in a marginal.
    p = np.eye(2)*1000000+np.ones((2, 2))
    k = p @ p
    j = np.einsum("ac,cb,ba->abc", p, p, k)/np.trace(k @ k)
    ac, bc = j.sum(1), j.sum(0)
    residue = entropy(ac)+entropy(bc)-entropy(ac.sum(0))-entropy(j)
    check(info(ac) > .69 and abs(residue) < 1e-8, "remaining marginal")
    return {"cases": 48, "memory_example": float(info(ac)), "residue": float(residue)}


def main():
    result = {
        "box_min_scaled": {r: [box(r, i) for i in axes] for r in (2, 3, 4)},
        "r_cost_lower_ratio": [power_witness(r) for r in (4, 8, 16, 64, 256)],
        "face_max_multiplicity": [slides(r) for r in range(2, 9)],
        "corner_green": [trace_bound(r) for r in (2, 3, 4, 5, 8, 16, 32, 64)],
        "signs": binary(), "nonlinear_fields": [field_test(r) for r in (3, 4)],
        "second_derivatives": nonlinear(), "single_link": character(),
        "support": binary_graph(), "information": info_check()
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
