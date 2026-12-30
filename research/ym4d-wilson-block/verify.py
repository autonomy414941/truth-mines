"""Exact checks for the cubical Wilson boundary-influence construction.

Integer lattice coordinates, rational quaternions, no Monte Carlo. The large
side and temperature estimates are analytic. This file checks their finite
inputs, small geometries, negative controls and combinatorial recurrences.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(truth, msg="check failed"):
    if not truth:
        raise AssertionError(msg)


def add(x, i, h=1):
    return x[:i] + (x[i]+h,) + x[i+1:]


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def edges(f):
    """Boundary with directions of the positive face f."""
    x, a, b = f
    check(a < b)
    return (((x, a), 1), ((add(x, a), b), 1),
            ((add(x, b), a), -1), ((x, b), -1))


def ring(x, a=0, b=1):
    return frozenset(e for e, _ in edges((x, a, b)))


def support(faces):
    return {e for f in faces for e, _ in edges(f)}


def sites(E):
    return {u for x, d in E for u in (x, add(x, d))}


def prism_skin(poly, a=0, b=2, c=1):
    """2-boundary of a union of cubes over coordinate squares."""
    patch = set()
    for x in poly:
        for k, i, j in ((a, b, c), (b, c, a), (c, a, b)):
            for y in (x, add(x, k)):
                face = y, min(i, j), max(i, j)
                patch.symmetric_difference_update({face})
    return patch


def sweep(E, i, h):
    return {(add(x, i, s), min(j, i), max(j, i))
            for x, j in E for s in range(h)}


def shift_faces(fs, t):
    return {(plus(x, t), a, b) for x, a, b in fs}


def shift_edges(es, t):
    return {(plus(x, t), a) for x, a in es}


O = (0, 0, 0, 0)
B = (2, 0, 1, 0)
S = ((1, 0, 0, 0), 0), ((2, 0, 0, 0), 2)
T = (0, 0, 0, 1)
HUBS = (-12, -8, -4, 0, 1)


def shell(which, control=False):
    z = -which
    poly = {(i, 0, z, which) for i in range(3)}
    if control:
        poly = {(i, 0, 0, which) for i in range(3)}
    elif which:
        poly.add((2, 0, 0, 1))
    return prism_skin(poly) - {(add(x, 3, which), 0, 1) for x in (O, B)}


def head(control=False):
    joint = sweep(ring(O) | ring(B) | set(S), 3, 1)
    return shell(0) | shell(1, control) | joint


def cell():
    return head() | sweep(ring(add(O, 3, -12)), 3, 12)


def negative_edges():
    """A central sign chosen once, independent of the sampled field."""
    neg = {((x, 0, z, 0), 1) for x, z in [(1, 0), (2, 0), (3, 0), (3, 1)]}
    neg |= {((x, 0, z, 1), 1) for x, z in [(1, 0), (2, 0), (2, 1)]}
    neg |= {((x, 1, 1, 0), 3) for x in (2, 3)}
    neg |= {((1, 0, 0, t), 1) for t in range(-12, 0)}
    return neg


def annulus(faces, end1, end2):
    """Test a genuine connected orientable surface with two boundary loops."""
    inc = defaultdict(dict)
    links = defaultdict(lambda: defaultdict(list))
    for f in faces:
        ds = edges(f)
        for e, sign in ds:
            inc[e][f] = sign
        for i, (e, sign) in enumerate(ds):
            w = e[0] if sign == 1 else add(*e)
            e0 = ds[i-1][0]
            links[w][e].append(e0)
            links[w][e0].append(e)
    check(all(len(v) in (1, 2) for v in inc.values()), "edge branching")
    check(not sites(end1) & sites(end2))
    check({e for e, v in inc.items() if len(v) == 1} == end1 | end2)
    check(len(links)-len(inc)+len(faces) == 0)
    for x, L in links.items():
        seen = set()
        todo = [next(iter(L))]
        while todo:
            h = todo.pop()
            if h not in seen:
                seen.add(h)
                todo.extend(L[h])
        check(seen == set(L), "pinched vertex")
        deg = [len(N) for N in L.values()]
        check(set(deg) <= {1, 2})
        check(deg.count(1) == 2*int(x in sites(end1 | end2)))
    face = next(iter(faces))
    orient, queue = {face: 1}, [face]
    while queue:
        f = queue.pop()
        for e, sign in edges(f):
            for g, s in inc[e].items():
                if g == f:
                    continue
                z = -orient[f]*sign*s
                if g not in orient:
                    orient[g] = z
                    queue.append(g)
                check(orient[g] == z, "nonorientable annulus")
    check(orient.keys() == faces)
    boundary = {e: sum(orient[f]*s for f, s in v.items())
                for e, v in inc.items() if len(v) == 1}
    return boundary


def ranks(fs, modulus):
    """First Betti number, by elimination on cellular boundaries."""
    inds = {e: j for j, e in enumerate(sorted(support(fs)))}
    basis = {}
    for f in sorted(fs):
        v = {inds[e]: s % modulus for e, s in edges(f)}
        while v:
            j = max(v)
            if j not in basis:
                basis[j] = v
                break
            r = v[j]*pow(basis[j][j], -1, modulus)
            for i, z in basis[j].items():
                v[i] = (v.get(i, 0)-r*z) % modulus
                if not v[i]:
                    del v[i]
    return len(inds)-len(sites(inds))+1-len(basis)


def check_cell():
    for k in (0, 1):
        A0, B0 = add(O, 3, k), add(B, 3, k)
        fs = shell(k)
        bdy = annulus(fs, ring(A0), ring(B0))
        check(len(fs) == 12+4*k)
        check(shift_edges(S, (0, 0, 0, k)) <= support(fs))
        sig = lambda x: {bdy[e]*s for e, s in edges((x, 0, 1))}
        check(len(sig(A0)) == len(sig(B0)) == 1)
        check((sig(A0) == sig(B0)) == bool(k), "boundary orientation")
    check(len(head()) == 38 and len(cell()) == 86)
    neg = negative_edges()
    check(neg <= support(cell()))
    check(all(len(neg & ring(x, a, b)) % 2 == 0 for x, a, b in cell()))
    for t in HUBS:
        check(len(neg & ring(add(O, 3, t))) == 1)
    for x in (B, plus(B, T)):
        check(len(neg & ring(x)) == 1)
    for fs in (head(), cell()):
        check([ranks(fs, p) for p in (2, 3, 5, 7)] == [1, 0, 0, 0])
    # Replacing the second annulus by the first one removes the sign lock.
    check([ranks(head(True), p) for p in (2, 3, 5, 7)] == [1, 1, 1, 1])
    print("38-face head, 86-face cell, two opposite orientation tests,",
          "central cocycle and untwisted control passed")


def tube(x, j, d, positive):
    """Wire to the next cell in direction j. Only j=0,1 use parity."""
    if j < 2:
        h = add(x, 3, HUBS[j])
        strip = {add(add(h, j, p), 2, 0 if positive else -1)
                 for p in range(d+1)}
        t = add(h, j, d)
        return prism_skin(strip, j, 2, 1-j) - {(y, 0, 1) for y in (h, t)}, h, t
    if j == 2:
        h, length = add(x, 3, -4), d
    else:
        h, length = add(x, 3, 1), d-13
    return sweep(ring(h), j, length), h, add(h, j, length)


def network(d, k):
    """Exhaustive incidence check. Coordinates are translated by one in prose
    only when the exterior face is represented in a positive-index torus."""
    nodes = list(product(range(k), repeat=4))
    center = {v: tuple(i*d+d//2 for i in v) for v in nodes}
    cores, hubs, ys, observed = set(), set(), set(), set()
    edge_sets, ring_sets, occupied = set(), set(), set()
    links, wires, selected = Counter(), Counter(), set()
    for v, x in center.items():
        f = shift_faces(cell(), x)
        e = support(f)
        check(not e & cores)
        cores.update(e)
        hubs.update(add(x, 3, t) for t in HUBS)
        selected.update(f)
        test_sites = {a for a, b in ring(x)}
        check(not test_sites & observed)
        observed.update(test_sites)
        check(all(0 <= a < k*d for y in test_sites for a in y))

    def insert(fs, a, b, boundary=False):
        r1, r2 = ring(a), ring(b)
        annulus(fs, r1, r2)
        E = support(fs)
        expected = r2 if boundary else r1 | r2
        check(b in hubs and (boundary or a in hubs))
        check(E & cores == expected, "unexpected sharing with cell")
        check(not fs & selected, "duplicate face")
        selected.update(fs)
        check(not (E-expected) & edge_sets)
        check(not (E-expected) & ring_sets)
        check(not expected & edge_sets)
        edge_sets.update(E-expected)
        ring_sets.update(expected)
        check(len(fs) >= d and len(fs) <= 8*d)
        for x, i in E:
            if x[3] == -1:
                check(boundary)
                if i != 3:
                    check((x, i) in r1)
                else:
                    check(x in sites(r1))
            else:
                check(all(0 <= a0 < k*d for a0 in x))
        check(not occupied & (sites(E)-sites(expected)), "wire vertex collision")
        occupied.update(sites(E)-sites(expected))
        links.update(expected)
        wires[len(fs)] += 1

    for v, x in center.items():
        for i in range(4):
            if v[i] != k-1:
                ts = tube(x, i, d, not v[i] % 2)
                check(len(ts[0]) == (4*d+4, 4*d+4, 4*d, 4*d-52)[i])
                insert(*ts)
        if v[3] == 0:
            y = x[:3] + (-1,)
            ys.add(y)
            arm = sweep(ring(y), 3, d//2-11)
            insert(arm, y, add(x, 3, -12), True)
    check(len(ys) == k**3)
    check(sum(wires.values()) == 4*k**3*(k-1)+k**3)
    check(len(selected) <= 19*d*k**4)
    check(len(observed) == 3*k**4)
    # The first hub carries two x annuli and one incoming t annulus.
    check(max(links.values()) == min(k, 3))
    check(not occupied & sites(cores))
    # Two x-bridges turning to the same side share extra edges.
    left = tube(O, 0, d, True)
    right = tube(add(O, 0, d), 0, d, True)
    check((support(left[0]) & support(right[0])) > ring(left[2]))
    print(f"pitch {d}, {k**4} cells, {k**3} sources, {len(selected)} faces,",
          f"wire counts {dict(sorted(wires.items()))}, collision control passed")


def graph(k, dim):
    vs = list(product(range(k), repeat=dim))
    es = [(x, i) for x in vs for i in range(dim) if x[i]+1 < k]
    sq = [ring(x, i, j) for x in vs for i, j in combinations(range(dim), 2)
          if x[i]+1 < k and x[j]+1 < k]
    return vs, es, sq


def coboundaries(k, dim):
    vs, es, sq = graph(k, dim)
    nei = defaultdict(set)
    for s in sq:
        for e in s:
            nei[e].update(s-{e})
    check(max(map(len, nei.values())) <= 6*(dim-1))
    ids = {x: j for j, x in enumerate(vs)}

    def cut(U):
        return {(x, i) for x, i in es if (x in U) != (add(x, i) in U)}

    # For each distinct component, propagate its signs on a coordinate tree.
    cache = {}
    for mask in range(1 << (len(vs)-1)):
        minus = {x for x in vs[1:] if mask & (1 << (ids[x]-1))}
        rest = cut(minus)
        rebuilt = set()
        while rest:
            f = rest.pop()
            stack, W = [f], {f}
            while stack:
                around = rest & nei[stack.pop()]
                rest.difference_update(around)
                W.update(around)
                stack.extend(around)
            key = frozenset(W)
            if key not in cache:
                check(all(len(W & s) % 2 == 0 for s in sq))
                flip = set()
                for x in vs[1:]:
                    j = next(i for i, t in enumerate(x) if t)
                    parent = add(x, j, -1)
                    if (parent in flip) != ((parent, j) in W):
                        flip.add(x)
                check(cut(flip) == W)
                V = sites(W)
                low = [min(x[i] for x in V) for i in range(dim)]
                high = [max(x[i] for x in V) for i in range(dim)]
                check(all(h-l <= len(W) for h, l in zip(high, low)))
                full = any(h-l == k-1 for h, l in zip(high, low))
                if not full:
                    exterior = [x in flip for x in vs
                                if any(a < l or h < a
                                       for a, l, h in zip(x, low, high))]
                    check(len(set(exterior)) <= 1)
                cache[key] = flip
            rebuilt.symmetric_difference_update(cache[key])
        check(minus == rebuilt)
    print(f"{k}^{dim} free grid, {1 << (len(vs)-1)} sign classes,",
          f"{len(cache)} distinct components passed")


def constants():
    D, b, small_b, cap_n = 2**26, 2**80, 2**224, 2**64
    check(4*(D-13) >= D and 4*D+4 <= 8*D and 2*D-44 >= D)
    check(86+4*(4*D+4)+2*D <= 19*D)
    check(24*19*D*2**69 <= D**4)
    check(8/(3*F(22, 7)**3) > F(1, 16))
    # Tube has at most 2^29 factors. Costs use chord distance on S^3.
    M = 8*D
    check(F(19 + 3*29)*M*M <= F(b, 8))
    check((F(22, 7)+F(1, 16))**2/2 + F(1, 8) < 6)
    check((F(22, 7)/8+F(1, 16))**2/2 + F(1, 8) < F(1, 4))
    check(F(7, 4)**2/2 - F(1, 4) > 1)
    # Cell flatness, cap and conditional density.
    check(64*9*2*86 < 2**17)
    check(4*86*(18*3+4) <= 2**15)
    check(F(8*86, 2**36) < F(1, 2**26))
    check(F(1, 2**17)-F(1, 2**26)-F(2**15, b)-F(8*6, D) > F(1, 2**18))
    # A sign wall either contains many exceptional cells or can be flipped.
    check(2**18*8*256 <= 32*D)
    check(F(255, 256*8)-F(6, 256) >= F(1, 16))
    check(8*3**4 == 648 and 4*2**4 <= 648)
    check(6*3 == 18 and 18**2 == 324)
    check(F(b, 32*D) >= 50 and F(b, 2**18) >= 50)
    u = F(1, 2**50)
    geom = 16*324*5*u
    check(geom < 1)
    pwall = 648*5*u/(1-geom)
    check(pwall < F(1, 10**10))
    err = pwall+3*u
    mean = (1-err)*F(127, 128)-err
    check(mean > F(99, 100))
    # A selected site lift and one common boundary datum vs a single change.
    tv_budget = F(2, 2**69)
    check(mean - 2*tv_budget/(1-tv_budget) > F(9, 10))
    check(4*(2*D)**7 == 2**191)
    check(cap_n**3 >= 2*2**191)
    # The separate finite-side construction for 2 <= n < 2^64.
    check(12*4096 <= 256**2)
    check(5*(28+6*64)*cap_n**3 * 4096 <= small_b)
    check(F(1, 768)-F(2, 4096) > F(1, 2048))
    check(F(small_b, 2048*cap_n) > 50)
    check((1-u)*F(127, 128)-u > F(9, 10))
    check(4*F(9, 10) > 2 and 2*cap_n**2 <= 2**191)
    print("chain, caps, bad cells, wall sum, small boxes,",
          "strictly positive perturbations and final exponents passed")


if __name__ == "__main__":
    check_cell()
    network(44, 3)
    network(52, 2)
    for k, dim in [(4, 2), (2, 3), (2, 4)]:
        coboundaries(k, dim)
    constants()
