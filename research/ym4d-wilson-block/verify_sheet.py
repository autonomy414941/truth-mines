"""Finite checks for the positive-coupling sheet.

Run alongside verify.py using Python 3.10 or later. All checks are independent
of floating point, sampling and assertion-elimination flags.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path

geom = run_path(str(Path(__file__).with_name("verify.py")))
(check, add, plus, edges, ring, support, sites, head, sweep,
 negative_edges, annulus, shift_faces, O, B, T) = (
    geom[n] for n in ("check", "add", "plus", "edges", "ring", "support",
                      "sites", "head", "sweep", "negative_edges", "annulus",
                      "shift_faces", "O", "B", "T"))
C = ((1, 0, 0, 0), 0, 1)


def free_edge_certificate():
    """Peel in lexicographic order, retaining all of A.

    Gauge the final spanning tree to one. Reverse substitution gives integer
    powers of the sole remaining holonomy in the flat case. Error budgets
    propagate by addition, independently of noncommutation.
    """
    for h, expected in ((head(), -2), (head(True), 0)):
        fs = h-{C}
        check(C in h)
        E, A = support(fs), ring(O)
        V = sites(E)
        history = []
        while fs:
            inc = Counter(e for f in fs for e, s in edges(f))
            opts = [(e, f, s) for f in fs for e, s in edges(f)
                    if inc[e] == 1 and e not in A]
            check(opts, "peeling stalled")
            e, f, s = min(opts)
            history.append((e, f, s))
            fs.remove(f)
            E.remove(e)
        check(len(history) == len(h)-1)
        check(len(E) == len(V) and sites(E) == V and A <= E)
        pivot = min(A)
        graph = defaultdict(set)
        for a, j in E-{pivot}:
            b = add(a, j)
            graph[a].add(b)
            graph[b].add(a)
        visited, todo = set(), [O]
        while todo:
            v = todo.pop()
            if v not in visited:
                visited.add(v)
                todo.extend(graph[v]-visited)
        check(visited == V)
        powers = {e: int(e == pivot)*dict(edges((O, 0, 1))).get(e, 0) for e in E}
        errors = {e: 0 for e in E}
        for e, f, s in reversed(history):
            others = [(a, t) for a, t in edges(f) if a != e]
            powers[e] = -s*sum(t*powers[a] for a, t in others)
            errors[e] = 1+sum(errors[a] for a, t in others)
        power = sum(t*powers[a] for a, t in edges(C))
        budget = sum(errors[a] for a, t in edges(C))
        check(power == expected)
        if expected:
            check((len(h), len(V), len(powers), budget) == (38, 36, 73, 45))
        print(f"{len(history)} free edges, {len(V)-1} tree links, C exponent",
              f"{power}, chord budget {budget}")


def aux(f):
    (x, y, z, t), i, j = f
    a, b = sorted(((1, 0, 2, 3)[i], (1, 0, 2, 3)[j]))
    return ((2+y, x-1, 1+z, 2+t), a, b)


def halves():
    H = add(O, 3, -4)
    return {(2, 1): (sweep(ring(H), 2, 8), H, add(H, 2, 8)),
            (2, -1): (sweep(ring(add(H, 2, -8)), 2, 8), H, add(H, 2, -8)),
            (3, -1): (sweep(ring(add(O, 3, -8)), 3, 4), H, add(O, 3, -8)),
            (3, 1): (sweep(ring(T), 3, 7), T, add(O, 3, 8))}


def tile():
    core = head() | sweep(ring(add(O, 3, -4)), 3, 4)
    A, B1, B2 = ring(O), ring(plus(B, T)), ring(add(B, 3, 2))
    neg = negative_edges() & support(core)
    check(len(core) == 54)
    check(all(len(neg & ring(x, i, j)) % 2 == 0 for x, i, j in core))
    check(all(len(neg & r) % 2 == 1 for r in (A, B1)))
    main = core.copy()
    for (i, direction), (fs, a, b) in halves().items():
        first, last = ring(a), ring(b)
        annulus(fs, first, last)
        check(support(fs) & support(main) == first)
        check(sites(support(fs)) & sites(support(main)) == sites(first))
        check(len(neg & first) % 2 == 1)
        check(b[i] == direction*8)
        main.update(fs)
    check(len(main) == 162)
    auxfs = {aux(f) for f in head()-{C}}
    check(len(auxfs) == 37 and aux(C) == (add(B, 3, 2), 0, 1))
    check(B2 <= support(auxfs))
    check(not sites(support(auxfs)) & sites(support(main)))
    small = sweep(B1, 3, 1)
    annulus(small, B1, B2)
    check(support(small) & support(main) == B1)
    check(support(small) & support(auxfs) == B2)
    check(sites(support(small)) & sites(support(main)) == sites(B1))
    check(sites(support(small)) & sites(support(auxfs)) == sites(B2))
    one = (plus(B, T), 0, 3)
    check(one in small)
    data = {f: 'b' for f in main | auxfs | small}
    data[one] = 'one'
    data[(O, 0, 1)] = 'h'
    check(len(data) == 204)
    # Only the four rims reach a wall.
    for (i, direction), (_, a, b) in halves().items():
        E = support(data)
        check({v for v in sites(E) if v[i] == 8*direction} == sites(ring(b)))
        check({e for e in E if e[1] != i and e[0][i] == 8*direction} == ring(b))
    check(all(-8 <= x[i] <= 8 for x in sites(support(data)) for i in (2, 3)))
    print("54 core, 162 main and 204 selected faces, signs, boundaries,",
          "auxiliary aperture and connector passed")
    return data


def reflected(f, i, wall=0):
    x, a, b = f
    return add(x, i, 2*(wall-x[i])-int(i in (a, b))), a, b


def wrap(f, lengths):
    x, a, b = f
    return tuple(y % l for y, l in zip(x, lengths, strict=True)), a, b


def extension(data, counts):
    lengths = (64, 64, 16*counts[0], 16*counts[1])
    ntiles = counts[0]*counts[1]
    weights, seen_links = {}, Counter()
    for z, t in product(range(counts[0]), range(counts[1])):
        shift = (8, 8, 8+16*z, 8+16*t)
        faces = {}
        for f, w in data.items():
            if z % 2:
                f = reflected(f, 2)
            if t % 2:
                f = reflected(f, 3)
            x, a, b = f
            g = wrap((plus(x, shift), a, b), lengths)
            check(g not in weights)
            weights[g] = faces[g] = w
        seen_links.update({(wrap((x, i, i), lengths)[0], i)
                           for x, i in support(faces)})
    check(Counter(seen_links.values())[2] == 2*4*ntiles and max(seen_links.values()) == 2)
    check(Counter(weights.values()) == Counter(b=202*ntiles, one=ntiles, h=ntiles))
    for x, a in seen_links:
        for i in range(4):
            if i == a:
                continue
            for y in (x, add(x, i, -1)):
                f = wrap((y, min(i, a), max(i, a)), lengths)
                weights.setdefault(f, 'epsilon')
    check(all(0 <= x[0] < 16 and 0 <= x[1] < 16 for x, a, b in weights))
    for i in (2, 3):
        for f, w in weights.items():
            check(weights[wrap(reflected(f, i), lengths)] == w)
            x, a, b = f
            check(weights[wrap((add(x, i, 32), a, b), lengths)] == w)
    # Negative control. Reflecting just the base point makes an error on
    # each perpendicular face. A t-directed weak connector detects it.
    def naive(f):
        x, a, b = f
        return wrap((add(x, 3, -2*x[3]), a, b), lengths)
    check(any(w == 'one' and weights.get(naive(f)) != w for f, w in weights.items()))
    holes = sum(w == 'epsilon' for w in weights.values())
    check(holes <= 24*204*ntiles and len(weights) < 8192*ntiles)
    check(holes % ntiles == 0)
    print(f"{counts} tiles, {holes//ntiles} weak neighbors per tile,",
          "site reflection, support, periodicity and negative control passed")
    return holes//ntiles


def folded(S, i, j, lengths, side):
    n = lengths[i]
    rep = {x for x in S if ((x[i]-j) % n < n//2) == side}
    return rep | {add(x, i, ((2*j-1-x[i]) % n)-x[i]) for x in rep}


def dissemination():
    for lengths in ((2, 8), (4, 16), (8, 32), (8, 4)):
        for orig in product(*(range(n) for n in lengths)):
            S = {orig}
            for i, n in enumerate(lengths):
                left, width = orig[i], 1
                while width < n:
                    S1 = folded(S, i, left+width, lengths, False)
                    S2 = folded(S, i, left+width, lengths, True)
                    check(not S2 and len(S1) == 2*len(S))
                    S, width = S1, width*2
            check(len(S) == lengths[0]*lengths[1])
    print("reflection dissemination for 4 shapes and every starting tile passed")


def spectrum():
    # Integer spectra including zero and ties. Removing any subset can
    # depress purity if the vacuum is sufficiently small. Check the precise
    # conditional inequality and exhibit a failure without that condition.
    tests = 0
    for x in product((0, 1, 2, 4, 8, 16), repeat=5):
        if x[0] == 0 or x[0] != max(x):
            continue
        full = F(sum(t*t for t in x), sum(x)**2)
        for mask in range(16):
            neutral = [x[0]]+[x[j+1] for j in range(4) if mask & (1 << j)]
            proj = F(sum(t**8 for t in neutral), sum(t**4 for t in neutral)**2)
            if full > F(1, 2):
                check(proj >= full)
                tests += 1
    check(tests > 0)
    check(F(2*20**2+40, 80**2) > F(20**2+40, 60**2))
    print(tests, "finite-spectrum implications and unguarded deletion control passed")


def constants():
    b, tau, eta, eps, r = 2**80, F(1, 2**32), F(1, 256), F(1, 2**24), F(1, 2**14)
    check(9*2*162*tau < eta**2)
    check((r/2)**3/16 == F(1, 2**49))
    check(3*b*r*r/8 > 49+50)
    check(48*r+40*F(1, 2**50) < F(1, 128))
    check(F(1, 6)/(1-F(1, 20)) < F(1, 4))  # sinh 1 - 1
    check(F(1, 6)-F(2, 128) > F(1, 8))
    check(24*204 < 8192 and 2*eps*8192 <= F(1, 1024))
    # log 2 in (1/2,1), log b >= 40. Entropy bound for cap b^(-1/2).
    check(816*(4+F(3, 2)*40)+8*204+F(1, 1024) < 2048*40)
    check(816*F(3, 2) < 2048)
    check(2048*80 <= F(b, 2**33))
    check(tau-F(1, 2**33) == F(1, 2**33))
    u = F(1, 2**100)
    check(F(b, 2**37) > 100)
    check(4*648*u**4/(1-16*324*4*u**4) < u)
    check(F(1, 32)-F(1, 8)+2*eta < -F(1, 16))
    check(-4*(1-eta**2/2)+2 < -F(1, 16))
    check(-F(511, 512*16)+F(6, 512) < -F(1, 32))
    check(-F(1, 32)+F(1, 1024) < -F(1, 64))
    check(4*64**2//64 >= 256)
    check(8*(F(1, 2**256)+1025*u) < F(1, 2))
    # exp(0.68) < 1.98 by summing through degree 3 and bounding the tail.
    x = F(68, 100)
    check(1+x+x**2/2+x**3/6+x**4/24/(1-x/5) < F(198, 100) < 2-48*u)
    # One-half Cauchy--Schwarz and the small circle around i*pi/2.
    check(8*(2*u**16+u) < F(1, 2**40)**2)
    check(eta**2/2 + F(2, 2**40) < F(1, 2**16))
    radius = F(1, 2**14)
    check((F(11, 7)+radius)/(1-radius) < 2)
    check(radius-radius**3/6 > radius/2)
    check(2*F(1, 2**16) == radius/2)
    check(9*162 == 1458)
    print("field, entropy, contour, phase selection, purity and complex margins passed")


if __name__ == "__main__":
    free_edge_certificate()
    tile_data = tile()
    check(extension(tile_data, (2, 2)) == extension(tile_data, (4, 8)))
    dissemination()
    spectrum()
    constants()
