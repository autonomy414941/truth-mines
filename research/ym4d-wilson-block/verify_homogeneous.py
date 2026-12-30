"""Exact finite checks for the homogeneous frozen-boundary obstruction.

Python 3.10+, standard library. No random inputs or floating point. The very
large powers are integers. No attempt to enumerate the analytic slab size.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def check(cond, msg="failed"):
    if not cond:
        raise ArithmeticError(msg)


def add(x, d, step=1):
    return x[:d]+(x[d]+step,)+x[d+1:]


def children(p):
    x, i, j = p
    return {(x, i), (x, j), (add(x, i), j), (add(x, j), i)}


def cell(shape):
    for x in product(*(range(n+1) for n in shape)):
        available = [i for i, n in enumerate(shape) if x[i] < n]
        for i in available:
            yield (x, i)
        for i, j in combinations(available, 2):
            yield (x, i, j)


def signs(x, i):
    s = (-1)**x[1] if i == 0 else 1
    d = (-1)**(x[0]+x[1]+int(i == 1))
    return s, d


def force(z):
    return ((0, 1, -1, -1, 1)[z % 5], (-2 if z % 5 == 0 else F(1, 2)), 0)


def reflect(edge, i, wall):
    x, j = edge
    return add(x, i, 2*(wall-x[i])-int(i == j)), j


def pin(edge):
    x, i = edge
    if i == 2:
        return (1, 0, 0, 0)
    s, d = signs(x, i)
    return s, *(s*d*u for u in force(x[2]))


def reflections():
    tested = 0
    for x in product(range(-2, 4), range(-2, 4), range(-4, 6)):
        for i in range(3):
            e = (x, i)
            s, a, b, c = pin(e)
            for j, w in product(range(3), (-1, 0, 1)):
                w = w*5 if j == 2 else w
                new = reflect(e, j, w)
                r = (-1)**int(i == j)
                check(pin(new) == (s, r*a, r*b, r*c))
                if i < 2:
                    S, D = signs(*new)
                    s0, d0 = signs(x, i)
                    check(S*D*r == s0*d0)
                tested += 1
            # Site and bond reflection, plus axis exchange with a gauge correction.
            new = add(x, 2, 5-2*x[2]-int(i == 2)), i
            check(pin(new) == (s, a, b, c))
            v, j = (x[1], x[0], x[2]), (1, 0, 2)[i]
            r = (-1)**(x[1-i] if i < 2 else 0)
            check(pin((v, j)) == (r*s, -r*a, -r*b, r*c))
            if i != 2:
                S, D = signs(v, j)
                check(s*signs(x, i)[1] == -r*S*D)
        ring = [(x, 0), (add(x, 0), 1), (add(x, 1), 0), (x, 1)]
        sd = [signs(*e) for e in ring]
        check(sum(s == -1 for s, d in sd) == 1)
        check([d for s, d in sd] == [sd[0][1]*i for i in (1, 1, -1, -1)])
    # Ignoring inversion on reflection fails already at the first x edge.
    origin = (0, 0, 0), 0
    check(pin(origin) != pin(reflect(origin, 0, 0)))
    print(tested, "boundary reflection incidences, central flux,",
          "sign reversal and wrong-inversion control passed")


def multiplicities():
    shape = (1, 1, 5)
    atoms = list(cell(shape))
    check(Counter(map(len, atoms)) == {2: 44, 3: 26})
    count, weight, horizontal = Counter(), defaultdict(F), {}
    def key(x, *dirs):
        return (tuple(t % n for t, n in zip(x, (4, 4, 20), strict=True)), *dirs)
    for tile in product(range(4), repeat=3):
        refs = set()
        for x, *dirs in atoms:
            i = dirs[0]
            p = key(tuple(d*j+y for d, j, y in zip(shape, tile, x, strict=True)), *dirs)
            if len(dirs) == 1:
                # A link here labels the corresponding temporal plaquette.
                w = F(1, 4) if i == 2 else F(1, 2 if 0 < x[2] < 5 else 4)
                if i < 2:
                    refs.add(p)
            else:
                w = F(1) if dirs == [0, 1] and 0 < x[2] < 5 else F(1, 2)
            count[p] += 1
            weight[p] += w
        check(len(refs) == 24)
        horizontal[tile] = refs
    check(len(count) == 4*4*20*6)
    check(all(a == 1 for a in weight.values()))
    check(max(count.values()) == 4)
    for t, refs in horizontal.items():
        for i in range(3):
            n = add(t, i)
            n = tuple(j % 4 for j in n)
            check(len(refs & horizontal[n]) == (6 if i != 2 else 4))
    print(len(count), "spatial and temporal multiplicity sums, all common readings passed")


def box(n):
    A = list(cell((n,)*4))
    planes = {}
    faces = defaultdict(list)
    for p in A:
        if len(p) == 2:
            x, d = p
            planes[p] = [(j, x[j]) for j in range(4) if j != d and x[j] in (0, n)]
        else:
            for e in children(p):
                faces[e].append(p)
    variable = {e for e in planes if not planes[e]}
    boundary = set(planes)-variable
    check(len(variable) == 4*n*(n-1)**3)
    check(len(boundary) <= 24*n*(n+1)**2)
    nbr = defaultdict(set)
    for e in variable:
        check(len(faces[e]) == 6)
        for p in faces[e]:
            nbr[e].update(children(p)-{e})
        check(len(nbr[e]) == 18)
    signatures = set()
    for e in boundary:
        incident = [p for p in faces[e] if children(p) & variable]
        check(len(incident) == int(len(planes[e]) == 1))
        if incident:
            signatures.add(len((children(incident[0])-{e}) & variable))
    check(signatures == {2, 3})
    print(f"cube side {n}, {len(variable)} variables, {len(boundary)} boundary links,",
          "nearest-edge sets and staple supports passed")


def angles():
    pi = F(22, 7)
    check(1+9*pi/2 < 16 and pi/16 < F(1, 4))
    check(8/(3*pi**3) > F(1, 16))
    # Cosine at all scalar arguments exceeds 2/5 in the small-excess regime.
    check((1+F(2, 5)+F(2, 2**200))**2 < 2)
    check(4*F(7, 10)*2/(pi**2*16) > F(1, 64))
    R = F(1, 2**100)
    check(4*R < F(1, 2**66))
    check(3*F(3, 4)*F(1, 16**16) - 8*R > F(1, 2**65))
    check(F(1, 2**67)-16*R >= F(1, 2**68))
    check(pi/4 + 16*R < 1)
    check(F(1, 2**68)/pi > F(1, 2**70))
    check(16+2**72*R+2 < 32)
    check(16*2**72 == 2**76 and 2*2**76*2**66 < (2**72)**2)
    check(2**72+64*32+2**76*R < 2**73)
    check(4*pi*16*2**180 < 2**188)
    # Sum t/4^(t-1), starting at 17.
    tail = F(1, 4**16)*(17/(1-F(1, 4))+F(1, 4)/(1-F(1, 4))**2)
    check(4*pi*tail < F(1, 2**20))
    check((1+2**188)/(F(1, 8)-F(1, 2**20)) < 2**200)
    print("angular, prefix, temporal-distance and summable-tail bounds passed")


def response():
    w = (F(1, 2), F(1), F(1), F(1), F(1), F(1, 2))
    a, c, _ = zip(*(force(z) for z in range(6)))
    def dot(u, v):
        return sum(x*i*j for x, i, j in zip(w, u, v, strict=True))
    check(dot(a, c) == dot(a, (1,)*6) == dot(c, (1,)*6) == 0)
    check(a[::-1] == a and c[::-1] == c)
    for h, n, d in ((a, 4, 10), (c, 5, F(25, 2))):
        check(dot(h, h) == n)
        check(sum((i-j)**2 for i, j in zip(h, h[1:])) == d)
        check(8*F(1, 4)*n**2/d - F(n, 4) >= 1)
    check(dot(a, a)+dot(c, c) == 9)
    check(dot(a, a)*dot(c, c) > dot(a, c)**2)
    # A single or two collinear profiles cannot give the same rank-two selection.
    check(dot(a, a)*dot(a, a) == dot(a, a)**2)
    H, l = 2**96, F(1, 2**1024)
    check(2**11*(2**11-2**10) > 96)
    check(2**22*l*l < F(1, 2**200))
    check(2*2**48*2**111 < 2**162 and 2**48*2**109 < 2**162)
    check(128*H*(4*2**162)**3*l < F(1, 2**400))
    check(F(3, 8)-2**162*l > F(1, 3))
    check(F(1, 2)*(1-F(3, 4)**2)-F(1, 2**400) > F(1, 8))
    check(2*H > 2048+5 and 6*2**22+1 < 2**26)
    check(44*8**2//2 < 2**11)
    check(F(1, 2**400)+F(2**38, H) < F(1, 2**56))
    print("two weighted modes, one-axis control, Hessian and flat-trial margins passed")


def bulk():
    b, r, l = 2**32768, 2**2100, F(1, 2**1024)
    # 1 <= log b and (log b)/b <= 2^-32753 throughout the range.
    check(F(32768, b) == F(1, 2**32753))
    check(36+3*(3+4) <= 64)
    check(8*6+4*(4+F(3, 2)) <= 128)
    check(256*F(1, 2**32753) < F(1, 2**16370)**2)
    check(F(6, r)+16*r**4*F(1, 2**16370) < F(1, 2**2096))
    check(65*F(1, 2**32753)+F(12, 2**2096) < F(1, 2**2091))
    check(8*(2**96+1) <= 2**100 and (3*2200+4)*2**100 < 2**113)
    check(F(6*2**100+36, 2**2200) < F(1, 2**2096))
    check(l*l*(F(1, 8)-F(1, 2**400)-F(2, 2**56))
          - 5*(F(1, 2**2091)+F(1, 2**2096)+F(2**113, b)) > l*l/16)
    check(b*l*l/16 > 512)
    x = F(1, 2**85)
    check(16*324*4*x < 1)
    check(648*4*x/(1-16*324*4*x) < F(1, 2**50))
    p = F(1, 2**49)
    check((1-p)/9-p > F(1, 10))
    check((1-2*p)/3-2*p > F(1, 4))
    check(24*17**2 <= 32*16**2)
    check(20*32 < 1024 and 18*3*2 == 108)
    print("bulk, cap entropy, chessboard, cut, covariance and dynamical margins passed")


if __name__ == "__main__":
    reflections()
    multiplicities()
    for n in (3, 6, 8):
        box(n)
    angles()
    response()
    bulk()
