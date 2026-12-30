#!/usr/bin/env python3
"""Exact Frobenius certificate for a surface on a split cubic scroll over F_7.

Only the Python standard library is used. Coefficients of polynomials in t are
constant first. Complex coefficients (a,b) mean a+b*w with w^2+w+1=0.
"""
from itertools import product

P = 7
CUBIC = [[6, 5, 0, 1], [6, 0, 0, 0, 2], [0, 4, 5, 2, 1, 5],
         [1, 1, 0, 0, 5, 0, 2]]
LC = 5
FAC = [[2, 0, 1], [3, 2, 1], [4, 5, 1, 1], [2, 5, 3, 1],
       [1, 3, 3, 1, 1], [6, 0, 5, 3, 1]]
Z = (0, 0)
O = (1, 0)
W = (0, 1)
U = (1, 1)  # primitive sixth root


def check(ok, msg="check failed"):
    if not ok:
        raise ArithmeticError(msg)


def plus(x, y):
    return (x[0]+y[0], x[1]+y[1])


def scale(x, n):
    return (n*x[0], n*x[1])


def times(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c-b*d)


def power(x, n):
    r = O
    while n:
        if n % 2:
            r = times(r, x)
        n //= 2
        x = times(x, x)
    return r


def bar(x):
    return (x[0]-x[1], -x[1])


def norm(x):
    return times(x, bar(x))[0]


def divide(x, y):
    a, b = times(x, bar(y))
    m = norm(y)
    check(m and a % m == b % m == 0, "non-integral quotient")
    return (a//m, b//m)


def zsum(xs):
    t = Z
    for x in xs:
        t = plus(t, x)
    return t


MU = [power(U, j) for j in range(6)]
NEGLOG = {pow(3, j, P): -j % 6 for j in range(6)}


def trim(a, p=P):
    r = [x % p for x in a]
    while r and not r[-1]:
        r.pop()
    return r


def padd(a, b, p=P):
    r = list(a)+[0]*max(0, len(b)-len(a))
    for i, c in enumerate(b):
        r[i] += c
    return trim(r, p)


def pmul(a, b, p=P):
    r = [0]*(len(a)+len(b))
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i+j] += u*v
    return trim(r, p)


def pmany(*args):
    r = [1]
    for a in args:
        r = pmul(r, a)
    return r


def mod(a, f, p=P):
    a = trim(a, p)
    inv = pow(f[-1], -1, p)
    while len(a) >= len(f):
        s = len(a)-len(f)
        u = inv*a[-1] % p
        for j, v in enumerate(f):
            a[j+s] = (a[j+s]-u*v) % p
        while a and not a[-1]:
            a.pop()
    return a


def gcd(a, b, p=P):
    while b:
        a, b = b, mod(a, b, p)
    return [(v*pow(a[-1], -1, p)) % p for v in a] if a else []


def ppow(a, n, f, p=P):
    r = [1]
    while n:
        if n % 2:
            r = mod(pmul(r, a, p), f, p)
        n //= 2
        if n:
            a = mod(pmul(a, a, p), f, p)
    return r


def degrees(f, p=P):
    """Squarefree factor degrees using only gcd with X^(p^i)-X."""
    check(len(gcd(f, trim([i*f[i] for i in range(1, len(f))], p), p)) == 1,
          "not squarefree")
    h = [0, 1]
    ans = []
    for i in range(1, len(f)):
        h = ppow(h, p, f, p)
        d = len(gcd(f, padd(h, [0, -1], p), p))-1
        d -= sum(j for j in ans if i % j == 0)
        check(d >= 0 and d % i == 0)
        ans += [i]*(d//i)
        if sum(ans) == len(f)-1:
            break
    check(sum(ans) == len(f)-1)
    return tuple(ans)


def discriminant(c):
    a, b, u, d = c
    r = []
    for t in (pmany(b, b, u, u), pmany([-4], a, u, u, u),
              pmany([-4], b, b, b, d), pmany([-27], a, a, d, d),
              pmany([18], a, b, u, d)):
        r = padd(r, t)
    return r


def pack(a):
    return sum(x*13**i for i, x in enumerate(a))


def norm_table(f):
    """Index by a sum of two degree < d remainders in base 13 (no carry)."""
    d = len(f)-1
    check(f[-1] == 1 and degrees(f) == (d,))
    v = {}
    for a in product(range(P), repeat=d):
        b = ppow(a, (P**d-1)//(P-1), f)
        check(len(b) <= 1)
        v[a] = NEGLOG[b[0]] if b else 64
    tab = bytearray(13**d)
    for a in product(range(13), repeat=d):
        tab[pack(a)] = v[tuple(t % P for t in a)]
    return tab


def code(a):
    return tuple(pack(mod(a, f)) for f in FAC)


def all_monic():
    """Compute degree 0..8 of the affine Euler product by resultants."""
    tabs = list(map(norm_table, FAC))
    values = [O]
    low = [code(a) for a in product(range(P), repeat=4)]
    t0, t1, t2, t3, t4, t5 = tabs
    for m in range(1, 9):
        hist = [0]*512
        if m <= 4:
            for a in product(range(P), repeat=m):
                hist[sum(t[i] for t, i in zip(tabs, code(a+(1,))))] += 1
        else:
            for a in product(range(P), repeat=m-4):
                a0, a1, a2, a3, a4, a5 = code((0,)*4+a+(1,))
                for b0, b1, b2, b3, b4, b5 in low:
                    v = (t0[a0+b0] + t1[a1+b1] + t2[a2+b2] +
                         t3[a3+b3] + t4[a4+b4] + t5[a5+b5])
                    hist[v] += 1
        check(sum(hist) == P**m)
        shift = m*NEGLOG[LC]
        # A zero norm adds a sentinel 64, larger than six times five.
        values.append(zsum(scale(MU[(i+shift) % 6], c)
                           for i, c in enumerate(hist[:64])))
    return values


def make_poly():
    delta = discriminant(CUBIC)
    check(delta == pmany([LC], *FAC) and len(delta) == 19)
    check(degrees(delta) == tuple(len(f)-1 for f in FAC))
    aff = all_monic()
    inf = MU[NEGLOG[LC]]
    a = [O]
    for x in aff[1:]:
        a.append(plus(x, times(inf, a[-1])))
    print("Delta", delta)
    print("Affine coefficients", aff)
    print("Projective coefficients through 8", a)
    # Weight one for det(1-T*Frob) before multiplication by alpha.
    top = divide(scale(a[8], P**8), bar(a[8]))
    for i in range(7, -1, -1):
        a.append(divide(times(top, bar(a[i])), (P**i, 0)))
    check(len(a) == 17 and norm(a[-1]) == P**16)
    alpha = (1, 3)
    g = [times(t, power(alpha, i)) for i, t in enumerate(a)]
    check(norm(g[-1]) == P**32)
    print("Degree 16, det(1-T*Frob) on label 1", g)
    return g

def prime_disc(cubic, p):
    a, b, c, d = cubic
    r = []
    for fs in ((b, b, c, c), ([-4], a, c, c, c),
               ([-4], b, b, b, d), ([-27], a, a, d, d),
               ([18], a, b, c, d)):
        t = [1]
        for f in fs:
            t = pmul(t, f, p)
        r = padd(r, t, p)
    return r


def resultant(f, g, p):
    """Product of g over the roots of monic f, including multiplicity."""
    m = len(f)-1
    if m == 0:
        return 1
    r = mod(g, f, p)
    if not r:
        return 0
    a = r[-1]
    inv = pow(a, -1, p)
    b = [(x*inv) % p for x in r]
    return ((-1)**(m*(len(b)-1))*pow(a, m, p)*resultant(b, f, p)) % p


def twist13(cubic):
    p = 13
    delta = prime_disc(cubic, p)
    check(len(delta) == 19 and all(d == 0 for d in delta[1::2]))
    d = delta[::2]
    check(d[0] and len(gcd(d, trim([i*d[i] for i in range(1, 10)], p), p)) == 1)
    nlog = {pow(2, j, p): -j % 6 for j in range(p-1)}
    sign = {pow(2, j, p): (-1)**j for j in range(p-1)}
    psi = lambda v: MU[nlog[v]] if v else Z
    alpha = scale(zsum(psi(pow(v*(v-1) % p, 4, p)) for v in range(p)), -1)
    check(norm(alpha) == p)
    g, h = [O], [O]
    inf = psi(d[-1])
    for m in range(1, 5):
        va = vb = Z
        for a in product(range(p), repeat=m):
            s = psi(resultant(a+(1,), d, p))
            va = plus(va, s)
            vb = plus(vb, scale(s, sign.get((-1)**m*a[0] % p, 0)))
        g.append(va)
        h.append(plus(vb, times(inf, h[-1])))
    for a in [g, h]:
        top = divide(scale(a[4], p**4), bar(a[4]))
        for i in range(3, -1, -1):
            a.append(divide(times(top, bar(a[i])), (p**i, 0)))
        for i in range(1, 9):
            a[i] = times(a[i], power(alpha, i))
        check(norm(a[8]) == p**16)
    return g, h

CUBIC13 = [[0, 2, 0, 1], [5, 0, 12, 0, 8], [0, 4, 0, 6, 0, 10],
           [5, 0, 0, 0, 6, 0, 6]]


def zpmul(f, g):
    r = [Z]*(len(f)+len(g)-1)
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            r[i+j] = plus(r[i+j], times(u, v))
    return r


def moddegs(g, p, w):
    check(all(p % d for d in range(2, p)))
    check((w*w+w+1) % p == 0)
    f = [(a+w*b) % p for a, b in g[::-1]]
    return degrees(f, p)


def evalue(x, u):
    check(x != Z and norm(u) in (7, 13))
    j = 0
    while norm(x) % norm(u) == 0:
        a, b = times(x, bar(u))
        if a % norm(u) or b % norm(u):
            break
        x = divide(x, u)
        j += 1
    return j


def direct(p, generator, c, m):
    """Direct sum over all base and ruling points, independent of resultants."""
    check(m in (1, 2))
    check(len({pow(generator, i, p) for i in range(p-1)}) == p-1)
    # F_p[u]/(u^2-generator) in base p. The prime field is the first p entries.
    q = p**m
    def times_q(a, b):
        a1, a0 = divmod(a, p)
        b1, b0 = divmod(b, p)
        return (a0*b0+generator*a1*b1) % p+p*((a0*b1+a1*b0) % p)
    mul = [[times_q(a, b) for b in range(q)] for a in range(q)]
    add = [[(a % p+b % p) % p + p*((a//p+b//p) % p)
            for b in range(q)] for a in range(q)]
    def ev(f, x):
        a = 0
        for v in f[::-1]:
            a = add[mul[a][x]][v]
        return a
    logs = {pow(generator, i, p): i for i in range(p-1)}
    hist = [0, 0, 0]
    for x in range(q+1):
        a, b, u, d = [f[-1] if x == q else ev(f, x) for f in c]
        for y in range(q+1):
            val = a if y == q else ev([d, u, b, a], y)
            if val:
                nrm = val if m == 1 else ((val % p)**2-generator*(val//p)**2) % p
                hist[logs[nrm] % 3] += 1
    tr = (hist[0]-hist[2], hist[1]-hist[2])
    pts = (q+1)**2 + tr[0]*2-tr[1]
    return tr, pts


def verify_direct(p, generator, c, g):
    for i in range(4):
        check(len(c[i]) == 4+i)
    tr = scale(g[1], -1)
    sq = plus(times(g[1], g[1]), scale(g[2], -2))
    for m, expect in enumerate([tr, sq], 1):
        observed, pts = direct(p, generator, c, m)
        check(observed == expect, "direct count disagreement")
        print("q", p**m, "label 1 trace", observed, "points", pts)


def main():
    f = make_poly()
    verify_direct(7, 3, CUBIC, f)
    g, h = twist13(CUBIC13)
    print("Delta13(t) as a polynomial in t^2", prime_disc(CUBIC13, 13)[::2])
    print("Degree 8 first", g)
    print("Degree 8 second", h)
    verify_direct(13, 2, CUBIC13, zpmul(g, h))
    for name, poly, l, w, want in [
            ("F7", f, 19, 7, (16,)), ("F7", f, 457, 133, (1, 15)),
            ("F13 g", g, 19, 7, (1, 7)), ("F13 g", g, 79, 23, (8,)),
            ("F13 h", h, 19, 7, (1, 1, 1, 5))]:
        ds = moddegs(poly, l, w)
        check(ds == want)
        print(name, "mod", (l, w), "degrees", ds)
    check(len(gcd([(a+7*b) % 19 for a, b in g[::-1]],
                  [(a+7*b) % 19 for a, b in h[::-1]], 19)) == 1)
    check(sum(pow(3, 8-i, 19)*(a+7*b) for i, (a, b) in enumerate(g)) % 19 == 0)
    for p, poly, pi in [(7, f, (1, 3)), (13, g, (4, 1))]:
        vals = [(evalue(poly[1], t), evalue(poly[-1], t)) for t in (pi, bar(pi))]
        check(min(v for v, _ in vals) == 0 and min(v for _, v in vals) > 0)
        if p == 7:
            check(vals[0][1] == 18 and vals[1][1] == 14)
        print(p, "valuations (trace,determinant)", vals)
    crt = [[(y+13*((y-x) % 7)) % 91 for x, y in zip(f, g)]
           for f, g in zip(CUBIC, CUBIC13)]
    for p, c in [(7, CUBIC), (13, CUBIC13)]:
        check([[a % p for a in f] for f in crt] == c)
    print("Scroll coefficients mod 91", crt)


if __name__ == "__main__":
    main()
