"""Local and integral tests for odd hypersurfaces and wild quintics.

Uses only the elementary cyclic character utilities in TameCheck.py.
No stored output is read. Dimensions are ordinary cohomological dimensions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

from TameCheck import (brute_profile, chain_support, character_model, check,
                       divisors, order, phi, possible, profile, ramanujan, residue)


def odd_model(d, m, u):
    # 0: full loop; m: full chain; 1: Fermat plus even loop;
    # otherwise even chain of length u and odd loop of length m-u.
    a, v = d-1, m-u
    D = (a**m-a)//d
    check(m % 2 and m >= 5 and a >= 2, d, m)
    if u == 0:
        N = D+1
        weights = [(((-a)**i-1)//d) % N for i in range(m)]
        keep = divisors(N)[1:]
        terms = [(i, (i+1) % m) for i in range(m)]
    elif u == m:
        N = a**(m-1)
        weights = [pow(-a, i, N) for i in range(m)]
        keep = [h for h in divisors(N) if chain_support(a, m, h)]
        terms = [(i, min(i+1, m-1)) for i in range(m)]
    else:
        check(u == 1 or (u % 2 == 0 and 1 < u < m))
        R = a**(u-1)
        P = (a**v-(-1)**v)//d
        N = d*R*P
        check(gcd(R, P) == 1)
        A = pow(P, -1, R) if R > 1 else 0
        B = (A*P-1)//R
        check(A*P-B*R == 1)
        weights = [A*P*(-a)**i % N for i in range(u)]
        weights.extend(B*R*(-a)**j % N for j in range(v))
        keep = []
        for h in divisors(N):
            e = N//h
            h1, h2 = d*R//gcd(e, d*R), d*P//gcd(e, d*P)
            if h2 > 1 and chain_support(a, u, h1):
                keep.append(h)
        terms = [(i, min(i+1, u-1)) for i in range(u)]
        terms.extend((u+j, u+(j+1) % v) for j in range(v))
    check(gcd(N, *(w-weights[0] for w in weights)) == 1, weights)
    check(min(keep) > 2 and sum(phi(h) for h in keep) == D, keep, D)
    mon = [a*weights[i]+weights[j] for i, j in terms]
    c = mon[0] % N
    check(all((max(mon)-z) % N == 0 for z in mon), (m, d, u, mon))
    # Independent primitive traces at each divisor type, with the
    # polynomial multiplier included even if weights are projective.
    for j in divisors(N):
        mult = Counter(j*w % N for w in weights)
        total = -d-sum((-a)**r-1 for w, r in mult.items() if (d*w-j*c) % N == 0)
        check(total == d*sum(ramanujan(h, j) for h in keep),
              ("trace", d, m, u, j))
    return N, keep


def bits(mask):
    out = []
    while mask:
        v = mask & -mask
        out.append(2*(v.bit_length()-1))
        mask -= v
    return out


def odd_intersection(d, n, indices, show=False):
    m = n+2
    D = ((d-1)**m-(d-1))//d
    inter = (1 << (D//2+1))-1
    log = []
    for u in indices:
        N, keep = odd_model(d, m, u)
        b = residue(N)
        orbits = profile(N, keep, b)
        if N < 100000:
            ref = Counter()
            for s, z, t in orbits:
                ref[s, z] += t
            check(brute_profile(N, keep, b) == sorted(ref.items()), (d, n, u))
        inter &= possible([(s, 0, t) for s, z, t in orbits])
        name = "L" if u == 0 else "C" if u == m else "CL"+str(u)
        log.append(f"{name}@{b}/{N}:{inter.bit_count()}")
        if inter.bit_count() == 2:
            break
    values = bits(inter)
    if show:
        print("tame d,n,D", d, n, D, *log, "remain", values)
    return values


def wild():
    # Translation corrections, fractional substitutions, and splitting.
    for i in [1, 2]:
        c = Q(i-1, 3)
        a, delta = Q(i, 3), Q(1, 4)
        gap = a-delta
        corr = [2-gap, 1-2*gap, 2-3*gap]
        check(min(corr) > 0 and 3*(i == 1)+5*c+4*a == Q(13, 3), corr)
        print("wild block", i, "normalized correction valuations", *map(str, corr))
    check((Q(5, 16)*780).denominator != 1 and 4*Q(5, 16) == 1+Q(1, 4))
    u = [Q(t, 39) for t in (29, 14, 35)]
    check([4*x+y+b for x, y, b in zip(u, u[1:]+u[:1], (1, 2, 0))] == [Q(13, 3)]*3)
    check(all((x-Q(s, 13)-Q(2, 3)).denominator == 1
              for x, s in zip(u, (1, -4, 3))))
    check(5*Q(13, 15) == 1+5*Q(10, 15) == Q(13, 3))
    # All nonzero characters of one or two translation groups.
    for r in [1, 2]:
        nonzero = set(product(range(4), repeat=r))-{(0,)*r}
        count = 0
        while nonzero:
            a = min(nonzero)
            orbit = {tuple((x-1+j*(i+1)) % 3+1 if x else 0
                           for i, x in enumerate(a)) for j in range(3)}
            check(len(orbit) == 3 and orbit <= nonzero)
            nonzero -= orbit
            count += 1
        print("translation characters on", r, "blocks:", count, "orbits of 3")
    check(order(2, 13) == 12 and order(2, 5) == 4)
    for m, F, expect in [(5, 12, [0, 4, 200, 204]),
                         (7, 12, [0, 140, 1036, 2240, 3136, 3276])]:
        values = odd_intersection(5, m-2, [0, m], True)
        check(values == expect, values)
        D = (4**m-4)//5
        survivors = [t for t in values if t % 3 in [0, F % 3]]
        check(survivors == [0, D], survivors)
        print("after wild m", m, "remain", survivors)
    D = 820
    inter = (1 << (D//2))-1
    for kind, u in [("C", 6), ("LL", 1), ("CL", 3), ("CL", 5)]:
        N, keep = character_model(4, 6, kind, u)
        inter &= possible(profile(N, keep, residue(N)))
    values = bits(inter)
    check(values == [0, 560, 800], values)
    survivors = [t for t in values if t % 3 in [0, 4 % 3]]
    check(survivors == [0], survivors)
    print("m 6 proper signed even dimensions", values, "after wild", survivors)


def plane():
    # Direct point counts on the residual plane curve and the binomial.
    # Search for a primitive polynomial separately for each field.
    counts = []
    for e in range(1, 13):
        q = 1 << e
        for f in range(q+1, 2*q, 2):
            z, v = 1, []
            while True:
                v.append(z)
                z <<= 1
                if z & q:
                    z ^= f
                if z == 1:
                    break
            if len(v) == q-1:
                break
        check(len(v) == q-1)
        # C(1,y,z)=y+y^4*z+z^4; add the two points on x=0.
        # The (y,z)=(0,0) case gives one. Otherwise both are nonzero.
        total = 3
        for i, y in enumerate(v):
            total += sum(y ^ v[(4*i+j) % (q-1)] == v[4*j % (q-1)]
                         for j in range(q-1))
        counts.append(total)
        check(total == q+1+(768 if e == 12 else 0), (e, total))
        check(sum(v[5*j % (q-1)] == 1 for j in range(q-1)) ==
              (5 if e % 4 == 0 else 1))
    print("plane counts over 2^1 through 2^12", counts)


def matchings(left):
    if not left:
        yield ()
        return
    for i in range(1, len(left)):
        for rest in matchings(left[1:i]+left[i+1:]):
            yield ((left[0], left[i]),)+rest


def colors(m):
    a = []
    for i, (_, t) in enumerate(m):
        a.append(1+max((a[j] for j in range(i) if m[j][1] > t), default=0))
    word = [0]*(2*len(m))
    for (s, t), c in zip(m, a):
        word[s], word[t] = c, -c
    return word


def integral():
    for g, t in [(1, 5), (2, 4), (3, 4), (2, 5)]:
        allm = list(matchings(tuple(range(2*t))))
        basis = [x for x in allm if max(colors(x)) <= g]
        for m in basis:
            w = colors(m)
            for z in basis:
                if all(w[i] == -w[j] for i, j in z):
                    check(z >= m, (z, m))
            check(all(w[i] > 0 and w[j] == -w[i] for i, j in m))
        print("symplectic g,t", g, t, "unit minor", len(basis), "of", len(allm))
    # Integral of the top Chern class on Gr(2,5).
    coef = [1]
    for i in range(6):
        poly = [0]*(len(coef)+1)
        for j, x in enumerate(coef):
            poly[j] += (5-i)*x
            poly[j+1] += i*x
        coef = poly
    check(coef[3]-coef[4] == 2875 == 125*23, coef)
    print("line degree", coef[3]-coef[4], "5-part", 125)


def table():
    pairs = {3: [3, 5, 9, 11, 15, 17, 21, 23], 4: [3, 5, 7, 9, 11, 15],
             5: [9], 6: [3, 5, 9], 8: [3, 5, 7],
             **{d: [3, 5] for d in [9, 10, 11, 12, 13, 14, 17, 18]},
             **{d: [5] for d in [15, 16, 19]},
             **{d: [3] for d in [20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 33]}}
    tested = 0
    for d in sorted(pairs):
        for n in pairs[d]:
            m = n+2
            D = ((d-1)**m-(d-1))//d
            check(odd_intersection(d, n, [0, m, 1, 2], True) == [0, D], (d, n))
            tested += 1
    check(tested == 51)
    print("tame-only odd pairs verified", tested)
    # Remaining open for this local method. Multiple of 3 does not
    # exclude the list at degree five in dimension seven.
    fail = odd_intersection(5, 7, [0, 9, 1, 2, 4, 6, 8])
    check(12 in fail and len(fail) == 34)
    print("negative control d 5 n 7:", len(fail), "dimensions, including 12")


if __name__ == "__main__":
    wild()
    plane()
    integral()
    table()
