"""Verify the finite data in the proof for the entire 389a1 tower.

Pure integer/rational arithmetic. The companion C++ program streams fresh
Manin-symbol distributions. Even the top mask at n=2 uses integral data
at smaller denominators. See README.md for the projection argument.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import subprocess
import sys

N = 389
PRIMES = (251, 751, 641)
ORDERS = (25, 25, 5)
BASE = Path(__file__).resolve().parent


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def on_curve(P, q):
    if P is None:
        return True
    x, y = P
    return (y*y+y-x**3-x*x+2*x) % q == 0


def add(P, Q, q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    z, w = Q
    if z == x and (w+y+1) % q == 0:
        return None
    if x != z:
        t = (w-y)*pow(z-x, -1, q) % q
    else:
        t = (3*x*x+2*x-2)*pow(2*y+1, -1, q) % q
    k = (t*t-1-x-z) % q
    R = k, (t*(x-k)-y-1) % q
    require(on_curve(R, q), "addition left curve")
    return R


def mul(P, n, q):
    if n == 0:
        return None
    R = mul(P, n//2, q)
    return add(P if n % 2 else None, add(R, R, q), q)


@lru_cache(None)
def trace(q):
    require(prime(q) and q != N, "bad trace input")
    return q - sum(on_curve((x, y), q) for x in range(q) for y in range(q))


def coefficient(n):
    if n == 1:
        return 1
    q = next(d for d in range(2, n+1) if n % d == 0)
    return (trace(q)*coefficient(n//q)
            - (q*coefficient(n//(q*q)) if n % (q*q) == 0 else 0))


def curve_checks():
    b2, b4, b6, b8 = 4, -4, 1, -3
    c4, c6 = b2*b2-24*b4, -b2**3+36*b2*b4-216*b6
    disc = -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    require(prime(N) and disc == N and c4 == 112 and pow(-c6, (N-1)//2, N) == 1,
            "minimal curve data")
    require(tuple(map(trace, (3, 5, 101)+PRIMES)) == (-2, -3, -4, 22, -38, 7),
            "trace mismatch")
    require(all((x*x-trace(3)*x+3) % 5 for x in range(5)), "Frobenius at 3")
    P, Q = (0, 0), (1, 0)
    require(all(y*y+y == x**3+x*x-2*x for x, y in (P, Q)), "points")
    for q, target in ((41, ((14, 34), (14, 6))), (61, (None, (51, 21)))):
        m = q+1-trace(q)
        require(m % 5 == 0 and m % 25 != 0, "5-part of reduction")
        pair = mul(P, m//5, q), mul(Q, m//5, q)
        require(pair == target, "point reductions")

    # pi > 3.14, sqrt(389) < 19.73, exp(t) > 1+t+t^2/2+t^3/6
    h, t = Fraction(73, 100), Fraction(628, 1973)
    require(Fraction(1973, 100)**2 > N and 1+t+t*t/2+t**3/6 > 1/h, "Mellin cutoff")
    a = [0]+[coefficient(i) for i in range(1, 29)]
    bern = [sum((j+1)*a[j+2]*h**j*Fraction(comb(k, j), comb(26, j))
                for j in range(k+1)) for k in range(27)]
    tail = 4/(1-h)**3-sum(2*i*(i-1)*h**(i-2) for i in range(2, 29))
    require(max(bern) == -2 and 0 < tail < Fraction(3, 2), "Bernstein bound")


def edge(c, d):
    c, d = c % N, d % N
    require(c or d, "invalid bottom row")
    return d*pow(c, -1, N) % N if c else N


def path(a, b):
    """Continued fraction edges on the positive-symbol path from infinity."""
    if not b:
        return []
    qs = [1, 0]
    while b:
        u = a//b
        qs.append(u*qs[-1]+qs[-2])
        a, b = b, a % b
    return [edge(c, d) for c, d in zip(qs[1:], qs[2:])]


def relations():
    for i in range(N+1):
        c, d = (1, i) if i < N else (0, 1)
        yield [(i, 1), (edge(c, -d), -1)]
        yield [(i, 1), (edge(d, c), 1)]
        yield [(i, 1), (edge(c, c+d), -1), (edge(c+d, d), -1)]
    for q in (2, 3, 5, 7):
        for i in range(N+1):
            A, B = ((0, 1), (1, i)) if i < N else ((1, 0), (0, 1))
            row = [(i, -trace(q))]
            for (a, b), sign in ((A, -1), (B, 1)):
                row.extend((k, sign) for k in path(q*a, b))
                for j in range(q):
                    row.extend((k, sign) for k in path(a+j*b, q*b))
            yield row


def check_symbol(f):
    require(len(f) == N+1 and min(f) >= -2 and max(f) <= 2, "symbol range")
    require(f[0] == f[N] == 0 and 1 in f, "normalization")
    q = 1009
    require(prime(q), "rank modulus")
    piv = {}
    rows = list(relations())
    for row in rows:
        require(sum(f[i]*t for i, t in row) == 0, "violated Manin or Hecke relation")
        v = {}
        for i, t in row:
            v[i] = v.get(i, 0)+t
        v = {i: x % q for i, x in v.items() if x % q}
        while v:
            i = min(v)
            if i not in piv:
                inv = pow(v[i], -1, q)
                piv[i] = {j: y*inv % q for j, y in v.items()}
                break
            c = v[i]
            for j, t in piv[i].items():
                x = (v.get(j, 0)-c*t) % q
                if x:
                    v[j] = x
                else:
                    v.pop(j, None)
    require(len(rows) == 2730 and len(piv) == 389, "rank certificate")
    # 2 is primitive mod 101. Obtain the first three coefficients for
    # the order-5 character in the generator-minus-one variable.
    units = [pow(2, i, 101) for i in range(100)]
    require(len(set(units)) == 100, "generator at 101")
    s = [sum(f[j] for j in path(a, 101)) for a in units]
    vals = [sum(x*comb(i % 5, k) for i, x in enumerate(s)) % 5 for k in range(3)]
    require(vals == [0, 0, 4], "auxiliary Fourier test at 101")
    print("Verified 2730 relations of rank 389, rank-two sign test and auxiliary order 2.")


def entries(output):
    D = {}
    for row in output.splitlines():
        n, mask, m, *coeff = map(int, row.split())
        require(0 <= n <= 2 and 0 <= mask <= 7 and (n, mask) not in D, "bad mask")
        expected = 5**(n+1) if n else 1
        expected *= prod(q for i, q in enumerate(PRIMES) if (mask >> i) & 1)
        widths = [w if (mask >> i) & 1 else 1 for i, w in enumerate(ORDERS)]
        widths.append(5**n)
        require(m == expected and len(coeff) == prod(widths), "conductor or array size")
        D[n, mask] = [coords+(v,) for coords, v in zip(product(*map(range, widths)), coeff) if v]
    require(set(D) == {(n, j) for n in range(3) for j in range(8)}-{(0, 0), (2, 7)},
            "wrong distribution list")
    return D


def valuation(poly):
    """v_(zeta_h-1), reducing exactly in Z[X]/Phi_h for h=5 or 25."""
    h = len(poly)
    require(h in (5, 25), "order")
    deg = 4*h//5
    a = poly.copy()
    for j in range(h-1, deg-1, -1):
        c = a.pop()
        for t in range(1, 5):
            a[j-t*h//5] -= c
    b = [sum(a[j]*comb(j, i) for j in range(i, deg)) for i in range(deg)]
    candidates = []
    for i, x in enumerate(b):
        if x:
            v = i
            while x % 5 == 0:
                v += deg
                x //= 5
            candidates.append(v)
    require(candidates, "zero twist")
    return min(candidates)


def transform(table, x, h):
    a, b, c, d = x
    r = [0]*h
    for i, j, k, t, z in table:
        r[(i*a + j*b + k*c + t*d) % h] += z
    return r


def support(a, b, c):
    return int(a != 0) + 2*(b != 0) + 4*(c != 0)


def orbits(n):
    """One tuple per primitive character orbit at cyclotomic level n."""
    r = 5**n
    seen = set()
    for x in product(*(range(w) for w in ORDERS), range(r)):
        a, b, c, d = x
        if (n and d % 5 == 0) or (n == 2 and d != 1):
            continue
        if x in seen or x == (0, 0, 0, 0):
            continue
        h = max(r, 25//gcd(a, b, 5*c, 25))
        orbit = {tuple(t*y % m for y, m in zip(x, ORDERS+(r,)))
                 for t in range(h) if t % 5}
        require(len(orbit) == 4*h//5 and not seen.intersection(orbit), "orbit coverage")
        seen.update(orbit)
        yield x, h
    total = 3125 * (4*r//5) if n else 3124
    require(len(seen) == total, "incomplete orbit partition")


def check_jets(D):
    # Coefficients used at every cyclotomic level n>=3.
    base = D[1, 0]
    a = [sum(z*comb(t, u) for _, _, _, t, z in base) % 5 for u in range(3)]
    b = [sum(x[i]*x[3]*x[4] for x in D[1, 1 << i]) % 5 for i in range(2)]
    c = [sum(x[i]*x[4] for x in D[1, 1 << i]) % 5 for i in range(2)]
    pair = D[0, 3]
    e = [sum(z*f(i, j) for i, j, _, _, z in pair) % 5
         for f in (lambda i, j: 1, lambda i, j: i, lambda i, j: j, lambda i, j: i*j)]
    require((a, b, c, e) == ([0, 0, 3], [1, 2], [0, 0], [0, 0, 0, 2]), "initial moments")
    print("Cyclotomic, mixed and pair coefficients modulo 5:", a[2], *b, e[3])


def indices(m, g, order, phi):
    table = {}
    for j in range(phi):
        a = pow(g, j, m)
        require(a not in table, "early cycle")
        table[a] = j % order
    require(pow(g, phi, m) == 1, "wrong order")
    return table


def logs():
    out = [indices(q, g, h, q-1) for q, g, h in zip(PRIMES, (6, 3, 3), ORDERS)]
    a, b, c = out
    require((a[751 % 251], b[251]) == (10, 15), "cross indices")
    require((a[641 % 251], b[641], c[251], c[751 % 641]) == (13, 17, 3, 1),
            "indices at third prime")
    require(all((q-1) % m == 0 and (q-1) % (5*m) != 0
                for q, m in zip(PRIMES, (125, 125, 5))), "cyclotomic depths")
    return out + [indices(125, 2, 25, 100)]


def projected_evaluator(D, L):
    """At level 2 all orbit representatives have d=1, h=25."""
    @lru_cache(None)
    def lower(a, b, c):
        return transform(D[2, support(a, b, c)], (a, b, 5*c, 1), 25)

    @lru_cache(None)
    def folded(a, b, c):
        # Lift the cyclotomic exponent in {0,...,4} without scaling it.
        return transform(D[1, 7], (a, b, 5*c, 1), 25)

    @lru_cache(None)
    def adjusted(a, b, c):
        v = lower(a, b, c)
        for i, q in enumerate(PRIMES):
            if (a, b, c)[i]:
                continue
            f = L[3][q % 125]
            for j, t in enumerate((a, b, 5*c)):
                if t:
                    f += t*L[j][q % PRIMES[j]]
            v = [trace(q)*y - v[(x+f) % 25] - v[(x-f) % 25] for x, y in enumerate(v)]
        return v

    def evaluate(a, b, c):
        if not (a and b and c):
            return valuation(lower(a, b, c))
        p = [0]*25
        for mask in range(8):
            y = (a if mask & 1 else 0, b if mask & 2 else 0, c if mask & 4 else 0)
            s = (-1)**(3-mask.bit_count())
            raw = folded(*y)
            norm = adjusted(*y) if mask < 7 else [0]*25
            for i in range(25):
                p[i] += s*(trace(5)*raw[i] - norm[i])
        v = valuation(p)
        require(v < gcd(a, 25)+gcd(b, 25)+5+4, "projection precision too low")
        return v

    return evaluate


def compute_orbits(D, L):
    evaluate = projected_evaluator(D, L)
    for n in range(3):
        for x, h in orbits(n):
            a, b, c, d = x
            if n == 2:
                require(d == 1 and h == 25, "level-two representatives")
                v = evaluate(a, b, c)
            else:
                factors = [s*h//m for s, m in zip(x, ORDERS+(5**n,))]
                v = valuation(transform(D[n, support(a, b, c)], factors, h))
            yield (n, a, b, c, d, h, v)


def high_order(n, a, b, c):
    """Formula for one orbit at cyclotomic level n >= 3, d=1."""
    total = 2 + 2*int(c != 0)
    for i in (a, b):
        if i:
            width = 5**(n-2)*gcd(i, 25)
            total += (width-1 if width < 50 else 50)
    return total


def compare(output, records, L):
    D = entries(output)
    check_jets(D)
    require(len(records) == 4031, "incomplete certificate")
    counts, sums = Counter(), Counter()
    for i, row in enumerate(compute_orbits(D, L)):
        require(row == records[i], "incorrect orbit in row "+str(i+1))
        n, _a, _b, _c, _d, _h, v = row
        counts[n] += 1
        sums[n] += v
    require(counts == {0: 181, 1: 725, 2: 3125}, "coverage")
    print("Verified 4031 character orbits with nonzero central twists.")
    for n in range(3, 6):
        sums[n] = sum(high_order(n, *x) for x in product(*(range(m) for m in ORDERS)))
    increments = [sums[i] for i in range(6)]
    require(increments == [880, 3530, 17498, 55250, 181250, 311250], "aggregate")
    lengths = [sum(increments[:n+1])-2*(n+5) for n in range(6)]
    require(lengths == [870, 4398, 21894, 77142, 258390, 569638], "length arithmetic")
    print("Orbit sums:", *increments)
    print("Relative lengths:", *lengths, "eventual step", increments[5]-2)


def main():
    require(len(sys.argv) in (2, 3), "expected distribution binary [negative control]")
    flag = sys.argv[2] if len(sys.argv) == 3 else ""
    require(flag in ("", "--bad-symbol", "--bad-orbit"), "unknown control")
    curve_checks()
    f = list(map(int, (BASE/"plus.txt").read_text().split()))
    if flag == "--bad-symbol":
        f[5] = 1
    check_symbol(f)
    records = [tuple(map(int, line.split()))
               for line in (BASE/"orbits.tsv").read_text().splitlines()]
    if flag == "--bad-orbit":
        records[-1] = records[-1][:-1]+(records[-1][-1]+1,)
    L = logs()
    proc = subprocess.run([sys.argv[1]], input=" ".join(map(str, f))+"\n",
                          text=True, stdout=subprocess.PIPE, check=True)
    compare(proc.stdout, records, L)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        print(f"Rejected: {exc}", file=sys.stderr)
        sys.exit(1)
