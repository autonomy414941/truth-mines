"""Independent check of the two-parameter classification, with the Python standard library alone.

For every class in results/two-parameter-certificates.jsonl this script recomputes, in exact rational
arithmetic and without the code that produced the file:

1. the vectors of the construction from its steps, checking that each stored vector times the stored divisor
   equals the unreduced vector (the meet of two lines, a point a + x b or a + y b on a line, or (x, y, 1));
2. every bracket, checking that it equals the stored constant times the stored product of factors, and that it
   vanishes identically exactly when the file says so;
3. the cuts of the x-axis: the real roots of the leading coefficients in y of the factors, of their
   resultants with their derivatives in y, of their pairwise resultants in y, and of the factors free of y,
   all isolated with Sturm sequences;
4. at one rational point of every strip between cuts, the real roots in y of every factor (Sturm sequences),
   hence the sectors, the sign of every factor on each sector, and the normalized chirotope of each sector;
5. for every stored segment, that no factor vanishes on it (a Sturm count of zero on [0, 1] and nonzero
   values at both ends), and the strip and sector of both ends.

If the certificate says "exchanged", steps 3 to 5 use the factors with x and y exchanged, so that the cuts are on
the other axis; the components of the complement of the curves are the same.  It then joins the sectors along the
segments and checks that all sectors with the same chirotope are joined.
Over a strip the roots of the factors are continuous and never meet, because the cuts contain every point where
a leading coefficient, discriminant or pairwise resultant vanishes; so every sector is connected and every
component of the complement of the curves contains a sector.  Hence every realization space of the class is
connected.  The script prints one line per class and exits with status 1 if any check fails.
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
FAILURES = []


def fail(message):
    FAILURES.append(message)
    print("FAIL", message)


# ---------- univariate polynomials over Q: lists of Fractions, lowest degree first ----------

def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pneg(a):
    return [-c for c in a]


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def pdivmod(a, b):
    a, b = trim(a), trim(b)
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 1)
    r = list(a)
    while len(r) >= len(b) and r:
        c = r[-1] / b[-1]
        k = len(r) - len(b)
        q[k] = c
        for i, y in enumerate(b):
            r[i + k] -= c * y
        r = trim(r)
    return trim(q), r


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, pdivmod(a, b)[1]
    return [c / a[-1] for c in a] if a else []


def pderiv(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def peval(p, x):
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


def sign(v):
    return (v > 0) - (v < 0)


def integer_multiple(p):
    """The primitive integer polynomial that is a positive multiple of the rational polynomial p."""
    p = trim(p)
    den = 1
    for c in p:
        if not isinstance(c, int):
            den = den * c.denominator // math.gcd(den, c.denominator)
    q = [c * den if isinstance(c, int) else int(c * den) for c in p]
    g = 0
    for c in q:
        g = math.gcd(g, c)
    return [c // g for c in q] if g > 1 else q


def integer_sign(q, x):
    """Sign at the rational x of the integer polynomial q, from the integer d^k q(n/d) for x = n/d with d > 0."""
    if not q:
        return 0
    x = Fraction(x)
    n, d = x.numerator, x.denominator
    v, power = q[-1], 1
    for c in reversed(q[:-1]):
        power *= d
        v = v * n + c * power
    return (v > 0) - (v < 0)


def remainder_multiple(a, b):
    """A positive multiple of the remainder of the integer polynomial a by the integer polynomial b, made primitive:
    after m pseudo-division steps the result is lc(b)^m times the remainder, negated if that factor is negative."""
    r, lead, steps = list(a), b[-1], 0
    while r and len(r) >= len(b):
        k = len(r) - len(b)
        c = r[-1]
        r = [v * lead for v in r]
        for i, y in enumerate(b):
            r[i + k] -= c * y
        r = trim(r)
        steps += 1
    if lead < 0 and steps % 2:
        r = [-v for v in r]
    g = 0
    for v in r:
        g = math.gcd(g, v)
    return [v // g for v in r] if g > 1 else r


def squarefree(p):
    g = pgcd(p, pderiv(p))
    return pdivmod(p, g)[0] if len(g) > 1 else trim(p)


class Sturm:
    """Sturm sequence of a polynomial of positive degree, each member replaced by a positive integer multiple, which
    has the same signs.  For a squarefree polynomial, count(a, b) is the number of real roots in (a, b].  For any
    polynomial and a, b that are not roots, it is the number of distinct real roots in (a, b) (Sturm's theorem in the
    form of Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry, Theorem 2.50)."""

    def __init__(self, p):
        self.p = trim(p)
        q = integer_multiple(self.p)
        chain = [q, pderiv(q)]
        while len(chain[-1]) > 1:
            r = remainder_multiple(chain[-2], chain[-1])
            if not r:
                break
            chain.append(pneg(r))
        self.chain = chain

    def variations(self, x):
        if x == "-inf":
            signs = [sign(q[-1]) * (-1) ** (len(q) - 1) for q in self.chain]
        elif x == "+inf":
            signs = [sign(q[-1]) for q in self.chain]
        else:
            signs = [integer_sign(q, x) for q in self.chain]
        signs = [s for s in signs if s]
        return sum(1 for s, t in zip(signs, signs[1:]) if s != t)

    def count(self, a, b):
        """Number of distinct real roots in (a, b]."""
        return self.variations(a) - self.variations(b)

    def isolate(self):
        """Roots as [lo, hi], each the only root in (lo, hi], increasing."""
        bound = 1 + max(abs(c / self.p[-1]) for c in self.p[:-1]) if len(self.p) > 1 else Fraction(1)
        out, stack = [], [(-bound, bound)]
        while stack:
            lo, hi = stack.pop()
            k = self.count(lo, hi)
            if k == 1:
                out.append([lo, hi])
            elif k > 1:
                mid = (lo + hi) / 2
                stack += [(lo, mid), (mid, hi)]
        return sorted(out)

    def refine(self, iv):
        lo, hi = iv
        if lo == hi:
            return iv
        mid = (lo + hi) / 2
        if integer_sign(self.chain[0], mid) == 0:
            return [mid, mid]
        return [lo, mid] if self.count(lo, mid) == 1 else [mid, hi]


def roots_of(polys):
    """Distinct real roots of nonzero squarefree polynomials that have no common root, increasing, as
    [lo, hi, index of the polynomial, its Sturm sequence], with disjoint intervals."""
    out = []
    for i, p in enumerate(polys):
        if len(p) < 2:
            continue
        s = Sturm(p)
        for iv in s.isolate():
            out.append([iv[0], iv[1], i, s])
    for _ in range(10000):
        out.sort(key=lambda r: (r[0], r[1]))
        clash = [(a, b) for a, b in zip(out, out[1:]) if not a[1] < b[0]]
        if not clash:
            return out
        for a, b in clash:
            if a[0] == a[1] == b[0] == b[1]:
                raise ValueError("two polynomials share a root")
            a[0], a[1] = a[3].refine([a[0], a[1]])
            b[0], b[1] = b[3].refine([b[0], b[1]])
    raise ValueError("roots not separated")


def coprime_base(polys):
    """Squarefree, pairwise coprime polynomials of positive degree whose roots are the roots of the input."""
    base = []
    for p in polys:
        stack = [squarefree(trim(p))]
        while stack:
            p = stack.pop()
            if len(p) < 2:
                continue
            for idx, q in enumerate(base):
                g = pgcd(p, q)
                if len(g) > 1:
                    base.pop(idx)
                    base += [r for r in (g, pdivmod(q, g)[0]) if len(r) > 1]
                    stack.append(pdivmod(p, g)[0])
                    break
            else:
                base.append(p)
    return base


# ---------- bivariate integer polynomials: dicts {(i, j): int} for x^i y^j ----------

def badd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def bneg(a):
    return {k: -v for k, v in a.items()}


def bmul(a, b):
    out = {}
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + u * v
    return {k: v for k, v in out.items() if v}


def bcross(u, v):
    return (badd(bmul(u[1], v[2]), bneg(bmul(u[2], v[1]))),
            badd(bmul(u[2], v[0]), bneg(bmul(u[0], v[2]))),
            badd(bmul(u[0], v[1]), bneg(bmul(u[1], v[0]))))


def bdet(u, v, w):
    c = bcross(v, w)
    return badd(badd(bmul(u[0], c[0]), bmul(u[1], c[1])), bmul(u[2], c[2]))


def bpow(a, e):
    out = {(0, 0): 1}
    for _ in range(e):
        out = bmul(out, a)
    return out


def ydeg(p):
    return max((j for _, j in p), default=0)


def in_y(p):
    """Coefficients in y (lowest first), each a univariate polynomial in x over Q."""
    out = [[] for _ in range(ydeg(p) + 1)]
    for (i, j), c in p.items():
        q = out[j]
        q += [Fraction(0)] * (i + 1 - len(q))
        q[i] += c
    return [trim(q) for q in out]


def at_x(p, a):
    return trim([peval(c, a) for c in in_y(p)])


def integer_at_x(p, x):
    """d^D p(n/d, y) for x = n/d with d > 0 and D the degree of p in x: a positive multiple of p(x, y), as an
    integer polynomial in y (lowest first)."""
    x = Fraction(x)
    n, d = x.numerator, x.denominator
    top = max((i for i, _ in p), default=0)
    out = [0] * (ydeg(p) + 1)
    for (i, j), c in p.items():
        out[j] += c * n ** i * d ** (top - i)
    return trim(out)


def integer_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def on_segment(p, P, Q):
    """D^T p(P + t (Q - P)), with D the least common denominator of the coordinates and T the total degree of p:
    a positive multiple of p(P + t (Q - P)), as an integer polynomial in t (lowest first)."""
    coords = [Fraction(c) for c in (P[0], P[1], Q[0], Q[1])]
    D = 1
    for c in coords:
        D = D * c.denominator // math.gcd(D, c.denominator)
    x0, y0, x1, y1 = (int(c * D) for c in coords)
    xt, yt = [x0, x1 - x0], [y0, y1 - y0]
    total = max(i + j for i, j in p)
    xp, yp = [[1]], [[1]]
    for _ in range(max(i for i, _ in p)):
        xp.append(integer_mul(xp[-1], xt))
    for _ in range(max(j for _, j in p)):
        yp.append(integer_mul(yp[-1], yt))
    out = [0] * (total + 1)
    for (i, j), c in p.items():
        scale = c * D ** (total - i - j)
        for k, v in enumerate(integer_mul(xp[i], yp[j])):
            out[k] += scale * v
    return trim(out)


def resultant_y(f, g):
    """Resultant in y of two polynomials of positive degree in y, as a polynomial in x (Bareiss on the Sylvester
    matrix over Q[x])."""
    a, b = in_y(f)[::-1], in_y(g)[::-1]
    m, n = len(a) - 1, len(b) - 1
    size = m + n
    M = []
    for r in range(n):
        M.append([[] for _ in range(r)] + a + [[] for _ in range(size - r - m - 1)])
    for r in range(m):
        M.append([[] for _ in range(r)] + b + [[] for _ in range(size - r - n - 1)])
    sgn, prev = 1, [Fraction(1)]
    for k in range(size - 1):
        if not M[k][k]:
            swap = next((i for i in range(k + 1, size) if M[i][k]), None)
            if swap is None:
                return []
            M[k], M[swap] = M[swap], M[k]
            sgn = -sgn
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                num = padd(pmul(M[i][j], M[k][k]), pneg(pmul(M[i][k], M[k][j])))
                q, r = pdivmod(num, prev)
                if r:
                    raise ValueError("Bareiss division is not exact")
                M[i][j] = q
            M[i][k] = []
        prev = M[k][k]
    return [sgn * c for c in M[size - 1][size - 1]]


def dy(p):
    return {(i, j - 1): c * j for (i, j), c in p.items() if j}


# ---------- the check ----------

FRAME = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def is_integer(c):
    return isinstance(c, int) and not isinstance(c, bool)


def poly(data):
    """A polynomial in x and y from a list of [[i, j], c] with nonnegative integer exponents and an integer
    coefficient, without zero terms; None if the data has another form or repeats a monomial."""
    if not isinstance(data, list):
        return None
    out = {}
    for term in data:
        if not (isinstance(term, list) and len(term) == 2 and isinstance(term[0], list) and len(term[0]) == 2
                and all(is_integer(e) and e >= 0 for e in term[0]) and is_integer(term[1])):
            return None
        e = tuple(term[0])
        if e in out:
            return None
        out[e] = term[1]
    return {e: c for e, c in out.items() if c}


def bracket_form(v, count):
    """Whether v is None (a zero bracket) or [c, [[i, e], ...]]: a nonzero integer c times factors i < count to
    positive integer powers e."""
    return v is None or (
        isinstance(v, list) and len(v) == 2 and is_integer(v[0]) and v[0] != 0 and isinstance(v[1], list)
        and all(isinstance(p, list) and len(p) == 2 and is_integer(p[0]) and 0 <= p[0] < count
                and is_integer(p[1]) and p[1] > 0 for p in v[1]))


def simple_between(lo, hi):
    """A short rational strictly between lo < hi."""
    d = 1
    while True:
        k = math.floor(lo * d) + 1
        if Fraction(k, d) < hi:
            return Fraction(k, d)
        d *= 2


def check(cert):
    steps = cert["steps"]
    X, Y, ONE = {(1, 0): 1}, {(0, 1): 1}, {(0, 0): 1}
    vecs = [tuple({(0, 0): c} if c else {} for c in f) for f in FRAME]
    if len(cert["vectors"]) != 4 + len(steps) or len(cert["divisors"]) != len(steps):
        fail("the certificate does not store one vector and one divisor per step")
        return
    stored = [tuple(poly(c) for c in v) for v in cert["vectors"]]
    if any(len(v) != 3 or None in v for v in stored) or any(poly(g) is None for g in cert["divisors"]):
        fail("a vector or a divisor is not made of integer polynomials")
        return
    if [tuple(v) for v in stored[:4]] != [tuple(v) for v in vecs]:
        fail("frame vectors differ")
        return
    used = 0
    for k, s in enumerate(steps):
        shape = {"line": 3, "plane": 1, "meet": 5}.get(s[0] if s else None)
        if (shape != len(s) or any(not isinstance(i, int) or not 0 <= i < len(vecs) for i in s[1:])
                or (s[0] != "plane" and s[1] == s[2]) or (s[0] == "meet" and s[3] == s[4])
                or used + {"line": 1, "plane": 2, "meet": 0}[s[0]] > 2):
            fail("step %d is not a construction step with at most two parameters in all" % k)
            return
        if s[0] == "line":
            t = [X, Y][used]
            w = tuple(badd(vecs[s[1]][i], bmul(t, vecs[s[2]][i])) for i in range(3))
            used += 1
        elif s[0] == "plane":
            w = (X, Y, ONE)
            used += 2
        else:
            w = bcross(bcross(vecs[s[1]], vecs[s[2]]), bcross(vecs[s[3]], vecs[s[4]]))
        v, g = stored[4 + k], poly(cert["divisors"][k])
        if not g or any(bmul(v[i], g) != w[i] for i in range(3)) or all(not c for c in v):
            fail("step %d: stored vector times divisor is not the construction" % k)
            return
        if any(all(not c for c in bcross(u, v)) for u in vecs):
            fail("step %d repeats a point" % k)
            return
        vecs.append(v)
    if used != 2 or len(stored) != len(vecs):
        fail("the construction does not have two parameters")
        return
    n = len(vecs)
    factors = [poly(f) for f in cert["factors"]]
    if any(f is None for f in factors):
        fail("a factor is not an integer polynomial")
        return
    structure = {tuple(t): v for t, v in cert["brackets"]}
    if not all(bracket_form(v, len(factors)) for v in structure.values()):
        fail("a bracket is not stored as a constant times positive powers of factors")
        return
    if len(structure) != len(cert["brackets"]) or set(structure) != set(itertools.combinations(range(n), 3)):
        fail("brackets do not list every triple once")
        return
    for t in itertools.combinations(range(n), 3):
        d = bdet(*(vecs[i] for i in t))
        v = structure[t]
        if v is None:
            if d:
                fail("bracket %s does not vanish" % (t,))
            continue
        prod = {(0, 0): v[0]}
        for i, e in v[1]:
            prod = bmul(prod, bpow(factors[i], e))
        if prod != d:
            fail("bracket %s is not the stored product" % (t,))
            return
    refs = [next(tuple(sorted((i, j, k))) for j, k in itertools.combinations(range(4), 2)
                 if structure[tuple(sorted((i, j, k)))] is not None) for i in range(4, n)]
    if cert.get("exchanged") not in (None, False, True):
        fail("the axes are neither kept nor exchanged")
        return
    if cert.get("exchanged"):
        factors = [{(e[1], e[0]): c for e, c in f.items()} for f in factors]

    # cuts of the x-axis
    curved = [f for f in factors if ydeg(f)]
    proj = []
    for f in factors:
        if not ydeg(f):
            proj.append(in_y(f)[0])
        else:
            proj.append(in_y(f)[-1])
            proj.append(resultant_y(f, dy(f)) if ydeg(f) >= 2 else [Fraction(1)])
    for f, g in itertools.combinations(curved, 2):
        proj.append(resultant_y(f, g))
    if any(not p for p in proj):
        fail("a factor is not squarefree or two factors share a component")
        return
    cuts = roots_of(coprime_base(proj))
    # one rational point in each strip
    samples = []
    if not cuts:
        samples = [Fraction(0)]
    else:
        samples.append(math.floor(cuts[0][0]) - 1)
        for a, b in zip(cuts, cuts[1:]):
            samples.append(simple_between(a[1], b[0]))
        samples.append(math.ceil(cuts[-1][1]) + 1)
    samples = [Fraction(s) for s in samples]

    def strip_of(x):
        for r in cuts:
            if integer_sign(r[3].chain[0], x) == 0:
                return None
            while r[0] < x <= r[1] or r[0] == x == r[1]:
                if r[0] == r[1]:
                    return None
                r[0], r[1] = r[3].refine([r[0], r[1]])
        return sum(1 for r in cuts if r[1] < x)

    def roots_at(x):
        polys = [at_x(f, x) for f in factors]
        roots = roots_of([p if ydeg(f) else [] for f, p in zip(factors, polys)])
        lead = [sign(peval(in_y(f)[-1], x)) for f in factors]
        return roots, lead

    def chirotope(signs):
        raw = {}
        for t, v in structure.items():
            if v is None:
                raw[t] = 0
            else:
                s = sign(v[0])
                for i, e in v[1]:
                    s *= signs[i] ** e
                raw[t] = s
        flip = [1] * 4 + [raw[r] for r in refs]
        return tuple(raw[t] * flip[t[0]] * flip[t[1]] * flip[t[2]] for t in sorted(raw))

    nodes = {}
    for s, a in enumerate(samples):
        roots, lead = roots_at(a)
        above = [sum(1 for r in roots if r[2] == i) for i in range(len(factors))]
        for k in range(len(roots) + 1):
            nodes[(s, k)] = chirotope([lead[i] * (-1) ** above[i] for i in range(len(factors))])
            if k < len(roots):
                above[roots[k][2]] -= 1
    parent = {u: u for u in nodes}

    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    def sector_of(P):
        s = strip_of(P[0])
        if s is None:
            return None
        k = 0
        for f in factors:
            p = integer_at_x(f, P[0])
            if integer_sign(p, P[1]) == 0:
                return None
            if len(p) >= 2:
                k += Sturm(p).count("-inf", P[1])
        return (s, k)

    for seg in cert["segments"]:
        P, Q = [tuple(Fraction(c) for c in pt) for pt in seg]
        u, v = sector_of(P), sector_of(Q)
        if u is None or v is None:
            fail("segment end on a cut or a curve")
            return
        for f in factors:
            h = on_segment(f, P, Q)
            if not h or h[0] == 0 or sum(h) == 0 or (len(h) >= 2 and Sturm(h).count(0, 1)):
                fail("segment %s meets a curve" % (seg,))
                return
        parent[find(u)] = find(v)
    groups = {}
    for u, chi in nodes.items():
        groups.setdefault(chi, set()).add(find(u))
    split = sum(1 for g in groups.values() if len(g) > 1)
    print("points %d, factors %d, strips %d, sectors %d, chirotopes %d: %s"
          % (n, len(factors), len(samples), len(nodes), len(groups), "connected" if not split else "NOT JOINED"))
    if split:
        fail("%d chirotopes have sectors that the segments do not join" % split)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "results", "two-parameter-certificates.jsonl")
    count = 0
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            check(json.loads(line))
            count += 1
    print("%d classes checked, %d failures" % (count, len(FAILURES)))
    sys.exit(1 if FAILURES or not count else 0)


if __name__ == "__main__":
    main()
