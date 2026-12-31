"""Signed boundary, exact quadratic transfer and the order-16 residue test."""

from collections import Counter

from algebra import (CHAIN, LABELS, ONE, ZERO, T, cmul, column, csub,
                     minor, mul, neg, norm, sub)


POINTS = list(map(column, LABELS))
ELL = [0, 0, 8, 15, 2, 6, 1, 6, 14, 10, 2, 15, 0, 0, 0, 15,
       8, 1, 0, 0, 0, 1, 14, 6, 2, 10, 15, 10, 14, 1, 8]


def conjugate(x):
    return (x[0], neg(x[1]))


def negative(x):
    return (neg(x[0]), neg(x[1]))


def edge(j, k):
    a = minor(POINTS[j], POINTS[k])
    assert a != (ZERO, ZERO)
    return a


def faces():
    for w, i, j, k in CHAIN:
        a, b = edge(0, j), edge(i, k)
        c, d = edge(0, k), edge(i, j)
        e, f = negative(edge(0, i)), edge(j, k)
        assert csub(cmul(c, d), cmul(a, b)) == cmul(e, f)
        yield w, a, b, c, d, e, f


def boundary():
    # Independent variables for minors up to sign, and -1 at index -1.
    edges, terms, tors = {}, Counter(), Counter()

    def formal(x):
        label = max(x, negative(x))
        a = edges.setdefault(label, len(edges))
        return Counter({a: 1, -1: int(x != label)})

    def log_ratio(a, b, c, d):
        z = formal(a)
        z.update(formal(b))
        z.subtract(formal(c))
        z.subtract(formal(d))
        return z

    for w, a, b, c, d, e, f in faces():
        x, y = log_ratio(a, b, c, d), log_ratio(e, f, c, d)
        for i, r in x.items():
            for j, s in y.items():
                coeff = w*r*s
                if min(i, j) == -1:
                    # (-1) wedge (-1) is zero since i belongs to the field.
                    if max(i, j) != -1:
                        tors[max(i, j)] += coeff
                elif i == j:
                    tors[i] += coeff
                else:
                    terms[min(i, j), max(i, j)] += coeff*(1 if i < j else -1)
    assert not any(terms.values())
    assert all(x % 2 == 0 for x in tors.values())
    print(len(edges), "formal edge variables, free and sign boundaries zero")


def det(x, y):
    return sub(mul(x[0], y[1]), mul(x[1], y[0]))


def correction(a, b, g):
    """Expand H(r(a,b) wedge L(g) wedge P) in the base field."""
    if ZERO in (a[1], b[1], g[1]):
        return
    c = cmul(a, b)
    terms = [(-1, mul(det(a, g), det(b, g)), mul(det(c, g), g[1]))]
    if c[1] != ZERO:
        for u in (a, b):
            terms.append((1, mul(det(u, c), g[1]), mul(det(u, g), c[1])))
    for sign, x, y in terms:
        if x == ZERO or y == ZERO or x == y:
            continue
        yield sign, x, y


def transfer():
    for w, a, b, c, d, e, f in faces():
        cd = cmul(c, d)
        z = cmul(cmul(a, b), conjugate(cd))
        y = cmul(cmul(e, f), conjugate(cd))
        denominator = cmul(cd, conjugate(cd))
        assert csub(denominator, z) == y
        if z[1] == ZERO:
            assert denominator[1] == ZERO and z[0] not in (ZERO, denominator[0])
            yield 2*w, z[0], denominator[0]
        for m, x, t in [(-1, a, b), (1, c, d), (1, z, cd)]:
            for s, u, v in correction(x, t, y):
                yield w*m*s, u, v
        for m, x, t in [(-1, e, f), (1, c, d), (1, y, cd)]:
            for k, g in [(1, a), (1, b), (-1, c), (-1, d)]:
                for s, u, v in correction(x, t, g):
                    yield -k*w*m*s, u, v


def evaluate(u, x):
    return sum(a*x**j for j, a in enumerate(u))


def residue(u, v, q, x):
    """The value q denotes infinity. No cancellation is needed here."""
    assert u != ZERO and v != ZERO and (x**5-2*x**3-x*x+1) % q == 0
    a, b = evaluate(u, x) % q, evaluate(v, x) % q
    assert a or b
    return a*pow(b, -1, q) % q if b else q


def functional():
    q = 31
    assert len(ELL) == q and ELL[0] == ELL[1] == 0
    assert (6**2-6+1) % q == 0 and ELL[6] == 1
    for x in range(2, q):
        assert (ELL[x]+ELL[1-x]) % 16 == (ELL[x]+ELL[pow(x, -1, q)]) % 16 == 0
        both = all(pow(y, 15, q) == q-1 for y in (x, 1-x))
        assert ELL[x] % 2 == both
        for y in range(2, q):
            if x == y:
                continue
            v = (1-x)*pow(1-y, -1, q) % q
            u = y*pow(x, -1, q) % q
            assert (ELL[x]-ELL[y]+ELL[u]-ELL[u*v % q]+ELL[v]) % 16 == 0
    counts = Counter()
    m = 0
    for w, u, v in transfer():
        j = residue(u, v, 31, 15)
        counts[j] += w
        m += 1
    score = sum(x*counts[j] for j, x in enumerate(ELL))
    assert m == 1490 and score % 16 == 4
    print(m, "base-field terms, no indeterminate ratios at 31, residue", score % 16)
    print("weights from 0 to 30 then infinity", [counts[j] for j in range(q+1)])


def units():
    v = (1, 1, 0, -1, 0)
    assert abs(norm(T)) == abs(norm(v)) == 1
    x, y = (1, 2, 0, -1, 0), (-1, -2, -2, 1, 1)
    t2 = mul(T, T)
    assert mul(x, t2) == ONE and mul(sub(ONE, x), mul(T, v)) == neg(ONE)
    assert mul(y, t2) == neg(v) and mul(sub(ONE, y), t2) == mul(v, v)
    assert [evaluate(z, 15) % 31 for z in (x, y)] == [4, 13]
    assert (ELL[4]+ELL[13]) % 16 == 2
    # f changes sign in each interval. v=1+t-t^3 has the indicated sign
    # throughout, by bounding its linear and cubic terms separately.
    for left, right, sign in [(-130, -129, 1), (69, 70, 1), (154, 155, -1)]:
        def f(a):
            return a**5-2*a**3*100**2-a*a*100**3+100**5
        assert f(left)*f(right) < 0
        assert sign*(100**3+left*100**2-right**3) > 0
        assert sign*(100**3+right*100**2-left**3) > 0
    print("unit comparison residue 2, real signature rank 3")


if __name__ == "__main__":
    boundary()
    functional()
    units()
