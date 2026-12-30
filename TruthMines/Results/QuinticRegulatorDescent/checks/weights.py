"""Elementary divisors of the all-weight evaluation map and mixed tests."""

from itertools import product
from math import factorial


def valuation(n):
    assert n != 0
    e = 0
    while n % 3 == 0:
        n //= 3
        e += 1
    return e


def smith(a, rows):
    # Smith valuations strictly below a over Z/(3^a).
    m = 3**a
    mat = [[x % m for x in r] for r in rows]
    vs = []
    while mat and mat[0]:
        v, i, j = min(((valuation(x), i, j)
                       for i, r in enumerate(mat) for j, x in enumerate(r) if x),
                      default=(a, 0, 0))
        if v == a:
            break
        vs.append(v)
        mat[0], mat[i] = mat[i], mat[0]
        for row in mat:
            row[0], row[j] = row[j], row[0]
        b = 3**v
        inv = pow(mat[0][0]//b, -1, m)
        pivot = [x*inv % m for x in mat[0]]
        assert pivot[0] == b
        mat = [[(x-(r[0]//b)*y) % m for x, y in zip(r[1:], pivot[1:])]
               for r in mat[1:]]
    return vs


def ds(a):
    return [e for j in range(a) if (e := j+valuation(factorial(j))) < a]


def moment(a, x):
    return [pow(x, j, 3**a) for j in range(a)]


def check_smith():
    for a in range(1, 31):
        assert smith(a, [moment(a, 3*j) for j in range(a+1)]) == ds(a)
        assert smith(a, [moment(a, 16**j-1) for j in range(1, a+2)]) == ds(a)
        if a <= 8:
            all_rows = [moment(a, 3*j) for j in range(3**(a-1))]
            assert smith(a, all_rows) == ds(a)
        if a <= 10:
            c = sum(a-v for v in ds(a))
            print("a =", a, "d_j < a:", ds(a), "C(a) =", c,
                  "degree exponent =", 16*c)
    assert [sum(a-v for v in ds(a)) for a in range(1, 5)] == [1, 3, 6, 9]


def order(a, triples):
    # One parity. The columns are coefficients of two degree < a polynomials.
    rows = []
    for n, (x, y), s in triples:
        assert s <= a
        q = 4**(n-n % 2)-1
        r = [3**(a-s)*u for u in moment(a, q)]
        rows.append([x*u for u in r]+[y*u for u in r])
    return sum(a-v for v in smith(a, rows))


def mixed():
    a = 5
    for n in (2, 3, 7, 8, 11):
        one = [(n, (1, 0), a), (n, (0, 1), a)]
        assert order(a, one) == 2*a
        for m in range(n+2, n+44, 2):
            b = min(a, 1+valuation(m-n))
            for s in range(1, a+1):
                extra = order(a, one+[(m, (2, 1), s)])-2*a
                assert extra == max(0, s-b)
    # One new independent direction and one close weight.
    assert order(4, [(3, (1, 0), 4), (9, (0, 1), 3),
                     (9, (1, 1), 3)]) == 8
    # Check a mixed kernel also by direct enumeration at precision 2.
    for triples in [
        [(2, (1, 1), 2), (4, (1, 1), 2), (6, (2, 1), 1)],
        [(3, (2, 0), 2), (9, (1, 0), 2), (11, (1, -1), 2)],
    ]:
        im = set()
        for a0, a1, b0, b1 in product(range(9), repeat=4):
            w = []
            for n, (u, v), s in triples:
                x = 4**(n-n % 2)-1
                w.append((u*(a0+a1*x)+v*(b0+b1*x)) % 3**s)
            im.add(tuple(w))
        assert len(im) == 3**order(2, triples)
    print("mixed directions and overlapping requirements checked")


def tower():
    for n in range(2, 106):
        e = valuation(2**(n-1)-1)
        assert e == (1+valuation(n-1) if n % 2 else 0)
        for b in range(1, 6):
            assert min(b, e) == max(
                [0]+[s for s in range(1, b+1) if (n-1) % (2*3**(s-1)) == 0])
    # Upper bounds by the Z_3-rank of the translation quotient are
    # attained asymptotically for distinct exceptional weights.
    for ns in [(2,), (2, 4), (2, 8, 20), (3, 5, 7, 21)]:
        constraints = [(n, (1, 0)) for n in ns]+[(ns[-1], (0, 1))]
        r = len(constraints)
        values = [order(a, [(n, v, a) for n, v in constraints]) for a in range(1, 17)]
        assert values[-1]-values[-2] == r
        assert all(y-x <= r for x, y in zip(values, values[1:]))
    print("radical valuations and Lie tower slopes checked")


if __name__ == "__main__":
    check_smith()
    mixed()
    tower()
