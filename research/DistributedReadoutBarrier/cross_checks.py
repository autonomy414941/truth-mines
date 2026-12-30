"""Exact checks for separate localization. All matrix entries in Q(sqrt(2))."""
from fractions import Fraction as F
from itertools import product


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def add(a, b, sign=1):
    return [[x+sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(c, a):
    return [[c*x for x in r] for r in a]


def kron(a, b):
    return [[x*y for x in r for y in s] for r in a for s in b]


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def parity(n):
    # Check every computational column, including the sign of the X orbit.
    mask = (1 << n)-1
    z = [(-1)**j.bit_count() for j in range(1 << n)]
    assert z[0] == 1 and z[mask] == -1 and sum(z) == 0
    for j in range(1 << n):
        assert z[j ^ mask] + z[j] == 0
        assert (j ^ mask) ^ mask == j and (j ^ mask) != j
    for sign in (1, -1):
        v = {0: 1, mask: sign}
        assert all(v[j ^ mask] == sign*v[j] for j in v)


def overlapping(m):
    # Each pure layer consists of one signal check and m-1 common
    # one-site spectator checks |1><1|. A constant offset is optional.
    # The spectators have a simultaneous zero vector and commute with
    # the signal, so their exact elimination preserves the minima.
    i = eye(2)
    z, x = [[1, 0], [0, -1]], [[0, 1], [1, 0]]
    p = [scale(F(1, 2), add(i, z, s)) for s in (-1, 1)]
    q = [scale(F(1, 2), add(i, x, s)) for s in (-1, 1)]
    for a in p + q:
        assert mm(a, a) == a
    t = F(1, 4*m)
    a = [scale(2*t, p[1-b]) for b in (0, 1)]
    b = [scale(2*t, q[1-c]) for c in (0, 1)]
    delta = 2*t*t
    for g, f in product(a, b):
        h = add(g, f)
        centered = add(h, scale(2*t, i), -1)
        assert mm(centered, centered) == scale(2*t*t, i)
        assert centered[0][0]+centered[1][1] == 0
        comm = add(mm(g, f), mm(f, g), -1)
        assert mm(comm, comm) == scale(-delta**2, i)
    lifted = scale(0, eye(4))
    for j in range(2):
        lifted = add(lifted, add(kron(p[j], a[j]), kron(q[j], b[j])))
    assert mm(lifted, [[1], [0], [0], [1]]) == [[0]]*4
    # The NO gap is (2-sqrt(2))*t. Bound it by t, then by
    # 2*sqrt(delta/sqrt(2)), squaring only nonnegative quantities.
    assert 1 < 2 < 2**2 and 2*t**4 <= 16*delta**2
    assert delta <= F(1, 8*m)


if __name__ == "__main__":
    for n in range(1, 18, 2):
        parity(n)
    for m in [*range(1, 33), 100, 1000, 10**6]:
        overlapping(m)
    print("All columns for 9 odd weights through 17, all four mixed signs for 35 sizes")
