"""Rational constants, sign and incidence checks on a noncommuting four-torus.
The fixture makes no force-zero assumption. No float in these tests."""

from fractions import Fraction as Q
from itertools import product, permutations, combinations
from random import Random
from starproof import require
from starwalk import mul, conj


def scalars():
    x = Q
    pi = x("3.14159")
    P = x("3.14160")
    m = x(".867")
    c = x("5.46")
    r = x("1.21")
    require(m * m > x(3, 4) and r * r > 4 * P * P / 27, "sine and log")
    require(2 * (1 + m) * 4 * P**2 / 27 < c, "cross term")
    theta = Q(1, 50)
    t = x("1.04")
    sh = t - t**3 / 24
    require(c * 9 * theta < sh and x("1.05") * sh > t and t < pi / 3, "low branch")
    require((x("1.05") * c) ** 2 * 12 < 400, "cube price")
    sigma = x(".000401")
    require((1 - sigma / 2) ** 2 < 1 - theta**2, "adjacent normalized vectors")
    require(x(".999") ** 2 < 1 - sigma and 12 * sigma / x("1.999") < x(".00241"), "cycle")
    h = 6 * x(".0018")
    require(3 * x(".00241") < h - h**3 / 24, "product projection")
    C = 24 * P**2 / 11
    require(C * (P / 3) ** 2 < x("4.87") ** 2, "log norm")
    require(9 / (96 * pi**2) < x(".098") ** 2 and x(".098") + x(1, 6) < x(".265"), "Sobolev")
    require(
        C * x(3, 4) * 6 < x("9.85") ** 2 and x(".098") * x("9.85") + x(3, 4) < x("1.72"), "fourth"
    )
    k = x(".0265")
    require(4 * theta**2 / 3 < k * k, "relative")
    require(400 * x("1.72") * k * k + 4 * x("4.87") * r * x(".265") * k < x(2, 3), "absorption")
    print("rational constants PASS")


J = range(4)
n = 3
U = list(product(range(n), repeat=4))
rng = Random(7643)
norm = 7


def direction():
    a = [1, 4, 4, 4]
    rng.shuffle(a)
    return tuple(v * rng.choice((-1, 1)) for v in a)


L = {(x, i): direction() for x in U for i in J}


def hop(x, i, h=1):
    return x[:i] + ((x[i] + h) % n,) + x[i + 1 :]


def act(a, v):
    return mul(mul(a, v), conj(a))


def add(*ys):
    return tuple(map(sum, zip(*ys)))


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(a, c):
    return tuple(y * c for y in a)


def q2(a):
    return sum(z * z for z in a)


def path(x, I):
    y = (1, 0, 0, 0)
    for i in I:
        y = mul(y, L[x, i])
        x = hop(x, i)
    return y


def pl(x, i, j):
    return mul(path(x, (i, j)), conj(path(x, (j, i))))


def cycles():
    count = 0
    for x in U:
        for i, j, k in combinations(J, 3):
            p = [
                path(x, w)
                for w in ((i, j, k), (j, i, k), (j, k, i), (k, j, i), (k, i, j), (i, k, j))
            ]
            A = [mul(a, conj(b)) for a, b in zip(p, p[1:] + p[:1])]
            B = [
                scale(pl(x, i, j), 49),
                act(L[x, j], pl(hop(x, j), i, k)),
                scale(pl(x, j, k), 49),
                act(L[x, k], pl(hop(x, k), j, i)),
                scale(pl(x, k, i), 49),
                act(L[x, i], pl(hop(x, i), k, j)),
            ]
            require(A == B, "six increments")
            v = (1, 0, 0, 0)
            for a in A:
                v = mul(v, a)
            require(v == (7**36, 0, 0, 0), "product")
            count += 1
    print(count, "oriented cube identities")


V = {}
for x in U:
    for i, j in combinations(J, 2):
        z = (0,) + tuple(rng.randrange(-20, 21) for _ in range(3))
        V[x, i, j] = z
        V[x, j, i] = scale(z, -1)


def delta(x, i, j, k):
    return diff(act(L[x, i], V[hop(x, i), j, k]), scale(V[x, j, k], 49))


def back(x, i, j):
    a = hop(x, i, -1)
    return diff(act(conj(L[a, i]), V[a, i, j]), scale(V[x, i, j], 49))


def hodge():
    E = d = c = R = 0
    used = set()
    for x in U:
        for j, k in combinations(J, 2):
            E += sum(q2(delta(x, i, j, k)) for i in J)
        for i, j, k in combinations(J, 3):
            d += q2(add(delta(x, i, j, k), delta(x, j, k, i), delta(x, k, i, j)))
        for j in J:
            c += q2(add(*(back(x, i, j) for i in J if i != j)))
        for i, j, k in permutations(J, 3):
            a = hop(x, j, -1)
            y = hop(a, i)
            p = mul(L[x, i], conj(L[y, j]))
            q = mul(conj(L[a, j]), L[a, i])
            w = mul(conj(q), p)
            require(scale(w, norm**2) == act(conj(L[a, i]), pl(a, j, i)), "orientation")
            w1 = mul(mul(conj(L[a, i]), L[a, j]), mul(L[x, i], conj(L[y, j])))
            require(w == w1, "hinge base")
            r = diff(act(p, V[y, j, k]), act(q, V[y, j, k]))
            R += sum(u * z for u, z in zip(V[x, i, k], r))
            used.add((y, j, frozenset(((i, -1), (k, 1)))))
    require(len(used) == 24 * len(U), "no duplicated hinge")
    require(E + R == d + c and R != 0, "covariant identity")
    print("lattice energies", E, R, d, c, "hinges", len(used))


if __name__ == "__main__":
    scalars()
    cycles()
    hodge()
