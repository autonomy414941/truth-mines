"""Exact, independently assigned noncommuting link fixtures for all short path labels."""

from boxstar import *
from random import Random
from starproof import require

D = 7
random = Random(1955)


@cache
def numer(x):
    # 4^2+4^2+4^2+1^2=7^2
    r = [1, 4, 4, 4]
    random.shuffle(r)
    return tuple(t * random.choice((-1, 1)) for t in r)


def mul(a, b):
    r, i, j, k = a
    w, x, y, z = b
    return (
        r * w - i * x - j * y - k * z,
        r * x + w * i + j * z - k * y,
        r * y + w * j + k * x - i * z,
        r * z + w * k + i * y - j * x,
    )


def conj(q):
    return (q[0], -q[1], -q[2], -q[3])


def prod(path):
    q = (1, 0, 0, 0)
    for x, y in zip(path, path[1:]):
        require(sum(abs(i - j) for i, j in zip(x, y)) == 2, "hop")
        a = numer(tuple((i + j) // 2 for i, j in zip(x, y)))
        q = mul(q, a if x < y else conj(a))
    return q


@cache
def plaq(p, v):
    i, j = tau(p)
    a = move(v, i, 2 * (p[i] - v[i]))
    b = move(v, j, 2 * (p[j] - v[j]))
    require(center((v, move(a, j, 2 * (p[j] - v[j])))) == p, "corner")
    return prod((v, a, move(a, j, 2 * (p[j] - v[j])), b, v))


def vs(p):
    a, b = tau(p)
    return set(dt.square(p, a, b, 1, 1))


@cache
def faceform(q):
    if q[0] == "one":
        return (1, 0)
    if q[0] == "s":
        return plaq(q[1], min(vs(q[1])))[0], 4
    if q[0] == "b":
        _, p, r = q
        x, y = sorted(vs(p) & vs(r))
        i = dt.axis(x, y)
        a, b = (plaq(u, x) if tau(u)[0] == i else conj(plaq(u, x)) for u in (p, r))
        return sum(m * n for m, n in zip(a, b)), 8
    if q[0] == "f":
        _, x, p, r, h = q
        a, b = plaq(p, x), plaq(r, x)
        return mul(a, b if h == 1 else conj(b))[0], 8
    if q[0] == "d":
        a, b, c = q[1:]
        (v,) = vs(a) & vs(b) & vs(c)
        i, j, k = sorted(set(tau(a) + tau(b) + tau(c)))
        u, w, z = sorted((a, b, c), key=tau)
        return mul(mul(plaq(u, v), plaq(z, v)), conj(plaq(w, v)))[0], 12

    # independently recover a closed walk, including orientation,
    # from its cyclic list of unoriented edge midpoints
    def ends(e):
        return set(lower(e))

    p = q[1]
    X = [next(iter(ends(e) & ends(f))) for e, f in zip(p[-1:] + p[:-1], p)]
    return prod(tuple(X + [X[0]]))[0], len(p)


def checkfamily(T, stats):
    U = list(map(prod, T))
    for i, t in enumerate(T):
        for j, r in enumerate(T[: i + 1]):
            a = sum(u * v for u, v in zip(U[i], U[j]))
            b = dt.labels(dt.join(t, r))
            h, d = faceform(b)
            require(a * D**d == h * D ** (len(t) + len(r) - 2), (t, r, b, a, h, d))
            stats[b[0]] += 1


class Audit(Program):
    def __init__(self):
        super().__init__()
        self.stats = Counter()

    def gram(self, T):
        checkfamily(T, self.stats)
        return super().gram(T)


def run():
    p = Audit().setup(125, 140, 4)
    # A noncentral, exact constant stationary configuration.
    # Unit links are v/sqrt(3) for the four purely imaginary v below.
    T = [(0, i, j, i * j) for i in (-1, 1) for j in (-1, 1)]
    for u in T:
        terms = [mul(mul(u, w), mul(conj(u), conj(w))) for v in T if v != u for w in (v, conj(v))]
        require(
            all(q[0] == -7 for q in terms) and tuple(map(sum, zip(*terms))) == (-42, 0, 0, 0),
            "stationary",
        )
    print("counts", dict(sorted(p.stats.items())), "stationary", terms[0])


if __name__ == "__main__":
    run()
