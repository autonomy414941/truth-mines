"""Finite checks for the shifted grids and the reflection/Holder argument."""
from fractions import Fraction as Q
from random import Random


def check(a, where):
    if not a:
        raise ArithmeticError(where)


def shifted():
    rng = Random(9)
    for K in range(0, 65):
        L = 32*2**K
        s = 16*2**K//3
        for j in range(K+1):
            m = 2**j
            d = 16*m
            check(min(s % d, (-s) % d) > 3*m, 'shift clearance')
            for x in range(16):
                # Elementary support box in one coordinate. There is a valid
                # grid whose boundary does not touch it.
                good = [o for o in (0, s) if m < (m*x-o) % d < d-2*m]
                check(len(good) > 0, 'must have a covering grid')
                for o in good:
                    a = (m*x-o) % d
                    coord = [o+i*d+(a if i % 2 == 0 else d-a) for i in range(6)]
                    check(len({b % m for b in coord}) <= 2, 'image offsets')
            anchor = rng.randrange(L)
            grid = (anchor-s)//d
            x = (s+grid*d) % L
            parent = (anchor-s)//(2*d)
            y = (s+parent*(2*d)) % L
            check((x-y) % L in (0, d), 'nesting')
    print('dyadic covers through 64 levels, all relative face offsets checked')


def mul(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in (0, 1))
                       for j in (0, 1)) for i in (0, 1))


def tr(a):
    return a[0][0]+a[1][1]


def trans(a):
    return tuple(zip(*a))


def power(a, k):
    b = ((1, 0), (0, 1))
    for _ in range(k):
        b = mul(b, a)
    return b


def ring():
    # Arbitrary nonnegative cell insertions in an exactly summable reflection
    # positive model. Compare to disseminating each test on its own grid.
    T = ((6, 2), (2, 3))
    L = 32
    Z = tr(power(T, L))
    rng = Random(85)
    tight = Q(0)
    for _ in range(150):
        def split(n):
            if n <= 2 or (n <= 8 and rng.random() < .5):
                return [n]
            return split(n//2)+split(n//2)
        sizes = split(L)
        whole = ((1, 0), (0, 1))
        spread = Q(1)
        for n in sizes:
            # Positive asymmetric matrix-valued integrals over each cell.
            b = tuple(tuple(rng.randint(1, 6)*x for x in row) for row in power(T, n))
            whole = mul(whole, b)
            paired = mul(b, trans(b))
            spread *= Q(tr(power(paired, L//(2*n))), Z)**n
        ratio = Q(tr(whole), Z)**L/spread
        check(ratio <= 1, 'mixed-scale reflection estimate')
        tight = max(tight, ratio)
    print('150 exact ring examples, maximum ratio', float(tight)**(1/L))
    # Counting one observation twice on the same underlying random input
    # has no justification. For a fair spin it would predict 1/2 <= 1/4.
    p = Q(1, 2)
    check(p > p*p, 'overlap counterexample')


def disjoint():
    rng = Random(108)
    L = 2**14
    s = L//6
    for _ in range(50):
        cells = []
        points = []
        for _ in range(120):
            m = 2**rng.randrange(10)
            d = 16*m
            x = rng.randrange(L//m)*m
            start = (s + ((x-s)//d)*d) % L
            cells.append((start, d, x))
            points.append(start)
        cells.sort(key=lambda t: -t[1])
        colors = []
        for x, n, _ in cells:
            used = next((bucket for bucket in colors if all((x-y) % L >= b for y, b, _ in bucket)), None)
            if used is None:
                used = []
                colors.append(used)
            used.append((x, n, _))
        D = max(sum((p-x) % L < n for x, n, _ in cells) for p in points)
        check(D == len(colors), 'optimal coloring of nested dyadic cells')
    print('bounded overlap colors match maximum multiplicity')


if __name__ == '__main__':
    shifted()
    ring()
    disjoint()
