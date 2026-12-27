"""Finite checks of the chosen-prefix calculation. Standard library only."""
from fractions import Fraction as Q
from random import Random

rng = Random(261227)
pick = rng.randint


def masked(rows, lo, m):
    """Indices of the vectors that enlarge the image of the current prefix."""
    piv = {}
    for i, row in enumerate(rows):
        v = (row >> lo) & ((1 << m) - 1)
        while v:
            p = v.bit_length() - 1
            if p not in piv:
                piv[p] = v
                yield i
                break
            v ^= piv[p]


def test(n):
    blocks = first = regret = omitted = 0
    for _ in range(n):
        r = pick(2, 35)
        m = pick(1, r//2)
        k = r // m
        rows = [1 << i for i in range(r)]
        rng.shuffle(rows)
        for j in range(pick(0, 4*r)):
            i, l = rng.sample(range(r), 2)
            rows[i] ^= rows[l]
        assert len(list(masked(rows, 0, r))) == r
        y, p, f = pick(1, 15), pick(0, 12), pick(0, 14)
        b = y+p+f
        t = pick(1, 16)
        u = sorted(pick(0, b) for _ in range(r))
        v = [pick(0, 2*y) for _ in range(t)]
        xcap = [max(y+f-x, 0) for x in u]
        A = sum(xcap)
        B = sum(max(y+p-z, 0) for z in v)
        W = sum(max(y-x-z, 0) for x in u for z in v)
        E = sum(min(x,y) for x in u)
        L = sum(min(z,y) for z in v)
        D = sum(min(x,y)-min(x,Q(y,4)) for x in u)
        F = sum(min(z,y)-min(z,Q(y,4)) for z in v)
        omega = W-r*t*y + t*E + r*L
        assert 0 <= omega*y <= 4*(D*L+E*F)
        pay = [t*c-sum(max(c-f-z, 0) for z in v) for c in xcap]
        assert sum(pay) == t*A-W
        got = []
        cover = [0]*r
        for j in range(k):
            basis = list(masked(rows, j*m, m))
            assert len(basis) == m
            for i in basis:
                cover[i] += 1
            got.append(sum(pay[i] for i in basis))
            blocks += 1
        total = 0
        for i, c in enumerate(cover):
            total += c
            assert total + (r-k*m) >= i+1
        assert sum(got) >= t*A-W-(r-k*m)*t*b
        first += int(k*got[0] < t*A-W-(r-k*m)*t*b)
        regret += int(k*max(got) < t*A-W)
        omitted += int(W > r*t*y - t*E-r*L)
        # Check the improved correction against B's chord on each
        # occupied slope. No claim of dominance for a whole step.
        assert all(b*pay[i] >= (t*b-B)*xcap[i] for i in range(r))
    print(n, 'flags,', blocks, 'projections. Failure with first mask:', first,
          'without leftover:', regret, 'without overlap:', omitted)


def test_path(n):
    # Concave C with decreasing convex derivative, C(u)=u/(1+u)
    # and order zero. Exact check of the optimized and equal paths.
    def C(x):
        return x / (1+x)
    for _ in range(n):
        x = t = Q(0)
        cost = Q(0)
        for i in range(pick(1, 35)):
            dx = Q(pick(1, 20), pick(1, 20))
            dt = Q(pick(1, 20), pick(1, 20))
            cost += dx/dt*(C(t+dt)-C(t))+dt/dx*(C(x+dx)-C(x))
            x += dx
            t += dt
        assert cost-t/(1+x)**2 >= 2*C(x)-x/(1+x)**2
    print(n, 'piecewise-linear path checks')


if __name__ == '__main__':
    test(5000)
    test_path(2000)
