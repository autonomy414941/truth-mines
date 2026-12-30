"""Integer trace rigidity and spin-network diagnostics, no lattice sampling."""
from collections import Counter
from itertools import product
from math import exp, log, pi, sqrt
from cmath import exp as cexp
import numpy as np
import mpmath as mp


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def parity_classes():
    # Positive links on the side-two spatial three-torus are distinct.
    # Enumerate the complete loop space by a spanning tree, checking all
    # three center bits. This does not sum the integer SU(2) spins.
    parents = {x: (x & (x-1), (x & -x).bit_length()-1) for x in range(1, 8)}
    edges = [(x, j) for x in range(8) for j in range(3)]
    index = {e: k for k, e in enumerate(edges)}
    adj = [(x, x ^ (1 << j)) for x, j in edges]
    cut = [sum(1 << a for a, (x, k) in enumerate(edges)
               if j == k and x & (1 << j)) for j in range(3)]
    tree = set(parents.values())
    cycles = []
    for a, (x, y) in enumerate(adj):
        if edges[a] in tree:
            continue
        c = 1 << a
        for v in (x, y):
            while v:
                c ^= 1 << index[parents[v]]
                v = parents[v][0]
        cycles.append(c)
    stars = [sum(1 << i for i, e in enumerate(adj) if v in e) for v in range(8)]
    require(len(cycles) == 17 and
            all((c & s).bit_count() % 2 == 0 for c in cycles for s in stars))
    price = Counter()
    v = 0
    for i in range(1 << len(cycles)):
        if i:
            v ^= cycles[(i & -i).bit_length()-1]
        price[sum(((v & w).bit_count() % 2) << j for j, w in enumerate(cut))] += 1
    require(len(price) == 8 and set(price.values()) == {1 << 14})
    # At each six-valent vertex three internal parities are fixed.
    for p in product((0, 1), repeat=6):
        valid = []
        for a, b, c in product((0, 1), repeat=3):
            if all(k % 2 == 0 for k in
                   (p[0]+p[1]+a, a+p[2]+b, b+p[3]+c, c+p[4]+p[5])):
                valid.append((a, b, c))
        require(len(valid) == int(sum(p) % 2 == 0))
    print("spatial parity counts", sorted(price.items()))


def multiplicity(js):
    # Sequential Clebsch-Gordan recursion in twice spins.
    q = Counter({0: 1})
    for j in js:
        t = Counter()
        for k, n in q.items():
            for a in range(abs(j-k), j+k+1, 2):
                t[a] += n
        q = t
    return q[0]


def one_site():
    # Three self-loops, projected kinetic operator, b=2.4. This test has
    # six-valent fusion and a particularly simple exact triple sum.
    for j, k, l in product(range(7), repeat=3):
        count = sum(abs(a-b) <= c <= a+b
                    for a in range(j+1) for b in range(k+1) for c in range(l+1))
        require(multiplicity([j, k, l, l, j, k]) == count)
    v = 2.4
    for t in (.1, .02, .005, .001, .00025):
        # The scaling s_L solves t R log R=1. The extra constant 2/(b e)
        # inside the logarithm improves the speed of convergence.
        fac = 2/(v*exp(1))
        r = float(1/(t*mp.lambertw(fac/t)))
        n = int(25*r+200)
        js = np.arange(n+1)
        z = np.zeros(n+1)
        u = 0.
        for k in range(n+25, 0, -1):
            u = v/(2*(k+1)+v*u)
            if k <= n:
                z[k] = log(u)
        z = np.exp(t*np.cumsum(z))
        require(z[-1] < 1.e-11)
        f = [np.cumsum((z*(js % 2 == j))[::-1])[::-1] for j in (0, 1)]
        size = 1 << (2*n+1).bit_length()
        spec = [np.fft.rfft(h, size) for h in f]
        cv = {(a, b): np.fft.irfft(spec[a]*spec[b], size)[:n]
              for a, b in product(range(2), repeat=2)}
        if n <= 2000:
            for (a, b), h in cv.items():
                require(np.allclose(h, np.convolve(f[a], f[b])[:n],
                                    rtol=1.e-11, atol=1.e-10*h.max()))
        def lower_sum(a, b, c):
            # Last internal spin strictly above the sum of the other two.
            return np.dot(cv[a, b], np.cumsum(f[c][::-1])[::-1][1:])
        entries = []
        for p in ((0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)):
            total = np.prod([f[j].sum() for j in p])
            for i in range(3):
                total -= lower_sum(*(p[i:]+p[:i]))
            entries.append(total)
        a, b, c, d = entries
        q = (b+2*c+d)/(a+3*b+3*c+d)
        print("one-site kinetic t", t, "n", n, "q", round(float(q), 10),
              "32 times sector/R^6", tuple(round(float(x*32/r**6), 5) for x in entries))
        require(0 < q <= .5+2.e-13)
        if t < .0005:
            require(abs(q-.5) < .002 and max(entries)/min(entries) < 1.02)


def expansion():
    # Positive generator frequencies 1 and sqrt(2). Divide the Dirichlet
    # series exactly on a two-dimensional monoid with no accidental ties.
    e = {(1, 0): 1, (0, 1): 1, (2, 0): 1, (2, 2): 2}
    o = {(1, 0): 1, (2, 2): 1}
    coeff = {}
    for total in range(22):
        for j in range(total+1):
            k = total-j
            coeff[j, k] = o.get((j, k), 0) - sum(
                m*coeff.get((j-h, k-l), 0) for (h, l), m in e.items())
    def ev(table, w):
        return sum(c*cexp(-(j+k*sqrt(2))*w) for (j, k), c in table.items())
    for z in [3+.1j, 4+1.e2j, 5+1.e4j]:
        require(abs(ev(o, z)/(1+ev(e, z))-ev(coeff, z)) < 2.e-12)
    require(sum(v != 0 for v in coeff.values()) > 150)
    # A rational projection preserving order on a finite support leads
    # to a polynomial whose outer coefficient forces a root in the disk.
    freqs = np.array([[1, 0], [2, 0], [0, 1], [-3, 3], [5, -2]])
    u = freqs @ np.array([1., sqrt(2.)])
    m = freqs @ np.array([12, 17])
    require(np.all(m > 0) and np.array_equal(np.argsort(m), np.argsort(u)))
    z = np.zeros(max(m)+1)
    z[0] = 1
    z[m] = 2*np.exp(-u*.01)*np.array([1, 1, -2, 3, -1])
    mn = min(abs(np.roots(z[::-1])))
    require(mn < 1)
    print("Dirichlet division, nonzero integers", sum(v != 0 for v in coeff.values()),
          "projected root modulus %.6f" % mn)


def foils():
    # Fixed two-level trace, arbitrarily far out in the open half-plane.
    # At widths strictly smaller than critical, each closed sector is safe.
    for k in (0, 10, 100, 10000):
        w = .0001+1j*pi*(2*k+1)
        q = cexp(-w)/(1+cexp(-w))
        require(abs(q) > 9999)
    for th in (.2, .7, 1., 1.45):
        for r in np.geomspace(.001, 1000., 160):
            w = r*cexp(1j*th)
            v = cexp(-w)
            bound = max(1., 1/(exp(pi/(2*np.tan(th)))-1))
            require(abs(v/(1+v)) <= bound+1.e-12)
    # q=x-x^2 positive, bounded and with unique vacuum, but Z^- has a zero.
    x = (1+1j)/2
    require(abs((1/(1-x)-2*x)) < 1.e-15 and abs(x-x**2-.5) < 1.e-15)
    for r in np.linspace(.001, .999, 100):
        require(0 < r*(1-r) <= .25)
    # Triple vacuum reproduces the bounded critical rational example.
    require(min(abs(np.roots([1, 2, 3]))) > 1)
    require(np.allclose(sorted(abs(np.roots([-1, -2, 3]))), [1., 3.]))
    for t in np.linspace(0, 2*pi, 2001):
        x = cexp(1j*t)
        require(abs((2*x+x*x)/(3+2*x+x*x)) <= sqrt(27/8)+1.e-12)
    # Faster than critical. Ordinary zeros enter at a real part tending
    # to infinity before even the one-loop cap, for fixed local data.
    mp.mp.dps = 70
    c = 11/(3*mp.pi**2)
    for ratio in (mp.mpf('.8'), mp.mpf('1.0'), mp.mpf('1.2')):
        for l in (28, 128, 2**20):
            n = l*l
            z = ratio*c*mp.atanh(mp.exp(1j*mp.pi/n))
            error = abs(1+mp.tanh(z/(ratio*c))**n)
            require(error < mp.mpf('1e-54'))
            require(abs(z.imag/(c*mp.pi/4)-ratio) < mp.mpf('1e-54'))
    print("two-level edge, degenerate vacuum, missing twist and faster-rate tests passed")


if __name__ == "__main__":
    parity_classes()
    one_site()
    expansion()
    foils()
