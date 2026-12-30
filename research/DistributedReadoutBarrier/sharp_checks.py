"""Exact checks for one-qubit probes and a Dicke-state input pin.

The small examples use all Hamming sectors of the specified large code.
Square roots of rationals in the rank-one Schur test are enclosed by
outward rational intervals. Larger sizes use explicit analytic bounds.
"""

from fractions import Fraction as F
from math import comb, isqrt, prod


def parameters(d):
    m = d**3
    a = d**8
    n = 2*a+d*m
    t = isqrt(d-1)+1
    return m, a, n, t


def root_bounds(z):
    # All square roots used in the determinant ratios are nonnegative.
    assert z >= 0
    den = 2**112
    k = isqrt((den*den*z.numerator)//z.denominator)
    assert k*k <= den*den*z < (k+1)**2
    return F(k, den), F(k+1, den)


def check_code(d):
    m, a, n, _ = parameters(d)
    p = [F(comb(m, j), 2**m) for j in range(m+1)] + [F(0)]
    assert sum(p[::2]) == sum(p[1::2]) == F(1, 2)
    # Compression of every local matrix unit of size < d. The entry
    # is zero for unequal local weights. For equal weights it depends
    # only on the local count of ones and zeros.
    def falling(v, k):
        return prod(v-i for i in range(k))
    for k in range(d):
        for u in range(k+1):
            assert not sum((-1)**j*p[j]*falling(a+j*d, u)*falling(n-a-j*d, k-u)
                           for j in range(m+1))
    defect = 2*sum((p[j]-p[j+1])**2 / (p[j]+p[j+1]) for j in range(0, m+1, 2))
    assert defect == F(2, m+1) <= F(4, m+1)
    dist = 2-4*sum(root_bounds(p[j]*p[j+1])[0] for j in range(0, m+1, 2))
    assert 0 <= dist <= defect


def base(n, d, t, offset, e):
    # Energy shifted in units of the common walk. Missing layers are deleted.
    first, last = max(0, -offset), min(d, n-offset)
    a = []
    b2 = []
    for k in range(first, last+1):
        u = offset+k
        assert 0 <= u <= n
        diag = (u if k else 0) + (n-u if k < d else 0)
        a.append(F(diag, 2*n) + (F(2, t) if k in (0, d) else 0) - e)
        if k < last:
            b2.append(F((n-u)*(u+1), 4*n*n))
    return a, b2


def minors(a, b2):
    v = [F(1), a[0]]
    for x, y in zip(a[1:], b2, strict=True):
        v.append(x*v[-1]-y*v[-2])
    return v


def rank_test(d, no, e):
    """True iff every selected symmetric eigenvalue is strictly above e."""
    m, a, n, t = parameters(d)
    p = [F(comb(m, j), 2**m) for j in range(m+1)] + [F(0)]
    lo = hi = F(0)
    for j in range(0, m+1, 2):
        diag, b2 = base(n, d, t, a+j*d, e)
        vals = minors(diag, b2)
        if min(vals) <= 0:
            return False
        left = minors(diag[1:], b2[1:])[-1]
        right = vals[-2]
        neutral = (p[j]*left+p[j+1]*right)/vals[-1]
        l, u = root_bounds(p[j]*p[j+1]*prod(b2)/vals[-1]**2)
        lo += neutral + (-2*u if no else 2*l)
        hi += neutral + (-2*l if no else 2*u)
    assert lo <= hi
    if hi*2 < t:
        return True
    assert lo*2 >= t, "increase the square-root precision"
    return False


def all_sectors(d):
    m, a, n, t = parameters(d)
    den = 2**24
    def energy(i):
        return F(i*(t+2), den*t)
    selected = []
    for no in (False, True):
        low, high = 0, den
        assert rank_test(d, no, energy(low))
        while high-low > 1:
            mid = (low+high)//2
            if rank_test(d, no, energy(mid)):
                low = mid
            else:
                high = mid
        assert not rank_test(d, no, energy(high))
        selected.append((low, high))
    # Check every base sector once at the larger of the two lower
    # bounds. These also control all nonsymmetric states by Cauchy.
    threshold = energy(max(z[0] for z in selected))
    for offset in range(-d, n+1):
        diag, b2 = base(n, d, t, offset, threshold)
        assert min(minors(diag, b2)) > 0
    assert selected[0][1] < selected[1][0]
    print(f"d={d}  N={n}  {den} times YES and NO energies in {selected} (left open)")


def estimates(d):
    m, a, n, t = parameters(d)
    w = F(t, t+2)
    h = F(1, n)
    r = F(4, m+1)
    e = F(1, d**4)
    assert F(n-2*a, 2*n) + d*h <= e
    assert d*h <= F(1, t) and 4*h <= F(1, t*t)
    # 103993/33102 < pi < 104348/33215, checked below.
    lo = F(103993, 33102)/(2*(d+t))
    g = lo**2 - lo**4/3
    lower = min(g-2*e-r/t, g-h/2, F(1, 2*t**3))
    upper = 2*e+2*r/(t*(d+1))
    diff = d*d*w*(lower-upper)
    cap = d*d*w*(F(104348, 33215)/(2*d))**2
    assert 0 < diff < cap
    scale = 10**6
    print(f"d={d:8}   {int(scale*diff)}/{scale} < d^2 gap < {(scale*cap)//1+1}/{scale}")


def check_pi():
    # Alternating series and Machin's identity.
    def atan(n, terms):
        return sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(terms))
    assert F(103993, 33102) < 16*atan(5, 10)-4*atan(239, 5)
    assert 16*atan(5, 11)-4*atan(239, 4) < F(104348, 33215)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_pi()
    for d in range(2, 10):
        check_code(d)
    for d in (2, 3):
        all_sectors(d)
    for d in (8, 16, 64, 100, 400, 10**4, 10**6, 10**8):
        estimates(d)


if __name__ == "__main__":
    main()
