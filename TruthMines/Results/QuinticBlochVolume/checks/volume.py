"""Integer interval certificate of the absolute volume multiplier.

The only analytic inputs for the bounds are stated in volume.md.
No imported floating-point, period, zeta-value or number-field software.
"""

from fractions import Fraction as Q
from math import isqrt

from algebra import T, power, ratios, sub, csub

if not __debug__:
    raise RuntimeError("Checks require assertions")


# Gaussian integer arithmetic at a rational center for the nonreal root.
def mul(z, w):
    x, y = z
    u, v = w
    return x*u-y*v, x*v+y*u


def conj(z):
    return z[0], -z[1]


def evaluate(coeffs, t, den):
    """Return den^d times the value at t/den, d = list length minus one."""
    a, b = coeffs[-1]
    for i, (x, y) in enumerate(reversed(coeffs[:-1]), start=1):
        u, v = mul((a, b), t)
        a, b = u+x*den**i, v+y*den**i
    return a, b


real = "4700642375567326832667355171645502114366966529550995010250833233352861"
imag = "7037856244001203724933706758736744208569486213718838190972797494957634"
assert len(real) == len(imag) == 70
CENTER = -int(real), int(imag)
DEN = 10**70
RAD = 10**58  # reciprocal of disk radius
M = 10**32    # fixed-point scale
N = 20000     # terms of each Clausen series


def check_root():
    def at(v):
        return evaluate([(x, 0) for x in v], CENTER, DEN)

    assert sum(t*t for t in CENTER)*RAD**2 < (RAD-1)**2*DEN**2
    assert CENTER[1]*RAD > DEN
    assert sum(map(abs, at([1, 0, -1, -2, 0, 1])))*10*RAD < DEN**5
    assert max(map(abs, at([0, -2, -6, 0, 5]))) > 3*DEN**4
    # Remainder from second order on is at most 100/RAD^2.
    assert RAD+1000 < 30*RAD


def center(z):
    coeffs = list(zip(*z))
    a = evaluate(coeffs, CENTER, DEN)
    # Taylor bound on the unit disk, relative to the center value.
    size = sum(abs(x)+abs(y) for x, y in coeffs)
    assert 4*size*DEN**4*10**40 < RAD*max(map(abs, a))
    return a


def rotation(a, b):
    """Approximate (a/b)/conj(a/b) from unscaled centers, error < 6/M."""
    x, y = mul(a, conj(b))
    m = x*x+y*y
    assert m > 0
    return (M*(x*x-y*y)//m, M*2*x*y//m)


def clausen(w):
    x, y = w
    a, b = M, 0
    s = 0
    for j in range(1, N+1):
        a, b = (a*x-b*y)//M, (a*y+b*x)//M
        s += b//(j*j)
    return s


def dilog():
    check_root()
    total = weight = 0
    for w, u, v in ratios():
        # z=u/v, 1/(1-z)=v/(v-u), 1-1/z=(u-v)/u.
        # Opposite signs on v-u and u-v give the same rotation.
        a, b, c = center(u), center(v), center(csub(u, v))
        total += w*sum(clausen(rotation(x, y)) for x, y in ((a, b), (b, c), (c, a)))
        weight += abs(w)
    assert weight == 220
    assert 60*(N+1) < M
    # The j-th fixed-point power has error <=10*j/M, as proved
    # by induction. Also allow one unit of rounding for each term.
    err = Q(3*weight, 2)*(Q(1, N)+Q(N*(10*N+1), M))
    mid = Q(total, 2*M)
    return mid-err, mid+err


# Elementary polynomial arithmetic, at every rational prime in the truncation.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def gcd_degree(a, b, p):
    a, b = (trim([x % p for x in g]) for g in (a, b))
    while b:
        u = pow(b[-1], -1, p)
        while len(a) >= len(b):
            c = u*a[-1] % p
            for j in range(1, len(b)+1):
                a[-j] = (a[-j]-c*b[-j]) % p
            trim(a)
        a, b = b, a
    return len(a)-1


def residue_degrees(p):
    # Degree of gcd(f,X^(p^j)-X) uses every distinct factor once,
    # also at the two ramified primes.
    degs = []
    x = T
    for j in range(1, 6):
        x = power(x, p, p)
        n = gcd_degree([1, 0, -1, -2, 0, 1], sub(x, T), p)
        new = n-sum(d for d in degs if j % d == 0)
        assert new >= 0 and new % j == 0
        degs.extend([j]*(new//j))
        if sum(degs) == 5:
            break
    assert sum(degs) == (4 if p in (13, 347) else 5)
    return degs


def zeta(bound):
    lo = hi = M
    for p in range(2, bound+1):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        for d in residue_degrees(p):
            u = p**(2*d)
            lo, hi = lo*u//(u-1), (hi*u+u-2)//(u-1)
    return Q(lo, M), Q(hi, M)*Q(bound+1, bound)**5


def pi_bounds():
    def atan(q):
        a = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(20))
        return a, a+Q(1, 41*q**41)

    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def volume():
    lo, hi = zeta(12000)
    pi0, pi1 = pi_bounds()
    root = isqrt(4511*M*M)
    c = Q(31*4511, 256*M)
    return c*root*lo/pi1**8, c*(root+1)*hi/pi0**8


def print_interval(name, lo, hi):
    k = 10**6
    print(name, "inside", (lo*k//1, -(-hi*k//1)), "/ 10^6")


def prove():
    dl, dh = dilog()
    print_interval("D", dl, dh)
    vl, vh = volume()
    assert vl > 0 and dh < 0
    print_interval("V", vl, vh)
    a, b = -24*dh/vh, -24*dl/vl
    print_interval("-24 D/V", a, b)
    assert 287 < a <= b < 289
    print("only possible integer: 288")


if __name__ == "__main__":
    prove()
