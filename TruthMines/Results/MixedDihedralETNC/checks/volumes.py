"""Integer enclosures for the two absolute volume quotients."""

from fractions import Fraction as Q
from math import isqrt

from certificate import C, N, ratios, csub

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


POLY = [-9, 0, -3, 0, 1] if C else [-4, -6, 9, 2, -6, 0, 1]
DEN = 10**65
RAD = 10**55
M = 10**32
DISCR = 3600 if C else 1458000
CENTER = ((0, 136165412871613052095888684444544484323471037299009407750259923017)
          if C else
          (106322776739360952739170550563910267272716489274792205975614815276,
           62558760862919778642781699746241995931308305435986848853121368215))


def check_root():
    def val(coeffs):
        return evaluate([(c, 0) for c in coeffs], CENTER, DEN)

    assert sum(x*x for x in CENTER)*RAD**2 < (2*RAD-1)**2*DEN**2
    assert CENTER[1]*RAD > DEN
    assert sum(map(abs, val(POLY)))*RAD < DEN**N
    assert max(map(abs, val([i*c for i, c in enumerate(POLY)][1:]))) > 2*DEN**(N-1)
    assert sum(abs(c)*3**j for j, c in enumerate(POLY)) < RAD


def center(z):
    def convert(a):
        w = [0]*N
        for j in range(N//2):
            w[j] += (3 if C else 2)*a[2*j]
            u = a[2*j+1]
            if C:
                w[j+2] += u
            else:
                w[j] += 2*u
                w[j+1] -= 3*u
                w[j+3] += u
        return w
    coeffs = list(zip(*map(convert, z)))
    v = evaluate(coeffs, CENTER, DEN)
    size = sum(abs(a)+abs(b) for a, b in coeffs)
    assert 80*size*DEN**(N-1)*10**40 < RAD*max(map(abs, v))
    return v


def rotation(a, b):
    """Approximate (a/b)/conj(a/b) from unscaled centers, error < 6/M."""
    x, y = mul(a, conj(b))
    m = x*x+y*y
    assert m > 0
    return (M*(x*x-y*y)//m, M*2*x*y//m)


def clausen(w):
    x, y = w
    gap = max(abs(M-x), abs(y))-6
    if gap < 10**12:
        # Rotation within 10^-18 of 1. Bound the initial terms by j*10^-18.
        assert 10**18*(abs(M-x)+abs(y)+6) < M
        return 0
    n = min(200000, 1+isqrt(400000*M//gap))
    # Tail <= min(1/n, 2/(gap/M)/(n+1)^2).
    assert n == 200000 or n*n*gap >= 400000*M
    a, b = M, 0
    s = 0
    for j in range(1, n+1):
        a, b = (a*x-b*y)//M, (a*y+b*x)//M
        s += b//(j*j)
    return s


def dilog():
    check_root()
    total = weight = 0
    for w, u, v in ratios():
        a, b, c = center(u), center(v), center(csub(u, v))
        total += w*sum(clausen(rotation(x, y)) for x, y in ((a, b), (b, c), (c, a)))
        weight += abs(w)
    assert weight == (876 if C else 3463)
    err = Q(3*weight, 2)*Q(51, 10**7)
    mid = Q(total, 2*M)
    return mid-err, mid+err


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


def power(x, p):
    def product(a, b):
        v = [0]*(2*N-1)
        for i, r in enumerate(a):
            if r:
                for j, s in enumerate(b):
                    v[i+j] += r*s
        for k in range(2*N-2, N-1, -1):
            if v[k]:
                for j, c in enumerate(POLY[:-1]):
                    v[k-N+j] -= v[k]*c
        return [r % p for r in v[:N]]

    y = [1]+[0]*(N-1)
    d = p
    while d:
        if d % 2:
            y = product(x, y)
        x = product(x, x)
        d //= 2
    return y


def residue_degrees(p):
    if C and p == 3:
        return [2]
    if not C and p == 2:
        return [2, 2]
    degs = []
    x = [0, 1]+[0]*(N-2)
    for j in range(1, N+1):
        x = power(x, p)
        a = x.copy()
        a[1] -= 1
        n = gcd_degree(POLY, a, p)
        u = n-sum(d for d in degs if j % d == 0)
        assert u >= 0 and u % j == 0
        degs.extend([j]*(u//j))
        if sum(degs) == N:
            break
    assert sum(degs) == N or p in (2, 3, 5)
    return degs


def zeta(bound):
    lo = hi = M
    for p in range(2, bound+1):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        for d in residue_degrees(p):
            u = p**(2*d)
            lo, hi = lo*u//(u-1), (hi*u+u-2)//(u-1)
    return Q(lo, M), Q(hi, M)*Q(bound+1, bound)**N


def pi_bounds():
    def atan(q):
        a = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(20))
        return a, a+Q(1, 41*q**41)

    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def volume():
    lo, hi = zeta(15000)
    pi0, pi1 = pi_bounds()
    root = isqrt(DISCR*M*M)
    c = Q(DISCR, 4**(N-1)*M)
    return c*root*lo/pi1**(2*N-2), c*(root+1)*hi/pi0**(2*N-2)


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
    assert 1439 < a <= b < 1441
    print("only possible integer: 1440")


if __name__ == "__main__":
    prove()
