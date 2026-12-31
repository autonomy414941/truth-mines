"""Rational checks of angular integration, matching and error powers (stdlib)."""
from fractions import Fraction as Q


def density_in_s(s):
    top = (1 + 2*s)*(1-s)**2
    bot = max(Q(), (1 - 2*s)*(1+s)**2)
    return Q(240, 27)*(top-bot)


def local_integral(fn, lo, hi, degree):
    """Exact polynomial integral by rational Lagrange interpolation."""
    xs = [lo+(hi-lo)*Q(i, degree) for i in range(degree+1)]
    val = Q()
    for x in xs:
        coeff = [fn(x)]
        for y in xs:
            if x == y:
                continue
            coeff = [(a-y*b)/(x-y) for a, b in
                     zip([Q()]+coeff, coeff+[Q()])]
        val += sum(c*(hi**j-lo**j)/j for j, c in enumerate(coeff, 1))
    return val


def low(s):
    return Q(4, 3)*(5*s**3-3*s)/(1-s*s)**2


def high(s):
    return (10*s+8)/(3*(1+s)**2)


half, one = Q(1, 2), Q(1)
for lo, hi in ((Q(), half), (half, one)):
    for i in range(1, 24):
        # Clearing denominators leaves polynomial identities of degree < 23.
        s = lo+(hi-lo)*Q(i, 24)
        w = Q(2, 3)*(1-s*s)
        d = density_in_s(s)
        q = d/(15*w*w)
        r = q*2*s/(1-s*s)
        if s < half:
            assert q == Q(16, 3)*s**3/(1-s*s)**2
            num = 5*s**3-3*s
            der = Q(4, 3)*((15*s*s-3)*(1-s*s)+4*s*num)/(1-s*s)**3
            assert der + 4/(1-s*s) == r
        else:
            assert q == Q(4, 3)*(1+2*s)/(1+s)**2
            der = (10*(1+s)-2*(10*s+8))/(3*(1+s)**3)
            assert der + 2/(1-s*s) == r
assert sum(local_integral(lambda s: Q(4, 3)*s*density_in_s(s), lo, hi, 4)
           for lo, hi in ((Q(), half), (half, one))) == 1
assert low(Q()) == 0
assert low(half) - high(half) == -4
assert high(one) == Q(3, 2)
# Log endpoint factors including log w. Add -psi(3) symbolically.
angle_log = (1+half)/(1-half) * Q(2, 3)*(1+one)**2
assert angle_log == 8
assert low(half) - high(half) + high(one) - (1+half) == -4
assert angle_log/16 == half  # the other metric
print("sphere density normalized, both primitives, J0 factor = gamma - 4 + log 8")

# Strip pi factors, cancelling like powers first.
assert 16 * Q(1, 2) * Q(1, 8) == 1  # central, A*=pi^4/(2 pi)^(9/2)
assert Q(1, 4)*2**3 == 2           # regular factor 2/pi^2 after removing V
assert 2 * Q(1, 4)**2 == Q(1, 8)   # 2theta squared then squared
assert 16 * 2 * Q(1, 8) == 4       # sum over poles times area(S^3) / pi^2
for periods in [(4, 4, 4, 2), (7, 11, 17, 5), (13, 13, 13, 13)]:
    p = max(periods)
    V = 1
    for a in periods:
        V *= a
    for i in range(4):
        assert Q(V, periods[i]**2) == Q(V//periods[i], periods[i])
    aspect = Q(V, p**4)
    assert (p**4 * aspect) == V  # cancels 4 log p
    # For varying positive radii the artificial central cut cancels exactly.
    for rho in (Q(1, 97), Q(1, 64), Q(3, 79)):
        assert rho**4 / V * (p/rho)**4 == 1/aspect
        # A missed factor 2 in the Weyl quotient leaves residual cut dependence.
        assert rho**4 / V * (p/rho)**8 != 1/aspect
print("orbit and residue factors, cut cancellation, missed-Weyl countercheck")

rho, R, good, lower = Q(1, 16), Q(1, 5), Q(1, 4), Q(1, 3)
assert good > R
assert min(R-2*rho, R-rho, lower-rho, 1-4*rho) > rho
assert 1-2*lower-2*rho > 0
assert 2*lower > half
# A t-to-infinity sequence showing why 1/p is too big for any fixed
# negative power of B: B=exp(exp(t)), log p=t^2/3 up to O(1).
# exp(t) > t^3/6, hence B^epsilon/p diverges for t> 3/epsilon.
for n in range(2, 400):
    eps, t = Q(1, n), 3*n
    assert eps*t**3/6 - Q(t*t, 3) == Q(t*t, 6)
print("tube powers verified, continuum substitution alone cannot give a power rate")
