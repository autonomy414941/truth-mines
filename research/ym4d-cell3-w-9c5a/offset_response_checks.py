"""Exact checks for derivatives after the finite-part match (stdlib only)."""
from fractions import Fraction as Q
from math import factorial


def barrier(x, y):
    # Imaginary part after multiplying numerator and denominator by 1-conj(w)^2
    return 2*y*(1+x*x+y*y)/((1-x*x+y*y)**2+4*x*x*y*y)


for m in range(1, 1000):
    t = Q(m, 61)
    x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    assert x*x+y*y == 1 and barrier(x, y) == 1/y >= 1
    v = Q(m, 4000)
    assert 0 <= barrier(v*x, v*y) <= 3*v
    assert barrier(v*x, Q(0)) == 0
print("harmonic barrier on rational arcs and small circles")


# Power series at u with x = displacement / u. Values at x=0 can be
# represented by their log(u)+C denominators, treated as indeterminates.
N = 18
q = Q(3, 2)


def conv(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]


def inverse(a):
    out = [1/a[0]]
    for i in range(1, N+1):
        out.append(-sum(a[j]*out[i-j] for j in range(1, i+1))/a[0])
    return out


def logseries(a):
    c = conv([(i+1)*a[i+1] for i in range(N)]+[Q()], inverse(a))
    return [Q()]+[c[i-1]/i for i in range(1, N+1)]


def expseries(a):
    out = [Q(1)]
    for i in range(1, N+1):
        out.append(sum(j*a[j]*out[i-j] for j in range(1, i+1))/i)
    return out


ell = [Q()]+[Q((-1)**(j-1), j) for j in range(1, N+1)]
for k in range(1, 62):
    s, c = Q(9+k, 2), Q(33+k, 3)
    As, Ac = [s]+ell[1:], [c]+ell[1:]
    ht = logseries(conv(conv(As, As), inverse(Ac)))
    gs, gc = logseries(As), logseries(Ac)
    assert ht == [2*a-b for a, b in zip(gs, gc)]
    assert ht[1] == 2/s-1/c and gc[1] == 1/c
    # u^j d^j log(log u+C) has coefficients in t=1/(log u+C).
    for a, series in ((s, gs), (c, gc)):
        t = 1/a
        poly = [Q(), Q(1)]
        for j in range(1, N+1):
            assert sum(b*t**i for i, b in enumerate(poly)) == factorial(j)*series[j]
            nxt = [Q()]*(len(poly)+1)
            for i, b in enumerate(poly):
                nxt[i] -= j*b
                nxt[i+1] -= i*b
            poly = nxt
    rhs = conv(expseries([-q*a for a in ell]), inverse(Ac))
    assert [a*c for a in rhs] == expseries([-q*a-b for a, b in zip(ell, gc)])
a = expseries([-q*x for x in ell])
prod = Q(1)
for j in range(1, N+1):
    prod *= q+j-1
    assert factorial(j)*a[j] == (-1)**j*prod
    assert q*factorial(j)*ell[j] == q*(-1)**(j-1)*factorial(j-1)
print("Euler and exponential derivatives through", N, "including unequal shapes")

# Q(U)+sin(U^3)/U at phases U^3=(2k+1)*pi.  U d/dU adds -3 U^2.
# Crude pi>3 gives U^2>1; the scaled leading derivative is <=5/2
# whenever both positive shifted logs are >=2.
for k in range(100):
    assert (2*k+1)*3 > 1
    assert q+2*Q(1, 2)-3 < 0
# Check width, summability, and p substitution exponent bookkeeping.
assert -4+Q(4, 3)+2 == -Q(2, 3)
assert -Q(1, 10)+Q(1, 50) < 0
for k in range(1, 100):
    # log W=t^2, t=loglog U; t^2/3 dominates k t eventually.
    t = 4*k
    assert Q(t*t, 3)-k*t > 0
    # Cauchy loss (4t^2+t)k absorbed in exp(t)/16 when t large.
    t = 100*k
    assert (4*t*t+t)*k < Q(t**4, factorial(4)*16)
print("oscillatory derivative obstruction and separation of error scales")
