"""Exact checks of KSS real-discriminant claims: rational arithmetic and symbolic powers of pi."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

def need(ok, what):
    if not ok:
        raise SystemExit("FAIL: " + what)

# Exact numbers q * pi^(e/2) with rational q are stored as pairs (q, e).
def mul(*xs):
    return (prod((F(x[0]) for x in xs), start=F(1)), sum(x[1] for x in xs))

def inv(x):
    return (1 / F(x[0]), -x[1])

def gam(k):  # Gamma(k/2) from Gamma(1/2) = sqrt(pi), Gamma(1) = 1, Gamma(z+1) = z Gamma(z)
    return (F(1), 2 - k) if k <= 2 else mul((F(k - 2, 2), 0), gam(k - 2))

def sphere(m):  # |S^m| from the slicing recursion |S^m| = 2 pi |S^(m-2)| / (m-1)
    return (F(2), 2 * m) if m <= 1 else mul((F(2, m - 1), 2), sphere(m - 2))

def tailc(M):  # claimed constant 2 Gamma(M/2) / (sqrt(pi) Gamma((M-1)/2))
    return mul((F(2), 0), gam(M), (F(1), -1), inv(gam(M - 1)))

def ident(f, g, nvar, deg):  # polynomials of degree <= deg that agree on {0..deg}^nvar are equal
    return all(f(*v) == g(*v) for v in product(range(deg + 1), repeat=nvar))

def pt(m):  # rational point on the unit circle
    m = F(m)
    return ((1 - m * m) / (1 + m * m), 2 * m / (1 + m * m))

def claim_vsq_n1(p):  # claimed V^2 for n = 1, l in S^0 = {+-1}: 2 n^2 p (p-1) (1/p)
    return 2 * p * (p - 1) * F(1, p)

# A. Tail constant. A tube of half-width eps around Sigma in S^(M-1) has mass ~ 2 eps |Sigma|/|S^(M-1)|,
# and Crofton gives V = |Sigma|/|S^(M-2)|, so the constant should be 2 |S^(M-2)| / |S^(M-1)|.
for m in range(16):
    need(sphere(m) == mul((F(2), m + 1), inv(gam(m + 1))), "slicing recursion vs Gamma, m=%d" % m)
for M in range(3, 24):
    need(tailc(M) == mul((F(2), 0), sphere(M - 2), inv(sphere(M - 1))), "tail constant, M=%d" % M)
need(tailc(3) == (1, 0), "C(3) = 1")
need(mul((F(2), 0), sphere(2), inv(sphere(3))) != tailc(3), "control: shifted sphere dimensions change C(3)")

# B. Absolute Gaussian determinants. Bartlett: |det G_k| = prod_{j<=k} chi_j (independent), so
# E|det G_k| = prod_j sqrt2 Gamma((j+1)/2) / Gamma(j/2). The moments are checked independently by Wick.
def sgn(p):
    return (-1) ** sum(p[j] > p[i] for i in range(len(p)) for j in range(i))

def gmom(m):  # E g^m for g ~ N(0,1)
    return 0 if m % 2 else prod(range(m - 1, 0, -2))

def edet_pow(k, r, sym=False):  # E det(G)^r by Wick expansion over r-tuples of permutations
    tot = 0
    for ps in product(list(permutations(range(k))), repeat=r):
        c = Counter((min(i, p[i]), max(i, p[i])) if sym else (i, p[i]) for p in ps for i in range(k))
        tot += prod(sgn(p) for p in ps) * prod(gmom(v) for v in c.values())
    return tot

def chi_even(j, r):  # E chi_j^r = 2^(r/2) Gamma((j+r)/2) / Gamma(j/2), r even
    return mul((F(2) ** (r // 2), 0), gam(j + r), inv(gam(j)))

def abs_det_sq(k):  # (E|det G_k|)^2 from the chi product
    return mul(*[mul((F(2), 0), gam(j + 1), gam(j + 1), inv(gam(j)), inv(gam(j))) for j in range(1, k + 1)])

for k in (1, 2, 3):
    for r in (2, 4):
        need(mul(*[chi_even(j, r) for j in range(1, k + 1)]) == (edet_pow(k, r), 0), "Bartlett vs Wick k=%d r=%d" % (k, r))
need(abs_det_sq(1) == (2, -2), "E|g| = 2/sqrt(2 pi)")
# 2x2 route: 4(ad-bc) = (a+d)^2-(a-d)^2-(b+c)^2+(b-c)^2, with (a+-d)/sqrt2, (b+-c)/sqrt2 orthonormal, so
# det = (X1-X2)/2, X1, X2 iid chi^2_2 = Exp(mean 2). X1-X2 ~ Laplace(scale 2): E|.| = 2, E(.)^(2m) = (2m)! 4^m.
need(ident(lambda a, b, c, d: 4 * (a * d - b * c),
           lambda a, b, c, d: (a + d) ** 2 - (a - d) ** 2 - (b + c) ** 2 + (b - c) ** 2, 4, 2), "2x2 det split")
Mo = ((1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0))
need(all(sum(x * y for x, y in zip(r1, r2)) == 2 * (r1 == r2) for r1 in Mo for r2 in Mo), "split is orthogonal")
need(abs_det_sq(2) == (1, 0), "E|det G_2| = E|X1-X2|/2 = 1")
need(all(edet_pow(2, 2 * m) == prod(range(1, 2 * m + 1)) for m in (1, 2)), "Laplace moments of det G_2")
need(edet_pow(2, 2, sym=True) == 4 != edet_pow(2, 2), "control: symmetric 2x2 breaks the chi product")

# C. n = 1, degree p, independent Kac-Rice on RP^1 x RP^1 = [0,pi)^2: F(x,t) = cos t f(x) + sin t g(x),
# Cov = cos(t-t') cos(x-x')^p. Real double root <=> F = F_x = 0, where the Jacobian det is -F_t F_xx.
def cos_pow(d):  # Taylor coefficients of s^0, s^2, s^4 in cos(s)^d
    out = [F(1), F(0), F(0)]
    for _ in range(d):
        out = [sum(out[i] * (F(1), F(-1, 2), F(1, 24))[k - i] for i in range(k + 1)) for k in range(3)]
    return out

need(-2 * cos_pow(1)[1] == 1, "the pencil path has unit speed: Var F_t = 1")
for d in range(1, 13):
    k0, k2, k4 = cos_pow(d)
    varx, cxx = -2 * k2, 24 * k4 - (2 * k2) ** 2 / k0  # Var F_x, Var(F_xx | F = 0)
    need(varx == d and cxx == 2 * d * (d - 1), "Kostlan derivative variances d=%d" % d)
    # (E#)^2 = (pi^2)^2 (2 pi sqrt(varx))^-2 (E|N(0,1)| E|N(0,cxx)|)^2
    kr = mul((F(1), 8), (1 / (4 * varx), -4), (4 * cxx, -4))
    need(kr == (claim_vsq_n1(d), 0), "Kac-Rice equals claimed V^2, n=1, p=%d" % d)
    need(mul((F(1), 8), (1 / (4 * varx), -4), (96 * k4, -4)) != kr, "control: F_xx not conditioned on F=0")

# D. Binary quadric (n=1, p=2, M=3): f = a x^2 + sqrt2 b xy + c y^2, (a,b,c) iid N(0,1), Bombieri norm
# a^2+b^2+c^2. Real singular <=> 2b^2 = 4ac. In orthonormal u=(a+c)/sqrt2, w=(a-c)/sqrt2: b^2+w^2 = u^2.
need(ident(lambda a, c: 4 * a * c, lambda a, c: (a + c) ** 2 - (a - c) ** 2, 2, 2), "cone coordinates")
def qf(x, y, Q):
    return sum(q * s * t for q, s, t in zip(Q, x, y))
def cross(x, y):
    return (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])
def gram(b1, b2, Q):
    return qf(b1, b1, Q) * qf(b2, b2, Q) - qf(b1, b2, Q) ** 2
# Pencil = uniformly random plane with normal nu. det(B^T Q B) |nu|^2 = -(nu^T Q nu) det(B^T B) for a basis B
# of nu^perp, Q = diag(-1,1,1): two real lines iff nu_u^2 < 1/2 (principal angle of plane to axis < pi/4).
Q, I3, E3 = (-1, 1, 1), (1, 1, 1), ((1, 0, 0), (0, 1, 0), (0, 0, 1))
for i, j in ((0, 1), (0, 2), (1, 2)):
    need(ident(lambda *nu: gram(cross(nu, E3[i]), cross(nu, E3[j]), Q) * qf(nu, nu, I3),
               lambda *nu: -qf(nu, nu, Q) * gram(cross(nu, E3[i]), cross(nu, E3[j]), I3), 3, 6), "restricted form")
P2 = F(1, 2)  # P(nu_u^2 < 1/2)^2 with nu_u uniform on [-1,1] (Archimedes)
need(4 * P2 == 2 == claim_vsq_n1(2), "pencil count (2P)^2 = 2 = V^2")
need(mul((F(8), 4), inv(mul(sphere(1), sphere(1)))) == (2, 0), "two circles of radius 1/sqrt2 over |S^1|")
need(16 * P2 != claim_vsq_n1(2), "control: counting on S^1 instead of RP^1 doubles V")
# Unit x = (u, rho cs, rho sn): by Cauchy-Schwarz, max over generators (+-1, cos, sin)/sqrt2 of (x.g)^2 is
# (|u|+rho)^2/2, so dist(x, cone)^2 = (|u|-rho)^2/2. Spot-check this exactly on rational points.
for mu, mpsi in product((F(1, 3), F(2, 3), F(3, 2), 4), (F(1, 2), F(2, 7))):
    (u, rho), (cs, sn) = pt(mu), pt(mpsi)
    x = (u, rho * cs, rho * sn)
    ds = [1 - qf(x, (s, *pt(m3)), I3) ** 2 / 2 for s in (1, -1) for m3 in (mpsi, 0, F(1, 5), 3, -2)]
    need(qf(x, x, I3) == 1 and min(ds) == (abs(u) - rho) ** 2 / 2, "distance to cone")
# dist < r <=> |s - sqrt(1-s^2)| < h := sqrt2 r, with s = |u| uniform on [0,1]. The signed difference s - sqrt(1-s^2) increases in s, so
# the event is s in (s-, s+), s+- = (q +- h)/2, q = sqrt(2-h^2), and this holds iff h <= 1. The degree-2 identities
# are checked at more than four distinct points of the irreducible conic h^2+q^2 = 2, more than the 4 that Bezout allows by chance.
arc = [(abs(x0 - y0), x0 + y0) for x0, y0 in map(pt, (F(1, 9), F(1, 5), F(1, 3), F(2, 5), F(1, 2), F(3, 5), F(4, 5), 1))]
need(len(set(arc)) > 4, "distinct conic interpolation points")
for h, q in arc:
    sp, sm, rp, rm = (q + h) / 2, (q - h) / 2, (q - h) / 2, (q + h) / 2
    need(h * h + q * q == 2 and 0 < h <= 1 and 0 <= sm < sp <= 1 and rp >= 0, "arc point")
    need(1 - sp * sp == rp * rp and 1 - sm * sm == rm * rm and sp - rp == h and sm - rm == -h, "tube endpoints")
    need((sp - sm) ** 2 == 2 * (h * h / 2), "P(dist < r)^2 = 2 r^2, i.e. P = sqrt2 r exactly")
need(mul(tailc(3), tailc(3), (claim_vsq_n1(2), 0)) == (2, 0), "(C(3) V)^2 = 2 = (t P(kappa > t))^2, t >= sqrt2")
h, q = (lambda x0, y0: (abs(x0 - y0), x0 + y0))(*pt(2))
need(h > 1 and (q - h) / 2 < 0 and (q + h) / 2 != h, "control: past r = 1/sqrt2 the tube law is not linear")

print("PASS (exact: Fractions and pi-exponents, no floats)")
print(" - sphere/Gamma identities; tail constant = 2|S^(M-2)|/|S^(M-1)| for M=3..23; C(3) = 1")
print(" - Bartlett chi product vs Wick E det^2, E det^4 (k<=3); E|det G_2| = 1 via Laplace split; symmetric control")
print(" - n=1 Kac-Rice on RP^1 x RP^1: V^2 = 2(p-1) matches the claim, p=1..12 (p=1 gives V=0)")
print(" - binary quadric: circular cone, pencil count sqrt2 = normalized length; P(kappa>t) = sqrt2/t exactly, t>=sqrt2")
print("Polynomial checks use grid interpolation and the conic intersection bound.")
print("The general mixed-degree identity uses the analytic argument in the manuscript.")
