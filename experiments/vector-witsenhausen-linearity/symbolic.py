"""Blind algebraic controls for the affine-optimality boundary. Requires SymPy."""
from fractions import Fraction as Fr
import sympy as sp

def check(value):
    if not value:
        raise ArithmeticError("Exact algebra check failed")


def is_zero(expression):
    return sp.factor(sp.together(expression)) == 0

q, t, x, y, u, sg, s, A, Be, bb, l, P, S, al = sp.symbols(
    'q t x y u sigma s A Be bb l P S alpha', positive=True)

# 1. Time-split extremum: min_t x^2/t + y^2/(1-t) = (x+y)^2 at t* = x/(x+y)
T = x**2/t + y**2/(1 - t)
ts = x/(x + y)
check(is_zero(sp.diff(T, t).subs(t, ts)) and is_zero(T.subs(t, ts) - (x + y)**2))
# boundary: sqrt(1-a) = q, sqrt(beta) = 1-q  ->  t* = q, value exactly 1 (tight)
check(is_zero(ts.subs({x: q, y: 1 - q}) - q) and is_zero(T.subs({x: q, y: 1 - q, t: q}) - 1))

# 2. Stationarity k2(sigma-u) = u/(1+u^2)^2  <=>  k2(1-a) = a(1-beta)^2
a_, b_ = u/sg, u**2/(1 + u**2)
check(is_zero(u/(1 + u**2)**2/sg - a_*(1 - b_)**2))

# 3. Parameter elimination on the boundary
a, be = 1 - q**2, (1 - q)**2
U2 = be/(1 - be)
S2, K2 = U2/a**2, a*(1 - be)**2/(1 - a)
check(is_zero(S2 - 1/(q*(2 - q)*(1 + q)**2)) and is_zero(K2 - (2 - q)**2*(1 - q**2)))

# 4. Tail-splice economics (generic a=A, beta=Be, k2 from stationarity)
k2s = A*(1 - Be)**2/(1 - A)
check(is_zero(k2s*(1 - A)**2 + A**2*(1 - Be)**2 - k2s*(1 - A)))
uu2 = Be/(1 - Be)
check(is_zero((1 + uu2)/(uu2/A**2) - A**2/Be))                     # b_min^2 = a^2/beta
check(is_zero((1 + s)**2*Be - (1 - s**2)**2 - (1 + s)**2*(Be - (1 - s)**2)))
check(is_zero(a**2/be - (1 + q)**2))                                # b_min = 1+q

# 5. Vector S-lemma block; double root on the boundary
check(is_zero((1 - l)*(1 - s**2 + l*bb) - 1 + bb*l**2 - (bb - 1 + s**2)*l + s**2))
quad = (1 + q)**2*l**2 - ((1 + q)**2 - 1 + q**2)*l + q**2
check(is_zero(quad - (1 + q)**2*(l - q/(1 + q))**2))

# 6. Monotonicity, sigma <= 1/2 regime, uniqueness of boundary affine minimiser
h = q*(2 - q)*(1 + q)**2
check(is_zero(sp.diff(h, q) - 2*(1 + q)*(1 + 2*q - 2*q**2)))
check(is_zero(sp.diff((2 - q)**2*(1 - q**2), q) + 2*(2 - q)*(1 + 2*q - 2*q**2)))
xs = u/sp.sqrt(1 + u**2)
check(is_zero((1 - u/sg) - (1 - xs)**2 - u*(-1/sg + 2/sp.sqrt(1 + u**2) - u/(1 + u**2))))
check(is_zero(sp.diff(u**2/(1 + u**2), u, 2) + sp.Rational(1, 2)
         - (u**2 - 1)**2*(u**2 + 5)/(2*(1 + u**2)**3)))
check(is_zero(sp.diff(u/(1 + u**2)**2, u) - (1 - 3*u**2)/(1 + u**2)**3))
def kc2(Q):
    return (2 - Q)**2*(1 - Q**2)

def sig2(Q):
    return 1/(Q*(2 - Q)*(1 + Q)**2)

check(kc2(Fr(4, 5)) > Fr(1, 4) and sig2(Fr(4, 5)) < Fr(1, 3))

# 7. Exact rational boundary instances (R = sqrt(Q(2-Q)) rational)
def dphi(K, U, Sg):
    return 2*K*(U - Sg) + 2*U/(1 + U*U)**2

for Q, R in [(Fr(2, 5), Fr(4, 5)), (Fr(8, 13), Fr(12, 13))]:
    check(R*R == Q*(2 - Q))
    sig, u1, k2 = 1/((1 + Q)*R), (1 - Q)/R, kc2(Q)
    check(sig*sig == sig2(Q) and dphi(k2, u1, sig) == 0 and k2 > Fr(1, 4))
    a1, be1 = u1/sig, u1*u1/(1 + u1*u1)
    check(a1 == 1 - Q*Q and be1 == (1 - Q)**2)
    check((1 + u1*u1)/sig**2 == (1 + Q)**2 and Q*Q == 1 - a1)   # zero tail margin
    lam = Q/(1 + Q)*(1 + u1*u1)                                  # common multiplier
    check((1 - lam/(1 + u1*u1))*(a1 + lam/sig**2) == 1)
    for j in range(1, 20):                                       # weaker coordinate, same k
        U = u1*Fr(j, 20)
        Sg = U + U/(k2*(1 + U*U)**2)
        check(Sg < sig and (1 - lam/(1 + U*U))*(U/Sg + lam/Sg**2) > 1)
    e = Fr(1, 1000)                                              # negative control: side flips
    check(dphi(k2 - e, u1, sig) > 0 > dphi(k2 + e, u1, sig))
    check(dphi((2 - Q)**2*(1 - Q*Q)**2, u1, sig) != 0)          # near-miss formula fails

# 8. Negative control: Costa-DPC first-order boundary is different (inner)
check(is_zero((S + P) - (P + al*S)**2/(P + al**2*S) - S*P*(1 - al)**2/(P + al**2*S)))
alc = P/(1 + P)
Rc = S*P*(1 - alc)**2/(P + alc**2*S)
check(is_zero(Rc/(1 + Rc) - S/((1 + P)*(1 + P + S))))
check(is_zero(sp.diff(S/((1 + P)*(1 + P + S)), P).subs(P, 0) + 1 - 1/(1 + S)**2))
check(is_zero(k2s - (1 - (1 - Be)**2) - ((1 - Be)**2 - (1 - A))/(1 - A)))
check(is_zero(K2 - (1 - (1 - be)**2) - (1 - q)*(3 - q)))

# 9. Negative control: flat-limit cosine perturbation gives 2/e, not 2
w = sp.symbols('omega', positive=True)
g = w**4*sp.exp(-w**2)
check(is_zero(sp.diff(g, w).subs(w, sp.sqrt(2))) and g.subs(w, sp.sqrt(2)) < 4)

# 10. Literal k = 0 break: constant pair costs 0, yet k_c(sigma=1) > 0
check(h.subs(q, sp.Rational(1, 2)) > 1 and kc2(Fr(1, 2)) > 0)

# 11. Affine alignment: swapping singular-value pairing costs 2(s1-s2)(t1-t2)
s1, s2, t1, t2 = sp.symbols('s1 s2 t1 t2')
check(is_zero((s2 - t1)**2 + (s1 - t2)**2 - (s1 - t1)**2 - (s2 - t2)**2
         - 2*(s1 - s2)*(t1 - t2)))
print("all exact checks passed")
