"""Independent exact checks for TensorFibres.md. Requires SymPy."""
from itertools import combinations, permutations
from sympy import symbols, prod, expand, cancel

x, u, v, p, q, X = symbols("x u v p q X", nonzero=True)
a, ad = u + v + 1/(u*v), 1/u + 1/v + u*v
tr = x + 1/x
roots = [r*s for r in (x,1/x) for s in (u,v,1/(u*v))]

def ext(k):
    return sum(prod(terms) for terms in combinations(roots,k))

assert expand(ext(2) - ((tr**2-2)*ad+a**2)) == 0
assert expand(ext(3) - tr*(tr**2+a*ad-3)) == 0
assert expand(3*(p+q)**2 + (p-q)**2 - 4*(p**2+p*q+q**2)) == 0
assert expand((1-(X-1))*(1-(X**2-3*X+1)) - X*(X-2)*(X-3)) == 0
sym4 = p**4-3*p**2+1
sym5 = p**5-4*p**3+3*p
d9 = (p**2-1)*(q**2-1)-p*q-sym4
d12 = p**2*(q**2-1)-p*q-(q**2-1)-sym4
d5 = sym5-p*(q**2-1)
for d in (d9,d12,d5-p*(p**2-1)*(p**2-4)):
    assert expand(d.subs(q,p)) == 0
for d in (d9,d12,d5):
    assert cancel(d.subs(q,-1/p)*p**2).as_poly(p).rem(sym4.as_poly(p)).is_zero

# Character calculations in the octahedral case.
S = set(permutations(range(4)))
one = (0,1,2,3)
def mul(g,h):
    return tuple(g[h[i]] for i in range(4))
def conj(g,h):
    return mul(mul(g,h),tuple(g.index(i) for i in range(4)))
def sign(g):
    return (-1)**sum(g[i] > g[j] for i,j in combinations(range(4),2))
def fix(g):
    return sum(i == j for i,j in enumerate(g))
def rho(g):
    return sign(g)*(fix(g)-1)

r = (1,2,3,0)
r2 = mul(r,r)
C4 = {one,r,r2,mul(r2,r)}
V = {g for g in S if g == one or (fix(g)==0 and mul(g,g)==one)}
H = {g for g in S if conj(g,r2)==r2}
kappa = {g:(1 if g in C4 else -1) for g in H}
assert (len(C4),len(V),len(H)) == (4,4,8)
for g in S:
    assert sum(kappa.get(conj(h,g),0) for h in S) == len(H)*rho(g)
    two = sum(conj(g,t)==t for t in V-{one})-1
    assert rho(g)**2-rho(g)-1 == two+sign(g)*rho(g)
    if g in V:
        assert 1+rho(g)==4*(g==one)
    if g not in H:
        assert H & {conj(g,t) for t in H} == V
        assert {mul(mul(h,g),t) for h in H for t in H} == S-H
print("Exterior identities, diagonal and off-diagonal transfers, S4 induction and Mackey checks passed.")
