"""Tests for late.tex. Use Python 3, SymPy and mpmath. Estimates are independent."""
from itertools import product
from random import Random
import sympy as s

rng = Random(661123)
Q = s.Rational
def num():
    return Q(rng.randint(-4, 5), rng.randint(1, 4))
I, F = range(4), range(6)
II, III = list(product(I, repeat=2)), list(product(I, repeat=3))
a0, g11, g12, g22, b1, b2 = fields = s.symbols("a g11 g12 g22 b1 b2")
q = s.Matrix([[g11,g12], [g12,g22]])
shift = s.Matrix([b1,b2])
metric = s.zeros(4)
metric[0,0] = (shift.T*q*shift)[0]
metric[0,1] = metric[1,0] = -a0
metric[2:,2:] = q
metric[0,2:] = (-q*shift).T
metric[2:,0] = -q*shift
diff = [metric.diff(f) for f in fields]
ddiff = [[m.diff(f) for f in fields] for m in diff]
slots = [(1,2),(1,3),(2,2),(2,3),(3,3),(0,1)]
def add(mats):
    return sum(mats, s.zeros(4))
def check_jet():
    dot = dict(zip(fields, [2+num()**2, 3+num()**2, Q(1,3), 2+num()**2, num(), num()]))
    val = metric.subs(dot)
    dg = [m.subs(dot) for m in diff]
    ddg = [[m.subs(dot) for m in arr] for arr in ddiff]
    gi = val.inv()
    assert gi[0,0] == gi[1,1] == 0
    assert gi[0,1] == -1/dot[a0] and gi[1,2] == -dot[b1]/dot[a0]
    def principal(i, j, h):
        return sum(gi[m,n]*(h[m,i][n,j]+h[m,j][n,i]-h[i,j][m,n]-h[m,n][i,j])
                   for m,n in II)/2
    zero = s.zeros(4)
    def col(f,u,v):
        h = {(i,j): (dg[f] if (i,j) in ((u,v),(v,u)) else zero) for i,j in II}
        return s.Matrix([principal(i,j,h) for i,j in slots])
    cols = [col(f,1,1) for f in (4,5)]+[col(f,0,1) for f in (1,2,3,0)]
    block = s.Matrix.hstack(*cols)
    qd = q.subs(dot)
    a = dot[a0]
    assert block[:2,:2] == qd/(2*a)
    assert block[:2,2:] == s.zeros(2,4)
    assert block[2:5,2:] == s.eye(3).row_join(s.zeros(3,1))/a
    assert block[5,5] == -1/a
    assert block.det() == -qd.det()/(4*a**6)
    for f in F:
        assert col(f,0,0) == s.zeros(6,1)
        if f <= 3:
            assert col(f,1,1) == s.zeros(6,1)
        else:
            for j in (1,2,3):
                assert col(f,0,j) == s.zeros(6,1)
    first = [[num() for f in F] for i in I]
    def connection():
        h = [add(first[i][f]*dg[f] for f in F) for i in I]
        C = {(m,i,j): (h[i][j,m]+h[j][i,m]-h[m][i,j])/2 for m,i,j in III}
        return {(k,i,j): sum(gi[k,m]*C[m,i,j] for m in I) for k,i,j in III}
    def lower():
        dd = {(i,j): add(first[i][f]*first[j][g]*ddg[f][g] for f,g in product(F, repeat=2)
                         if not ddg[f][g].is_zero_matrix) for i,j in II}
        G = connection()
        def quad(i, j):
            return sum(gi[m,n]*val[k,l]*(G[k,m,j]*G[l,n,i]-G[k,m,n]*G[l,i,j])
                       for m,n,k,l in product(I,repeat=4))
        return s.Matrix([principal(i,j,dd)+quad(i,j) for i,j in slots])
    base = lower()
    for f in (4,5):
        first[0][f] += 1
        assert lower() == base
    # Algebraic propagation of the four residual components by contracted Bianchi.
    G = connection()
    B, P, R, D = s.symbols("B P R D")
    residual = s.Matrix([[D-2*b1*P-2*b2*R, 0, P, R], [0,B,0,0],
                         [P,0,0,0], [R,0,0,0]])
    assert (gi*residual.subs(dot)).trace() == 0
    def div(T, TT):
        return [sum(gi[i,j]*(TT[i][j,k]-sum(G[l,i,j]*T[l,k]+G[l,i,k]*T[j,l]
                                                for l in I)) for i,j in II) for k in I]
    known = [add(first[i][f]*residual.diff(fields[f]).subs(dot) for f in (4,5)) for i in I]
    alg = div(residual.subs(dot), known)
    assert s.expand(alg[1]).free_symbols <= {B}
    assert all(s.expand(alg[j]).free_symbols <= {B,P,R} for j in (2,3))
    for f in (B,P,R,D):
        for i in I:
            coeff = div(zero, [residual.diff(f).subs(dot) if m==i else zero for m in I])
            assert coeff[1] == (gi[i,1] if f==B else 0)
            assert coeff[2] == (gi[i,0] if f==P else 0)
            assert coeff[3] == (gi[i,0] if f==R else 0)
            if f == D:
                assert coeff[0] == gi[i,0]
for _ in range(9):
    check_jet()
print("9 rational jets, mixed characteristic block, shift derivatives and Bianchi: OK")

# Coordinate transition, polynomial gain and compensation through cubic order.
r, x, z, l = s.symbols("r x z l", real=True)
rho = 4/(1-r)+4*s.log(1-r)+2
tortoise = r+2*s.log(1-r)+2/(1-r)
assert s.simplify(rho-(2*tortoise-2*r+2)) == 0
R = rho.diff(r)
assert s.cancel(R-4*r/(1-r)**2) == 0
ix = 2*r/(r**2+z**2)
irr = (1-r)**2/(r**2+z**2)
assert s.cancel(irr-2*ix/R) == 0
assert s.cancel(ix-R*irr+ix) == 0
assert s.cancel(-s.diff(1/R,r)-(1/r**2-1)/4) == 0
# Exact formal jets. Only the linear transport of the top unknown survives.
C = [0]+list(s.symbols("c1:4"))
Cx = [0]+list(s.symbols("d1:4"))
base = s.symbols("beta")
m, n, j, t, g = s.symbols("m n j t g")
f = sum(C[k]*z**k for k in range(1,4))
fx = sum(Cx[k]*z**k for k in range(1,4))
fz = f.diff(z)
rr = m*z+n*z**2+j*z**3
xr = base+t*z
xx = g
# multiply by 2r to avoid denominators
for sign in (-1,1):
    raw = 2*(1+f)*(fz**2*rr+2*fz*fx*xr+fx**2*xx)+sign*f**2*(fz*xr+fx*xx)
    for k in range(1,4):
        coeff = s.expand(raw).coeff(z,k)
        assert s.simplify(coeff.diff(Cx[k])-4*C[1]*base)==0
        if k > 1:
            assert coeff.diff(C[k],2)==0
        for h in range(k+1,4):
            assert not coeff.has(Cx[h], C[h])
print("two face gauges, radial time identity and exact logarithmic rate: OK")

# On r=1-z in the extreme interior, the two bounds on an equatorial
# co-rotating speed are (2*r +/- r^2*z)/B.
z = s.symbols("z", positive=True)
Aeq = (r**2+1)**2-(r-1)**2
lower = ((2*r-r**2*z)/Aeq).subs(r,1-z)
upper = ((2*r+r**2*z)/Aeq).subs(r,1-z)
assert lower.subs(z,0) == upper.subs(z,0) == Q(1,2)
assert lower.diff(z).subs(z,0) == Q(1,4)
assert upper.diff(z).subs(z,0) == Q(3,4)
for X in (50, 120, 1500, 10**6, 10**12):
    assert lower.subs(z,Q(1,2*X)) > upper.subs(z,Q(1,12*X))
    # Insertion inside collar and clearance for the two-slice change.
    assert (X-rho.subs(r,1-Q(1,2*X))).evalf() < -4*X
    assert (X-rho.subs(r,1-Q(1,12*X))).evalf() > -100*X
print("extreme interior equatorial speed intervals and cut clearances: OK")

# Independent Raychaudhuri tests with compact tent pulses (exact constant
# squared profile per tent). This tests the ODE, not spacetime existence.
import mpmath as mp
mp.mp.dps = 58
one = mp.mpf(1)
minflux = mp.inf
maxerr = 0
nsolve = 0
def cut(T, P):
    cx, sx = mp.cos(T), mp.sin(T)
    cp, sp = mp.cos(P), mp.sin(P)
    g = 1+cx**2
    d1 = [cx*cp/mp.sqrt(g), cx*sp/mp.sqrt(g), -sx/mp.sqrt(g)]
    d2 = [-sp*mp.sqrt(g)/2, cp*mp.sqrt(g)/2, mp.mpf(0)]
    values = []
    for i in range(3):
        for k in range(i+1):
            m = (d1[i]*d1[k]-d2[i]*d2[k])/2
            b = (d1[i]*d2[k]+d1[k]*d2[i])/2
            values.append(2*(m*m+b*b))
    return values

def flow(q, width, r, rp):
    if not q:
        return r-width*rp, rp
    u = mp.sqrt(q/2)
    v = u*width
    return mp.cos(v)*r-mp.sin(v)*rp/u, u*mp.sin(v)*r+mp.cos(v)*rp

def evaluate(Qs, cs, stop=0):
    r, rp = one, 0
    for j in range(2,stop-1,-1):
        r, rp = flow(0, one/4, r, rp)
        for i in range(5,-1,-1):
            r, rp = flow(Qs[i]*cs[j],one/12,r,rp)
        r, rp = flow(0,one/4,r,rp)
    return r,rp
for i in range(11):
    for j in range(4):
        V = cut(i*mp.pi/10, j*mp.pi/7)
        assert max(V) > 0
        minflux = min(minflux,sum(V)/12)
        c = one/100
        R0,D0 = evaluate(V,(0,c,2*c))
        for e in (one/30,one/500):
            def equations(b,d):
                R,D = evaluate(V,(e**2,b,d))
                return R-R0,D-D0
            b,d = mp.findroot(equations,(c,2*c),tol=mp.mpf("1.e-48"))
            assert b > 0 and d > 0
            assert abs(b-c)+abs(d-2*c) < 5*e**2
            erre = max(abs(t) for t in equations(b,d))
            assert erre < mp.mpf("1.e-45")
            r_after, dr_after = evaluate(V,(e**2,b,d),1)
            assert R0 < r_after < 1 and 0 < dr_after < D0
            r1,d1 = evaluate(V,(e**2,0,0))
            assert 0 < r1 < 1 and d1 > 0
            assert 1-r1**2 > e**2*sum(V)/100
            maxerr=max(maxerr,erre)
            nsolve+=1
print(nsolve, "angular/flux tests including poles, min integrated unit flux",
      mp.nstr(minflux,5), "max matched-cut error",mp.nstr(maxerr,5))
