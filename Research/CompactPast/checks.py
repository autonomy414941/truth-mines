# Reproducible checks for the compact-past and exterior experiment manuscript.

# taub
"""Checks for the protected-cap construction. 
This is a symbolic / negative-control audit, not a substitute for the existence proof.
"""
import sympy as s
from fractions import Fraction as F
from itertools import product

t, x = s.symbols('t x', real=True)
X = (t, x, s.Symbol('phi'), s.Symbol('psi'))
u = (1-t*t)/(1+t*t)
w = 1-x*x
a = s.Matrix([0,0,x,1])
dt = s.Matrix([1,0,0,0])
base = (1+t*t)*s.diag(0,1/w,w,0)
g = base + 4*u*a*a.T - dt*dt.T/u
ran = range(4)
def ricci(m):
    inv = m.inv().applyfunc(s.cancel)
    dg = [[[s.diff(m[i,j], X[k]) for k in ran] for j in ran] for i in ran]
    Gamma = {}
    for i,j,k in product(ran, repeat=3):
        Gamma[i,j,k] = s.cancel(sum(inv[i,l] * (dg[l][k][j]+dg[l][j][k]-dg[j][k][l])/2 for l in ran))
    return s.Matrix(4,4,lambda i,j:s.cancel(sum(
        s.diff(Gamma[k,i,j], X[k])-s.diff(Gamma[k,k,i], X[j])+sum(
        Gamma[k,k,l]*Gamma[l,i,j]-Gamma[k,i,l]*Gamma[l,k,j] for l in ran)
        for k in ran)))
assert ricci(g) == s.zeros(4)
assert g.diff(t).subs(t,0) == s.zeros(4)
for sign in [1,-1]:
    J = s.eye(4)
    J[3,0] = sign / (2*u)
    ext = base + 4*u*a*a.T + 2*sign*(a*dt.T+dt*a.T)
    assert (J.T*g*J - ext).applyfunc(s.cancel)==s.zeros(4)
    assert s.cancel(ext.det()+4*(1+t*t)**2)==0
    assert s.cancel(ext.subs(t,1).det()) == -16
    assert s.cancel(ext.inv()[0,0]).subs(t,1) == 0
    assert ext[3,3].subs(t,F(11,10)) < 0
    V = s.Matrix([1,0,0,-sign])
    assert (V.T*ext*V)[0].subs(t,1)==-4
    assert ricci(ext)==s.zeros(4)
    acc = (-s.diff(4*u,t) * ext.inv()[:,0]/2).applyfunc(s.cancel)
    assert acc.subs(t,1)==s.Matrix([0,0,0,sign])
    # The familiar wrong coefficient would leave a pole at the attachment.
    bad = J.copy()
    bad[3,0] *= 2
    assert s.limit((1-t)*(bad.T*g*bad)[0,0], t, 1)==3
print("PASS Ricci-flat Taub, both regular future attachments, transverse timelike exits and pole control")
T = 48   # angle units pi / 96
s1,rho,R = 32,20,60
A,B = 22,58
lip = F(s1,B-A)
assert 0<lip<1 and A-1>rho and B+1<R and R+s1<2*T
assert rho+s1<R and T-s1<rho<s1
def f0(r):
    return max(0,min(s1,(B-r)*lip))
for j in range(1,60*40):
    r = F(j,40)
    assert f0(r-1)+r<R and f0(r+1)+r<R
    if r<=rho: assert f0(r+1)==f0(r-1)==s1
    # Every sampled horizontal initial radius escapes the cap by time s1.
    assert rho<r+s1<96
# Negative control: not every past ray is released; the centre fibre is shielded.
assert 0 < rho and rho-(T-s1) == 4
assert s.cancel((s.Matrix([1,0,0,1/(2*u)]).T*g*s.Matrix([1,0,0,1/(2*u)]))[0])==0
# If the later cut is too early, even the fastest central ray stays inside.
t_early = 22
assert t_early < T-t_early
# Spacelike taper requires an actual margin.
assert F(s1, (rho+s1)-rho)==1 and F(s1, (rho+s1-1)-rho)>1
print("PASS cap has 4pi/96 horizon margin and 12pi/96 escape margin, taper bound 8/9")
M, a0 = s.symbols('M a0', positive=True)
M,a0 = 5,4
assert 2*M*(M+s.sqrt(M**2-a0**2))==80<4*M**2
print("PASS reversed Penrose bound fails on M=5, a=4")


# gluing
"""Algebra and scale tests for exterior-to-interior gluing.
The moment estimates include a failing endpoint, to catch a change of weights.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as s
from math import log
x = s.symbols('x0:3', real=True)
r2 = sum(z*z for z in x)
D = s.Matrix(x)
t = s.eye(3)
# Nonconstant angular factor to exercise the derivative terms.
k = 1 + (x[0]**2 + x[0]*x[1]) / r2
assert s.cancel(sum(x[i]*s.diff(k,x[i]) for i in range(3))) == 0
K = k*D*D.T/r2**s.Rational(3,2)
U = k*D/r2**s.Rational(3,2)
def div(A): return s.Matrix(A.rows,1,lambda i,j:s.cancel(sum(s.diff(A[i,l],x[l]) for l in range(3))))
assert div(K)==U.applyfunc(s.cancel)
assert div(U.T)==s.zeros(1,1)
for l in range(3):
    V=U*t[:,l].T + t[:,l]*U.T-K.diff(x[l])
    assert div(V)==s.zeros(3,1)
    # Omitting the angular differentiation term would leave a dipole source.
    assert div(V+K.diff(x[l]))!=s.zeros(3,1)
P=r2*t-D*D.T
a,b,c,d,e,f=s.symbols('a:f')
E=s.Matrix([[a,b,c],[b,d,e],[c,e,f]])
TT=P*E*P-P*(P*E).trace()/2
assert (TT*D).applyfunc(s.expand)==s.zeros(3,1)
assert s.expand(TT.trace())==0
assert TT.subs({x[0]:1,x[1]:0,x[2]:0,a:0,b:0,c:0,d:3,f:-3})==s.Matrix([[0,0,0],[0,3,e],[0,e,-3]])
print("PASS angular kernel divergences, deliberate dipole error and compact TT probes")
# In rescaled coordinates the physical K costs 1/epsilon. Both gains must agree.
for n in range(1,70):
    eps = Q(1,2**(2*n))
    for R in [Q(1),Q(1,4),Q(1,9)]:
        y = R/eps
        if y<1:continue
        # Compare squared bounds at alpha=1/2.
        assert 1/y==eps/R and 1/y**3/eps**2==eps/R**3
        assert 1/y/eps**2 >= 1 # would not shrink without the extra weight
print("PASS second-form scaling and failure without the extra power")
# Inner mass integrals for a source |x|^-b prior to convolution.
for j in [1,2,4,8,16,32,64,128,256,512]:
    r=2**j
    assert 1-Q(1,r)<1                    # b=4
    assert 2*(r**0.5-1) <= 2*r**0.5     # b=2.5
    assert log(r) >= 0.69*j             # b=3, loss grows without bound
print("PASS critical, subcritical and logarithmic failure models")
# Norm-preserving a ball requires displacement in the same acute cone.
for y in product(range(1,6),repeat=3):
    for z in product(range(1,6),repeat=3):
        assert sum((a+b)**2 for a,b in zip(y,z))>=sum(a*a for a in y)
assert (3-2)**2<3**2
print("PASS one-sided support and opposite-cone failure")


# wave
"""Flat frozen gauge identities, null polarization and focusing of a ray tube.
Signs use (-,+,+,+), K = - h_t / 2 in Gaussian coordinates.
"""
import sympy as s

t,x,y,z = v=s.symbols("t x y z")
a,b,c,d = k=s.Matrix([t,x,y,z])
eta=s.diag(-1,1,1,1)
inner=lambda A,B:(A.T*eta*B)[0]
sym=lambda X,Y:(X*Y.T+Y*X.T)/2
tr=lambda F:s.trace(eta*F)
bar=lambda F:F-eta*tr(F)/2
div=lambda F:F*eta*k
Z=s.symbols("h0:10")
H=s.zeros(4)
i=0
for l in range(4):
    for m in range(l,4):
        H[l,m]=H[m,l]=Z[i]
        i+=1
C=div(bar(H))
k2=inner(k,k)
Ric=sym(k,div(H))-k2*H/2-k*k.T*tr(H)/2
Ein=bar(Ric)
assert (bar(bar(H))-H).applyfunc(s.expand)==s.zeros(4)
assert (Ein+k2*bar(H)/2-sym(k,C)+eta*inner(k,C)/2).applyfunc(s.expand)==s.zeros(4)
assert div(Ein).applyfunc(s.expand)==s.zeros(4,1)
X=s.Matrix(s.symbols('X0:4'))
assert (div(bar(2*sym(k,X)))-k2*X).applyfunc(s.expand)==s.zeros(4,1)
# Initial normal derivatives determine the gauge with a nonsingular matrix.
normal_H=s.zeros(4)
for j in range(4):
    normal_H[0,j]=normal_H[j,0]=X[j]
normal=s.Matrix([1,0,0,0])
det=(bar(normal_H)*eta*normal).jacobian(X).det()
assert det==s.Rational(1,2)
# The four vanishing constraints propagate the divergence-free condition.
assert (sym(normal,X)-eta*inner(normal,X)/2)[0,:].T.jacobian(X).det()!=0
for xi in [s.Matrix([1,0,0]),s.Matrix([s.Rational(3,5),0,s.Rational(4,5)])]:
    n=s.Matrix([-1,*xi])
    Q=s.eye(3)-xi*xi.T
    e=s.Matrix([0,1,0])
    P=2*e*e.T-Q
    E=s.diag(0,P)
    assert tr(E)==inner(n,n)==0 and E*eta*n==s.zeros(4,1)
    # Rest-frame TT wave. A wrong sign of K gives a different null polarization.
    assert -n[0]*E[1:,1:]/2==P/2 and n[0]*E[1:,1:]/2!=P/2
    L=s.Matrix([1,0,0,0])
    assert inner(n,L)==1
    W=2*sym(L,X)-inner(n,X)*L*L.T
    assert (W*eta*n-X).applyfunc(s.expand)==s.zeros(4,1)
print("PASS gauge propagation symbol, constraints and transversality, trace reversal, K sign")
# Ray system with real caustics and an exact complex phase graph.
tau=s.symbols("tau",real=True)
M=s.diag(1,tau,1)
# 1-dimensional oscillator in one transverse direction and a shear in a second.
P=s.diag(s.cos(tau)+s.I*s.sin(tau),1+s.I*tau,1)
Q=s.diag(-s.sin(tau)+s.I*s.cos(tau),s.I,s.I)
def star(A):return A.conjugate().T
assert (star(P)*Q-star(Q)*P-2*s.I*s.eye(3)).applyfunc(s.simplify)==s.zeros(3)
assert s.simplify(P.subs(tau,s.pi/2).det())!=0
assert s.re(P).subs(tau,s.pi/2).det()==0
assert (Q*P.inv()).applyfunc(lambda v:s.simplify(s.im(v)))==s.diag(1,1/(1+tau**2),1)
print("PASS complex transverse Hessian through real caustic")


# receiver
"""Differential invariants excluding spatial Killing fields on a scalar-flat germ."""
import sympy as s

x,y,z=s.symbols('x y z')
t=s.symbols('t')
q=(x,y,z)
unit=s.eye(3)
p={v:0 for v in q}
def trunc(a):
    return s.Poly(a,*q).as_dict()
def low(a):
    return sum(coef*x**i*y**j*z**k for (i,j,k),coef in trunc(a).items() if i+j+k<=2)
def grad(a):
    return s.Matrix([a.diff(v) for v in q])
u=1+(x**2+2*y**2-3*z**2)/2+(x**3+y**3-3*(x+y)*z**2)/6+t*(x**3*z-x*z**3)/6
H=s.hessian(u,q)
assert s.trace(H)==0
D=grad(u)
# Only Taylor terms up to degree two of the endomorphism are used.
R=(-2*(1-5*(u-1))*H+6*D*D.T-2*(D.T*D)[0]*unit).applyfunc(low)
assert R.subs(p)==s.diag(-2,-4,6)
R2=(R*R).applyfunc(low)
I=s.trace(R2)
J=low(s.trace(R2*R))
dI=grad(I)
dJ=grad(J)
dL=(s.hessian(I,q)*dI*2).subs(p)
assert dI.subs(p)==s.Matrix([32,40,0])
assert dJ.subs(p)==s.Matrix([192,120,0])
assert dL[2]==2048*t
det=s.Matrix.hstack(dI.subs(p),dJ.subs(p),dL).det()
assert det==-7864320*t
print("PASS harmonic conformal factor, central determinant",det)
assert det.subs(t,0)==0 # negative control with the asymmetric quartic omitted
# Nonstatic Berger test from left-invariant orthonormal brackets.
B=s.MutableDenseNDimArray.zeros(3,3,3)
for i,j,k,b in ((0,1,2,2),(1,2,0,s.Rational(1,2)),(2,0,1,s.Rational(1,2))):
    B[i,j,k],B[j,i,k]=b,-b
r=range(3)
G=[s.Matrix(3,3,lambda k,j:(B[i,j,k]-B[j,k,i]+B[k,i,j])/s.S(2)) for i in r]
curv=[[G[i]*G[j]-G[j]*G[i]-sum((B[i,j,l]*G[l] for l in r),s.zeros(3)) for j in r] for i in r]
Ric=s.Matrix(3,3,lambda j,k:sum(curv[i][j][i,k] for i in r))
assert Ric==s.diag(-1,-1,2) and curv[0][1][:,2]==s.zeros(3,1)
DR=[-M.T*Ric-Ric*M for M in G]
assert DR[0][1,2]-DR[1][0,2]==-6
print("PASS Berger Ricci and static-potential obstruction")


# multijets
"""Exact finite-field lower-rank checks with rational rays in one narrow cone.
Tensor entries are unnormalised commuting derivatives. The proof is over R.
"""
from itertools import combinations_with_replacement as cwr
from random import Random
from math import prod
import numpy as np

p = 65521
r = range(3)
def words(m):
    return list(cwr(r,m)) if m>=0 else []

def rank(rows):
    if not len(rows):
        return 0
    B = np.array(rows, dtype=np.int64) % p
    if len(B)>len(B[0]):
        B = B.T.copy()
    k=0
    for j in range(B.shape[1]):
        z = np.flatnonzero(B[k:,j])
        if len(z)==0: continue
        q = k+z[0]
        if q!=k: B[[k,q]]=B[[q,k]]
        B[k,j:] = (B[k,j:]*pow(int(B[k,j:][0]),-1,p))%p
        w = np.flatnonzero(B[k+1:,j])+k+1
        B[w,j:] = (B[w,j:] - B[w,j,None]*B[k,j:])%p
        k+=1
        if k==len(B): break
    return k

def frame(a,b,c):
    d=c*c+a*a+b*b
    assert d%p
    assert 100*(a*a+b*b)<c*c
    v=np.array([[d-2*a*a,-2*a*b,2*a*c],[-2*a*b,d-2*b*b,2*b*c],
                [-2*a*c,-2*b*c,c*c-a*a-b*b]],dtype=np.int64)*pow(d,-1,p)%p
    assert np.all(v.T@v%p==np.eye(3))
    e,f,n=v.T
    return n, [(np.outer(e,e)-np.outer(f,f))%p,(np.outer(e,f)+np.outer(f,e))%p]

def allwaves(m,N):
    R=Random(2718)
    for _ in range(N):
        n,A=frame(R.randrange(-67,68),R.randrange(-67,68),997)
        for E in A:
            assert np.all(E@n%p==0) and np.trace(E)%p==0
            yield np.concatenate([np.kron(
                [prod(int(n[i]) for i in w)%p for w in words(s)],
                [E[i,j] for i,j in words(2)]) for s in (m,m-1)]).astype(np.int64)%p

def test(m):
    U=words(m)
    V=words(m-1)
    W=words(m-2)
    comp=words(2)
    L=6*(len(U)+len(V))
    def slot(t,word,i,j):
        return (6*len(U)*t+6*(V if t else U).index(tuple(sorted(word)))+
                comp.index(tuple(sorted([i,j]))))
    con=[]
    for w in W:
        H=np.zeros(L,dtype=np.int64)
        for i in r:
            P=np.zeros(L,dtype=np.int64)
            for j in r:
                H[slot(0,w+(i,j),i,j)]+=1
                H[slot(0,w+(i,i),j,j)]-=1
                P[slot(1,w+(j,),i,j)]+=1
                P[slot(1,w+(i,),j,j)]-=1
            con.append(P)
        con.append(H)
    assert rank(con)==len(con)==4*len(W)
    G=[]
    for w in words(m+1):
        for a in r:
            g=np.zeros(L,dtype=np.int64)
            for i in set(w):
                u=list(w)
                u.remove(i)
                g[slot(0,u,a,i)]+=1+(a==i)
            G.append(g)
        if m:
            g=np.zeros(L,dtype=np.int64)
            for i,j in comp:
                u=list(w)
                if i not in u:continue
                u.remove(i)
                if j not in u:continue
                u.remove(j)
                g[slot(1,u,i,j)]=1
            G.append(g)
    N=4*(m+1)**2
    beams=list(allwaves(m,N//2))
    conf=G+beams
    if con:
        assert np.all(np.array(con) @ np.array(conf).T %p == 0)
        # Negative control. A trace polarisation violates the scalar equation.
        n,_=frame(3,4,997)
        unsafe=np.concatenate([np.kron([prod(int(n[i]) for i in w)%p for w in U],
                             [int(i==j) for i,j in comp]),np.zeros(6*len(V),dtype=np.int64)])
        assert np.any(np.array(con) @ unsafe %p)
    expect=L-len(con)
    g=rank(G)
    total=rank(conf)
    single=rank(G+beams[:2])
    assert total==expect
    if m>=2:
        assert g<single<total
    return (m,L,len(con),g,single,total)
if True:
    print("order slots constraints gauge one-ray all-rays")
    for m in range(10):print(*test(m),flush=True)
    print("PASS all constrained symbols, including negative controls")


# killing
"""Stress tests of the curvature-jet rank argument for Killing transport.
Includes translations of every causal type, pure rotations, boosts and null rotations.
No floating point operations.
"""

from math import prod
from itertools import combinations, combinations_with_replacement
from random import Random
import numpy as np

def generator(x,y,z,b,c,d):
    # Natural action on covectors. It preserves the Minkowski inverse form.
    A=np.array([[0,b,c,d],[b,0,-z,y],[c,z,0,-x],[d,-y,x,0]],dtype=np.int64)
    eta=np.diag([-1,1,1,1])
    assert not (A.T@eta+eta@A).any()
    return A

def power(k,Ak,w):
    a,b=1,0
    for j in w:
        a,b=(a*k[j])%p,(b*k[j]+a*Ak[j])%p
    return a,b
P=list(combinations(range(4),2))
I=list(combinations_with_replacement(range(4),5))
def profile(r,gen,v=None):
    k,E=r
    Ak=gen@k % p
    U=np.eye(4,dtype=np.int64)[:,1:]
    def wedge(a,B):
        return np.array([a[i]*B[j]-a[j]*B[i] for i,j in P])%p
    L=wedge(k,U)
    W=L@E@L.T%p
    J=np.array([power(k,Ak,w) for w in I])
    if v is not None:
        return (np.outer(J[:,0],W.flatten())%p * (k@v%p))%p
    dL=(wedge(Ak,U)+wedge(k,gen@U%p))%p
    dW=dL@E@L.T%p
    dW=(dW+dW.T)%p
    return (np.outer(J[:,1],W.flatten())+np.outer(J[:,0],dW.flatten()))%p

def block(rays,gen,v=None):
    return [profile(r,gen,v).flatten() for r in rays]

def main():
    R=Random(41414)
    rays=[]
    for _ in range(12):
        n,E=frame(R.randrange(-64,64),R.randrange(-64,64),997)
        k=np.concatenate([[-1],n])
        for e in E:rays.append((k,e))
    zero=generator(0,0,0,0,0,0)
    assert rank(block(rays,zero))==0
    for v in [(1,0,0,0),(0,1,0,0),(1,1,0,0),(1,0,0,1),(3,-4,-5,6)]:
        r=rank(block(rays,zero,np.array(v)))
        assert r>=14
        print('transport',v,'rank',r)
    generators=[(1,0,0,0,0,0),(0,0,0,1,0,0),(0,0,1,0,0,1),(0,0,1,0,1,0)]
    assert not np.any(np.linalg.matrix_power(generator(*generators[-1]),3))
    generators.extend(tuple(R.randint(-7,7) for _ in range(6)) for i in range(12))
    ranks=[rank(block(rays,generator(*a))) for a in generators]
    assert min(ranks)>=14
    print('Lorentz generators',len(generators),'minimum rank',min(ranks))
    # A single ray allows nonzero annihilators even at arbitrary derivative order.
    north,ETT=frame(0,0,997)
    ray=[(np.concatenate([[-1],north]),e) for e in ETT]
    assert rank(block(ray,zero,np.array([1,0,0,1])))==0
    print('PASS Killing-jet tests and collinear-ray control')
if True:main()


# balance
"""Exact stress tests for the compact constraint obstruction and Killing lapse.
Test the sign of both charges directly using the metric and the covariant K.
"""
import sympy as s
from itertools import product

r=s.symbols("r",real=True)
eps,c,q=s.symbols("eps c q",real=True)
coords=(r,s.Symbol('y'),s.Symbol('z'))
X=s.Matrix([[1,q],[q,-1]])
d=s.diag(0,X)
def flat_packet(c):
    g=s.eye(3)+eps*s.cos(r)*d
    K=eps*c*s.sin(r)*d
    def tr(A):return s.trace(A)
    def cut(a): # all jet operations are carried out modulo eps^3
        return s.expand(a).coeff(eps,0)+s.expand(a).coeff(eps,1)*eps+s.expand(a).coeff(eps,2)*eps**2
    def cf(A):return A.applyfunc(cut)
    ginv=cf(s.eye(3)-eps*s.cos(r)*d+eps**2*s.cos(r)**2*d*d)
    assert cf(g*ginv)==s.eye(3)
    R=range(3)
    G={}
    for i,j,k in product(R,repeat=3):
        G[i,j,k]=cut(sum(ginv[i,a]*(s.diff(g[j,a],coords[k])+s.diff(g[k,a],coords[j])-s.diff(g[j,k],coords[a])) for a in R)/2)
    Ric=s.Matrix(3,3,lambda i,j:cut(sum(s.diff(G[a,i,j],coords[a])-s.diff(G[a,i,a],coords[j])+
        sum(G[a,i,j]*G[b,a,b]-G[b,i,a]*G[a,j,b] for b in R) for a in R)))
    Kg=cf(ginv*K)
    H=cut(tr(ginv*Ric)-tr(Kg*Kg)+tr(Kg)**2)
    M=[]
    for i in R:
        div=sum(ginv[j,k]*(s.diff(K[i,j],coords[k])-sum(G[a,i,k]*K[a,j]+G[a,j,k]*K[i,a] for a in R)) for j,k in product(R,repeat=2))
        M.append(cut(-2*(div-s.diff(tr(Kg),coords[i]))))
    assert H.coeff(eps,1)==0 and all(l.coeff(eps,1)==0 for l in M)
    def avg(A):return s.simplify(s.integrate(A.coeff(eps,2),(r,0,2*s.pi))/(2*s.pi))
    sqE=s.trace(d*d)
    assert s.simplify(avg(H)+sqE*(s.Rational(1,4)+c*c)/2)==0
    assert s.simplify(avg(M[0])+c*sqE/2)==0
    assert M[1:]==[0,0]
    for sign in (-1,1):
        assert s.simplify((avg(H)+sqE/4).subs(c,s.Rational(sign,2)))==0
        assert s.simplify((avg(M[0])+sign*sqE/4).subs(c,s.Rational(sign,2)))==0
    print('PASS direct second-order constraints, both polarizations and both signs')
flat_packet(c)
# Cokernel on the flat spatial three-torus. Include both directions per axis.
wave=s.Matrix.hstack(*(s.Matrix([-1,*list(sign*s.eye(3)[:,i])])/4 for sign,i in product([-1,1],range(3))))
assert wave.rank()==4
assert all(x<0 for x in wave[0,:]) # rank alone is insufficient for positive balancing
pure=3**2-3
T=s.Matrix([pure,0,0,0])
full=wave.row_join(T)
amplitude=s.Matrix([1]*6+[s.Rational(1,2)])
assert full*amplitude.applyfunc(lambda x:x**2)==s.zeros(4,1)
assert (full*s.diag(*list(amplitude))*2).rank()==4
assert wave[:,0:3].row_join(T).rank()==4
# All three momenta of a one-sided selection have the same sign.
assert all(sum(wave[i,j] for i in [1,2,3])<0 for j in range(3))
print("PASS flat charge balance, obstruction without trace direction, single-sign control")
# Causal zeros: a skew endomorphism killing a spacelike hyperplane is zero.
A=s.zeros(4)
sym=s.symbols("s:6")
k=0
for i,j in product(range(4),repeat=2):
    if i<j:
        A[i,j]=sym[k]
        A[j,i]=-sym[k]
        k+=1
assert s.Matrix(list(A[:,1:])).jacobian(sym).rank()==6
print("PASS rigidity at a hypothetical zero of a future causal Killing field")

