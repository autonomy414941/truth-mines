"""Frozen 5D vacuum Ricci symbol on a T-invariant evanescent triad.

Use exp(k.x) for differentiation. Oscillatory exp(i k.x) changes
the quadratic symbol by a common minus sign. No variable-coefficient
extension, boundary support or nonlinear solution is asserted here.
"""
import sympy as s
from itertools import product
from ring_metric import g as ps, l, n, x, y
I, M, Q = s.I, s.Matrix, s.Rational
axes = range(5)
eta = s.diag(-1,1,1,1,1)
T = s.eye(5)[:,4]
z = s.zeros(5)
def eq(A):
    if hasattr(A,"applyfunc"):
        for v in A:
            eq(v)
        return
    if s.factor(A)!=0:
        assert s.simplify(s.expand(A))==0, A

def christ(k,H):
    return [M(5,5,lambda a,b: eta[c,c]*
        (k[a]*H[c,b]+k[b]*H[c,a]-k[c]*H[a,b])/2) for c in axes]

def differential(k,G):
    return M(5,5,lambda a,b:sum(
        k[c]*G[c][a,b]-k[b]*G[c][a,c] for c in axes))

def ricci_mixed(k,H,p,J):
    G,F=christ(k,H),christ(p,J)
    for w,A,D in [(k,H,G),(p,J,F)]:
        eq(A*eta*w-(eta*A).trace()*w/2)
        eq(differential(w,D))
    U,V=eta*H,eta*J
    R=[-sum((U[c,d]*F[d]+V[c,d]*G[d] for d in axes),z)
       for c in axes]
    def quad(A,B):
        return M(5,5,lambda a,b:sum(
            A[c][c,d]*B[d][a,b]-A[c][b,d]*B[d][a,c]
            for c,d in product(axes,repeat=2)))
    Ric=differential(k+p,R)+quad(G,F)+quad(F,G)
    eq(Ric-Ric.T)
    eq((Ric-eta*(eta*Ric).trace()/2)*eta*(k+p))
    return Ric

m,r,a,b=s.symbols('m r a b',positive=True)
k=M([m+r,m+r,a,-I*a,0])
p=M([-r,-r,b,-I*b,0])
q=k+p
for w in (k,p,q):
    eq((w.T*eta*w)[0])
    eq((w.T*T)[0])
u=M([0,-(a+b),m,0,0])
P=u*u.T-(u.T*eta*u)[0]*T*T.T
eq(P*q)
eq((P*eta).trace())
# Scalar Kaluza--Klein polarization delta g = diag(-eta4,2).
H=3*T*T.T-eta
D=ricci_mixed(k,H,p,H)
amp=s.factor((P*D).trace())
print("scalar pair, test with u^2-|u|^2 T^2:",amp)
assert amp!=0
eq(amp-3*(a*r+b*(m+r))**2)
# Pure gauge modes drop out of this projected coupling.
v=M([1,2,3,4,5])
eq((P*ricci_mixed(k,k*v.T+v*k.T,p,H)).trace())
eq((P*ricci_mixed(k,H,p,p*v.T+v*p.T)).trace())
print("linear gauge and mixed Bianchi, pure gauge cancellation OK")

# At a point in the ergoregion choose a real orthonormal frame
# (quotient time, angular space, meridional space, normal, normalized T).
# The spacetime covectors are E^{-T} times the components above.
def lift(name,g):
    t,mer,norm,ang1,ang2=s.eye(5).columnspace()
    def inner(v,w):return s.factor((v.T*g*w)[0])
    def unit(v,sign=1):
        d=s.factor(sign*inner(v,v))
        assert d.is_positive,d
        return (v/s.sqrt(d)).applyfunc(s.factor)
    def orth(v,w):
        return (v-inner(v,w)/inner(w,w)*w).applyfunc(s.factor)
    assert g[0,0].is_positive
    ti=unit(t)
    for first,second in [(ang1,ang2),(ang2,ang1),(ang1+ang2,ang2),
                         (ang1-ang2,ang2)]:
        vt=orth(first,t)
        if inner(vt,vt).is_negative:
            va=orth(orth(second,t),vt)
            break
    else:
        va=orth(ang1,t)
        vt=orth(orth(ang2,t),va)
    E=M.hstack(unit(vt,-1),unit(va),unit(mer),unit(norm),ti)
    eq(E.T*g*E-eta)
    W=(g*E*eta).applyfunc(s.factor)
    eq(W.T*E-s.eye(5))
    spec={m:1,r:1,a:Q(1,40),b:Q(1,50)}
    K,L=W*k.subs(spec),W*p.subs(spec)
    gi=g.inv().applyfunc(s.factor)
    for w in (K,L,K+L):
        eq(w[0])
        eq((w.T*gi*w)[0])
        assert s.im(w[2]).is_negative
    A=(W*H*W.T).applyfunc(s.factor)
    eq(A*gi*K-(gi*A).trace()*K/2)
    eq(A*gi*L-(gi*A).trace()*L/2)
    Z=(E*P.subs(spec)*E.T).applyfunc(s.factor)
    eq(Z*(K+L))
    eq((Z*g).trace())
    probe=(W*D.subs(spec)*W.T).applyfunc(s.factor)
    eq((Z*probe).trace()-amp.subs(spec))
    print(name,"gTT",s.N(g[0,0],10),"pairing",amp.subs(spec),"OK")

def myers_perry(a,b,mu,u,c):
    # u=r^2, c=sin^2(theta)
    rho=u+a*a*(1-c)+b*b*c
    delta=(u+a*a)*(u+b*b)-mu*u
    assert delta>0 and u>(mu-a*a-b*b)/2
    t=M([1,0,0,-a*c,-b*(1-c)])
    return s.diag(-1,rho/(4*c*(1-c)),rho/(4*delta),
                  (u+a*a)*c,(u+b*b)*(1-c))+mu/rho*t*t.T

lift("MP",myers_perry(2,1,10,s.Integer(5),Q(3,4)))
lift("PS",ps.subs({x:Q(-1,3),y:Q(-11,5),l:Q(667,1000),n:Q(1,9)}))
