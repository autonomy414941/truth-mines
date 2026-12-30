"""Exact clover jet, chiral projections and the sharp centered point test.
Uses only standard Python. The two torus fixtures are linear face arrays
obeying sharing and all divergence equations, not Wilson stationary links.
"""
from fractions import Fraction as Q
from itertools import combinations,product,permutations
from random import Random
from functools import lru_cache
def need(v):
    if not v:raise ArithmeticError
I=range(4)
P=list(combinations(I,2))
C=list(combinations(I,3))
Z=(0,0,0)
def add(*a):return tuple(map(sum,zip(*a)))
def mul(k,a):return tuple(k*t for t in a)
def sub(a,b):return add(a,mul(-1,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm(v):return dot(v,v)
def rot(i,d,v):
    x,y,z=v
    if i==0:return x,-d*z,d*y
    if i==1:return d*z,y,-d*x
    return v
def move(x,i,d,L=None):
    t=x[i]+d
    if L:t%=L[i]
    return x[:i]+(t,)+x[i+1:]
def cyclic(i,j,k):
    return [(i,j,k),(j,k,i),(k,i,j)]
def sign(s):
    return (-1)**sum(i>j for i,j in combinations(s,2))
def proj(X,h):
    Y={}
    for i,j in P:
        k,l=sorted(set(I)-{i,j})
        Y[i,j]=mul(Q(1,2),add(X[i,j],mul(h*sign((i,j,k,l)),X[k,l])))
    return Y
def pairing(X,Y):return sum(dot(X[t],Y[t])for t in P)
def torus(seed,L):
    rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    # Two triples with flat transport in each, and noncommuting normals.
    # Start from a vector at each positively based three-cell.
    M={t:{x:tuple(rng.randint(-3,3)for j in range(3))for x in X}for t in [(0,2,3),(1,2,3)]}
    def T(F,x,i,d):return rot(i,d,F[move(x,i,d,L)])
    F={(i,j):{x:Z for x in X}for i in I for j in I if i!=j}
    for t,H in M.items():
        for i,j,k in cyclic(*t):
            for x in X:
                F[i,j][x]=add(F[i,j][x],sub(H[x],T(H,x,k,-1)))
                F[j,i][x]=mul(-1,F[i,j][x])
    @lru_cache(None)
    def V(x,i,j,s,t):
        if s<0:return rot(i,-1,V(move(x,i,-1,L),i,j,1,t))
        if t<0:return rot(j,-1,V(move(x,j,-1,L),i,j,s,1))
        return F[i,j][x]
    A={};u={};f={}
    for i,j in permutations(I,2):
        for G,w in [(A,lambda s,t:1),(u,lambda s,t:s),(f,lambda s,t:s*t)]:
            G[i,j]={x:mul(Q(1,4),add(*(mul(w(s,t),V(x,i,j,s,t))for s,t in product([-1,1],repeat=2))))for x in X}
    Ttot=Rtot=comm=ks=delta=0

    for x in X:
        def grad(G,i):return mul(Q(1,2),sub(T(G,x,i,1),T(G,x,i,-1)))
        def Qop(G,i):return sub(G[x],mul(Q(1,2),add(T(G,x,i,1),T(G,x,i,-1))))
        def eng(G,i):return sum(norm(sub(T(G,x,i,r),G[x]))for r in [-1,1])/2
        for j in I:
            for G in (u,f):need(add(*(G[i,j][x]for i in I if i!=j))==Z)
        for i,j in permutations(I,2):
            need(grad(A[i,j],i)==sub(mul(2,u[i,j][x]),Qop(u[i,j],i)))
            need(Qop(A[i,j],i)==mul(-1,grad(u[i,j],i)))
        B0=sum(norm(add(*(grad(A[j,k],i)for i,j,k in cyclic(*t))))for t in C)
        B1=0;S=0;Zc=0;Zn=0
        for i,j,k in permutations(I,3):
            w=grad(u[i,j],k);v=Qop(u[i,j],k);h=Qop(A[j,k],i)
            Zc+=norm(w);Zn+=norm(v)
            if j<k:
                S+=norm(h)
                B1+=norm(add(mul(-1,h),w,mul(-1,grad(u[i,k],j))))
        J0=sum(norm(grad(A[i,j],k))for i,j in P for k in I)
        Df=sum(eng(f[i,j],k)for i,j in P for k in I)
        D=sum(eng(A[i,j],k)+eng(u[i,j],k)+eng(u[j,i],k)+eng(f[i,j],k)for i,j in P for k in I)
        nu=sum(norm(Qop(u[i,j],i))for i,j in permutations(I,2))
        Lc=sum(norm(grad(u[i,j],i))for i,j in permutations(I,2))
        Zp=sum(eng(u[i,j],j)for i,j in permutations(I,2))
        need(D==J0+S+2*Lc+nu+Zc+Zn+Df+Zp and 2*Zn>=nu)
        K=sum(norm(add(*(grad(A[i,j],i)for i in I if i!=j)))for j in I)
        need(K<=3*nu)
        ks+=K-nu-Zn
        for i,j,k in permutations(I,3):
            def op(v,l):return {y:sub(v[y],mul(Q(1,2),add(T(v,y,l,1),T(v,y,l,-1))))for y in X}
            comm+=dot(u[i,j][x],sub(Qop(op(u[k,j],k),i),Qop(op(u[k,j],i),k)))
            delta+=norm(sub(Qop(u[i,j],k),Qop(u[k,j],i)))/2
        R=R0=0
        for e in [-1,1]:
            X0=proj({p:A[p][x]for p in P},e);H=pairing(X0,X0)
            if H:
                for k in I:
                    V0=proj({p:grad(A[p],k)for p in P},e)
                    R0+=pairing(X0,V0)**2/H
                    for r in [-1,1]:
                        DX=proj({p:sub(T(A[p],x,k,r),A[p][x])for p in P},e)
                        R+=pairing(X0,DX)**2/(2*H)
        need(R<=R0+S+Lc)
        for j in [750,761,790,800,830]:
            a=Q(j,1000);c=a*(1-a)/(3*a-2)
            need(R0<=a*J0+c*(K+B0))
            need((1-a)*S<=a*Zc+c*B1)
            need(R<=a*(D-Df-Zp)+c*(B0+B1)-(2*a-1)*Lc+max(2*c-a,0)*(K-nu-Zn))
        Ttot+=D;Rtot+=R
    need(ks==comm-delta and 0<Rtot<Ttot)
    print("linear",seed,L,"sites",len(X),"comm",comm,"skew",delta)
def sharp():
    def h(x):
        return x[0]+Q(5,24)*(2*x[0]**2-x[1]**2-x[2]**2)+sum(Q(t**4-t*t,36)for t in x)-sum(Q(a*a*b*b,12)for a,b in combinations(x,2))
    def v(x,i,t):return t*(h(move(x,i,t))-h(x))
    def a(x,i):return (v(x,i,1)+v(x,i,-1))/2
    def u(x,i):return (v(x,i,1)-v(x,i,-1))/2
    o=(0,0,0)
    for x in product(range(-3,4),repeat=3):
        need(sum(u(x,i)for i in range(3))==0)
    D=R=0
    for k,r in product(range(3),[-1,1]):
        y=move(o,k,r)
        D+=sum((v(y,i,t)-v(o,i,t))**2 for i,t in product(range(3),[-1,1]))/4
        R+=(a(y,0)-a(o,0))**2/2
    need(R==1 and D==Q(5,4))
    print("Maxwell",R,D,"ratio",R/D)
if __name__=='__main__':
    sharp()
    torus(123,(3,3,2,2));torus(4,(2,2,3,3))
