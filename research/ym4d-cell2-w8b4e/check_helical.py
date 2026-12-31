"""Checks of a change of transfer direction on a periodic helical lattice.
Uses exact binary gauge sums and independent positive finite spin transfers.
No numerical inference about the Wilson mass gap is made.
"""
from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from math import gcd,log1p,exp,sqrt
import numpy as np

def need(ok,*args):
    if not ok:
        raise ArithmeticError(args)

def close(x,y,tol=2.e-10):
    need(np.max(np.abs(x-y))<tol*(1+np.max(np.abs(x))+np.max(np.abs(y))),x,y)

def inverse(p,q):
    h=pow(p,-1,q)
    return h,(h*p-1)//q

def periods():
    count=0
    for t in [2,3,4,9,13,18]:
        for q in range(2,24):
            for p in range(1,q):
                if gcd(p,q)!=1:
                    continue
                h,j=inverse(p,q)
                need(p*h-j*q==1)
                for g in [2,5,7,31]:
                    for u,x in [(0,1),(1,0),(p,q),(2,-3)]:
                        old=np.array([u*t,u*p*g+x*q*g])
                        a,b=-j*u-h*x,p*u+q*x
                        new=np.array([a*q*t+b*h*t,b*g])
                        need(np.array_equal(old,new))
                        need((a*q+b*h)%2==u%2)
                        if q%2==0:
                            need((b-u)%2==0)
                        count+=1
    print(count,"period-lattice basis changes, both parities")

def nullspace(rows,n):
    pivots={}
    for row in rows:
        while row:
            p=row.bit_length()-1
            if p in pivots:
                row^=pivots[p]
            else:
                pivots[p]=row
                break
    basis=[]
    for i in range(n):
        if i in pivots:
            continue
        u=1<<i
        for p in sorted(pivots):
            if (u&pivots[p]).bit_count()%2:
                u|=1<<p
        need(all((r&u).bit_count()%2==0 for r in rows))
        basis.append(u)
    return basis

@lru_cache(maxsize=None)
def gauge(t,i,S,a):
    # Untwisted plus both independent i twists in dimension three.
    # Period vectors (t,0,a), (0,i,0), (0,0,S).
    verts=list(product(range(t),range(i),range(S)))
    edges={(v,k):3*j+k for j,v in enumerate(verts) for k in range(3)}
    def step(v,k):
        r,y,x=v
        A,r=divmod(r+(k==0),t)
        I,y=divmod(y+(k==1),i)
        B,x=divmod(x+(k==2)-A*a,S)
        return (r,y,x),(A,I,B)
    rows=[0]*len(edges)
    f=0
    cochains=[0,0]
    for v in verts:
        for m,n in [(0,1),(0,2),(1,2)]:
            v1,p1=step(v,m);v2,p2=step(v,n)
            w1,h1=step(v1,n);w2,h2=step(v2,m)
            need(w1==w2 and all(p1[d]+h1[d]==p2[d]+h2[d] for d in range(3)))
            for key in [(v,m),(v1,n),(v2,m),(v,n)]:
                rows[edges[key]]^=1<<f
            # Ordered lattice cup product on the two triangles.
            for d,k in enumerate([0,2]):
                if (p1[k]*h1[1]-p2[k]*h2[1])%2:
                    cochains[d]|=1<<f
            f+=1
    H=nullspace(rows,f)
    need(len(H)==len(verts)+2)
    hist=[[0]*(f+1) for _ in range(4)]
    x=0
    for m in range(1<<len(H)):
        if m:
            x^=H[(m&(-m)).bit_length()-1]
        s=(cochains[0]&x).bit_count()%2+2*((cochains[1]&x).bit_count()%2)
        hist[s][x.bit_count()]+=1
    return tuple(tuple(sum((-1)**((s&j).bit_count())*hist[s][d] for s in range(4))
                       for d in range(f+1)) for j in range(4))

def gauge_checks():
    n=0; error=0
    for t,i,q,g in [(2,2,2,2),(3,2,2,1),(2,2,3,1),(2,1,3,2),
                    (2,2,4,1),(2,1,6,1),(3,1,5,1),(2,1,8,1)]:
        for p in range(1,q):
            if gcd(p,q)>1:
                continue
            h,j=inverse(p,q)
            M=gauge(t,i,q*g,p*g)
            N=gauge(g,i,q*t,h*t)
            for k in range(4):
                A=k%2;B=k//2
                new=(A*h-B*j)%2+2*((A*q-B*p)%2)
                need(M[k]==N[new],t,i,q,g,p,k,new)
                n+=1
            if q%2==0:
                need(M[1]==N[1])
            elif M[1]!=N[1]:
                error+=1
    need(error>0)
    print(n,"exact three-dimensional gauge polynomials. Wrong parity failed",error,"times")

def transfer(S,b):
    X=np.array(list(product([-1.,1.],repeat=S)))
    v=np.sum(X*np.roll(X,-1,axis=1),axis=1)
    T=np.exp(b*(X@X.T+.5*(v[:,None]+v[None,:])))
    return T

def heat(T,S,t,a):
    val,vec=np.linalg.eigh(T)
    need(min(val)>-1.e-8)
    val=np.maximum(val,0.)
    rot=np.arange(2**S).reshape([2]*S).transpose(np.roll(np.arange(S),a)).ravel()
    coeff=(vec*vec[rot]).sum(axis=0)
    need(abs(coeff[-1]-1)<1.e-10)
    r=(val[:-1]/val[-1])**t
    X=r.sum()
    Y=r@coeff[:-1]
    return t*np.log(val[-1])+np.log1p(Y),X,Y

def spin_checks():
    n=0;wrong=0;neg=0
    for t,S,b in product([2,3,4],[4,6,8],[.08,.28,.64]):
        T=transfer(S,b)
        for a in range(1,S):
            g=gcd(S,a);q=S//g
            if q*t>8 or g<2:
                continue
            h,_=inverse(a//g,q)
            P,X,Y=heat(T,S,t,a)
            U=transfer(q*t,b)
            P2,A,B=heat(U,q*t,g,h*t)
            close(P,P2)
            need(abs(Y)<=X+1.e-10 and abs(B)<=A+1.e-10)
            # Comparing normalized signed excitation sums without
            # subtracting the Perron pressures is generally false.
            wrong+=int(abs(Y-B)>.001)
            neg+=int(Y<0 or B<0)
            n+=1
    need(wrong>0)
    print(n,"spin transfer comparisons. Wrong normalization failed",wrong,"times",neg,"negative")

def residues():
    rng=np.random.default_rng(127479)
    for N in [2,4,8,16,32,128]:
        A=rng.exponential(size=N)
        Z=np.fft.fft(A)
        close(A,np.fft.ifft(Z).real)
        need(max(A)<=(np.abs(Z).sum()/N)*(1+1.e-12))
        # Equal weight on all residues kills all nontrivial tests.
        B=np.ones(N)
        close(np.fft.fft(B)[1:],0.)
        # Controlling only the half shift permits a two-level spectrum.
        if N>2:
            A=np.zeros(N)
            A[:2]=1.
            Y=np.fft.fft(A)
            need(abs(Y[N//2])==0 and abs(Y[1])>1)
    for j in range(1,20):
        q=2**j
        for n in [1,q-1]:
            u=F(n,q)
            g=F(2,q)
            for v in [F(1,3*q),F(1,2*q),F(2,3*q)]:
                d=min(g,q*v,F(1))
                need(d>v)
    print("finite Fourier inversion, two-state foil, and positive-width time intervals")

def dyadic_tests():
    rng=np.random.default_rng(7151109)
    n=0
    for a in [.05,.02,.005,.001,5.e-6,5.e-12,1.e-20,1.e-120]:
        # A is the scaled defect at half time on the original cube.
        # The loose recurrence is bounded by a fixed quadratic at zero.
        b=0.
        for i in range(4):
            from math import expm1
            S=expm1(2*(2**i)*(a+b/2))
            b+=2**(-i)*S*S
        if a<=.001:
            need(b<100*a*a,b,a)
    for k in range(400):
        M=int(rng.integers(1,1000))
        z=rng.uniform(1,200)
        v=np.exp(-z-rng.uniform(.1,6.,size=M))
        S=v.sum()
        X=np.dot(v,v)
        D=log1p(S)-log1p(X)/2
        need(.5*log1p(S)<=D*(1+1.e-12) and D<=S*(1+1.e-12))
        need(v.max()**2 >= (X/S)**2*(1-1.e-12))
        if S<.001:
            need(abs(D/S-1)<2*S+1.e-12)
        n+=1
    # An integer spectrum on a single spatial torus needs arbitrarily
    # many modes only when arbitrarily many residue tests apply.
    for m in [1,2,4,8,16,32,64,256,512]:
        a=exp(-40)
        X=m*a*a
        S=m*a
        close((X/S)**2,a*a,1.e-43)
        close(S/sqrt(X),sqrt(m))
        Z=np.fft.fft(np.ones(m))
        if m>1:
            close(Z[1:],0.)
        need(abs(np.fft.fft(np.r_[np.ones(m),np.zeros(m)])[1])>.5)
    # A local, all-axis product of independent one-dimensional transfer
    # models has an L^3 momentum degeneracy in each direction.
    for L in [8,16,32,64,128,256]:
        E=.7
        M=(2*L)**3
        s=exp(-E*L)
        d=M*(log1p(s)-.5*log1p(s*s))
        close(d/(M*s),1.,2*s)
        for q in [2,4,8]:
            # The spatial shift splits M identical chains into M/q
            # independent orbits of q runs. The tilted trace contains
            # no isolated single-particle term.
            need(M%q==0)
            logz=(M//q)*log1p(s**q)
            need(logz<=M*s*s)
        n+=1
    for s in [1,2]:
        for k in range(1,100):
            q=2**k
            y=F(1,q)
            for v in [F(3,5*q),F(4,5*q)]:
                need(v<y and min(F(s,q),q*v,1)>=y)
                need(q*v<=2 and F(2*s,q)<=2)
    print(n,"heat checks, quadratic recurrence and local chain model")

if __name__=='__main__':
    periods()
    gauge_checks()
    spin_checks()
    residues()
    dyadic_tests()
