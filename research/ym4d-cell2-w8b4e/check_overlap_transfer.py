"""Checks for odd/even semigroup overlap on a shifted slice.

Finite reversible chains include slow modes untouched by the shift.
The numerical kernels below are normalized with respect to the
stationary probability. No four-dimensional sampling is used.
"""
from math import ceil, exp, log, log1p, prod
from fractions import Fraction as Q
from itertools import product
import numpy as np


def need(ok,*msg):
    if not ok:
        raise ArithmeticError(msg)


def near(a,b):
    need(np.allclose(a,b,atol=3.e-11,rtol=3.e-11),np.max(abs(a-b)))


def pwr(a,t):
    return np.linalg.matrix_power(a,t)


def chain(n,l,dim,rng):
    # Direct product of a reflection-equivariant kernel and a random
    # reversible one. The first coordinate can mix extremely slowly
    # in the shift-even space.
    def step(length,rate,reflection):
        a=rng.uniform(.1,1.,size=(length,length))
        A=a@a.T
        if reflection:
            A=A+A[::-1,::-1]
        pi=A.sum(axis=1)
        pi/=sum(pi)
        P=A/A.sum(axis=1)[:,None]
        return (1-rate)*np.eye(length)+rate*P,pi
    A,pi=step(l,1.e-4/n,False)
    C,mu=step(dim,rng.uniform(.2,7)/n,True)
    P=np.kron(A,C)
    m=np.kron(pi,mu)
    q=np.arange(len(m)).reshape(l,dim)[:,::-1].ravel()
    near(P[np.ix_(q,q)],P)
    near(m[q],m)
    near(m@P,m)
    v=P*np.sqrt(m[:,None]/m[None,:])
    near(v,v.T)
    need(min(np.linalg.eigvalsh(v))>0)
    E=(np.eye(len(q))-np.eye(len(q))[q])/2
    rare=np.linalg.eigvalsh(E@v@E)[-1]
    return P,m,q,rare


def finite_models():
    rng=np.random.default_rng(433139)
    count=0
    par=[0,0]
    worst=0.
    for n,l,k in product([20,21,30,31,60,61],[2,3],[2,4,9]):
        P,mu,H,lam=chain(n,l,k,rng)
        d=(n*3)//8
        R=n-2*d
        K=pwr(P,d)/mu
        diag=(K*K)@mu
        near(diag,np.diag(pwr(P,2*d))/mu)
        near(diag,diag[H])
        S=pwr(P,n)/mu
        vals=S[np.arange(len(H)),H]
        for i,b in enumerate(diag):
            f=np.minimum(K[i],2*b)
            need(f@mu>=.5 and (f*f)@mu<=b+1.e-9)
            g=f[H]
            ends=[(pwr(P,j)@f,pwr(P,j+R%2)@g) for j in range(R//2+1)]
            overlap=np.array([np.minimum(F,G)@mu for F,G in ends])
            data=np.array([(F*G)@mu for F,G in ends])
            need(min(np.diff(overlap))>=-1.e-11)
            need(np.max(data-2*b*overlap)<1.e-10)
            need(data[-1]<=vals[i]+1.e-10)
            need(overlap[-1]**2<=vals[i]+1.e-10)
            need(np.max(data)<=2*b*np.sqrt(vals[i])+1.e-10)
            for j,v in enumerate(data):
                near((f*mu)@(pwr(P,2*j+R%2)@g),v)
            rho=-n*log(lam)
            X=max(1.,log(8*b)/rho)
            # Integer above the real long time, checked via actual powers.
            L=ceil(n*X)
            direct=(f*mu)@(pwr(P,L)@g)
            need(direct>=.125-1.e-10)
            worst=max(worst,np.max(data)/(2*b*np.sqrt(vals[i])))
            count+=1
            par[R%2]+=1
    print(count,"reversible shifted sites by parity",par,"largest short/upper",worst)


def interpolation():
    trials=0
    for n in [4000,10001,20002]:
        for eta in map(Q,[".12",".4",".7"]):
            for N in [2,3,5,11,18,47,80]:
                if n*eta<8*N:
                    continue
                # Round UP to the required parity.
                j0=n%2
                y=[]
                for j in range(N):
                    u=n*eta*(Q(1,4)+Q(j,2*N))
                    p=j0+2*ceil((u-j0)/2)
                    y.append(Q(p,n))
                need(y[0]>=eta/4 and y[-1]<=3*eta/4)
                need(min(b-a for a,b in zip(y,y[1:]))>=eta/(4*N))
                B=sum(prod((a+b)/abs(a-b) for b in y if b!=a) for a in y)
                need(B<=64**N)
                for X in [1,3,10,50]:
                    need(float(prod((X-a)/(X+a) for a in y))
                         <=exp(-N*float(eta)/(2*X))*(1+1.e-12))
                trials+=1
    print(trials,"exact parity grids, interpolation budgets and long-time discounts")


def foils():
    # A two-state slow interchange has bounded heat at every time.
    # Without an odd-space gap the shifted density tends to zero.
    for n in [64,256,1024]:
        x=1/n**2
        P=np.array([[1-x,x],[x,1-x]])
        need(np.trace(pwr(P,n//4))<=2)
        need(2*pwr(P,n)[0,1]<2/n)
    # If only the full gap is tested, a bounded heat bound is still
    # essential here. Products of many fixed-rate swapped bits have
    # exponentially small shifted density, at fixed scaled gap.
    for k in [10,100,1000]:
        n=64
        lam=exp(-1/n)
        logR=k*log1p(lam**(n//2))
        logH=k*log1p(-lam**n)
        need(logR>.47*k and logH<-.45*k)
    # Small overlap alone need not bound the product before truncation:
    # two densities may have very high common values on a very small set.
    for r in [10,50,1000]:
        mu=np.array([1-1/r**2,1/r**2])/2
        mu=np.r_[mu,mu]
        f=np.array([0.,r,2/(1+1/r),r])
        g=np.roll(f,2)
        near(f@mu,1.)
        near(np.minimum(f,g)@mu,1/r)
        near((f*g)@mu,1.)
        need((f*f)@mu<3.)
    print("slow odd sectors, unbounded heat and untruncated-product foils")



def probabilities():
    count=0
    for v,x,y,w in product(range(3,31),range(3,14),range(3,14),range(3,14)):
        if x>v or y>v or w>v or v-3*x+3*y-w<0:
            continue
        z=Q(v,3)
        q=Q(x+2*y+w,v+3*x+3*y+w)
        a=(z+11)/(6*(z+3))
        b=4/(z+7)
        need(q>=min(a,b))
        count+=1
    for z in [Q(1),Q(5,4),Q(2),Q(5),Q(6),Q(194),Q(195)]:
        x=(z+2)/3 if z<=5 else 1
        q=(x+3)/(z+3*x+4)
        need(q==min((z+11)/(6*(z+3)),4/(z+7)))
        need(z-3*x+2>=0 and z-x>=0 and z+x-2>=0 and x>=1)
    need(Q(4,201)>Q(1981,100000)>Q(4,202))
    # A large heat bound alone does not imply the stronger branch.
    need(Q(4,13)<Q(17,54))
    # Without the triple-twist inequality the first branch fails.
    need(Q(2+3,2+6+4)<Q(13,30))
    print(count,"sector comparisons, both exact cases and two failed extensions")


if __name__=="__main__":
    finite_models()
    interpolation()
    foils()
    probabilities()
