"""Tests of past-dependent interpolated gauges and Haar maps."""
from functools import lru_cache
from itertools import product,combinations
from math import log,sqrt,ceil,exp
import numpy as np
from line_lab import su, star, norm, inner
from check_tree import color

rng=np.random.default_rng(82104)
I=np.eye(2,dtype=complex)


def ck(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def near(t):
    q=rng.normal(size=4)*t
    q[0]=1.
    return su(q)


def dist(X,Y=I):
    return min(norm(X-Y),norm(X+Y))


def move(x,i,m):
    t=list(x)
    t[i]+=m
    return tuple(t)


def interpolation(V):
    P=V[0]
    z=sum(U if inner(P,U)>=0 else -U for U in V)
    if norm(z)==0:
        return P
    return z/norm(z)


def parents(x,m,past=True):
    A=[]
    for i,u in enumerate(x):
        h=u-2*m if i==0 and past else u
        A.append((h-m,h+m) if (u//m)%2 else (h,))
    return list(product(*A))


class Frame:
    def __init__(self,U,N,M,T,lag=True):
        self.U=U
        self.n=N
        self.m=M
        self.t=T
        self.lag=lag
        self.birth=-4*M
        self.used=-1000*M

    @lru_cache(None)
    def line(self,x,i,m):
        if m==1:
            self.used=max(self.used,x[0])
            return self.U[x,i]
        a=m//2
        return self.line(x,i,a)@self.line(move(x,i,a),i,a)

    def path(self,x,y,m):
        v=I
        for i in (1,2,3,0):
            while x[i]<y[i]:
                v=v@self.line(x,i,m)
                x=move(x,i,m)
            while x[i]>y[i]:
                x=move(x,i,-m)
                v=v@star(self.line(x,i,m))
        ck(x==y)
        return v

    @lru_cache(None)
    def exterior(self,x,m):
        t=self.birth
        ck(x[0]==t)
        if m==self.n:
            return self.path((t,0,0,0),x,m)
        V=[self.exterior(y,2*m)@self.path(y,x,m) for y in parents(x,m,False)]
        return interpolation(V)

    @lru_cache(None)
    def value(self,x,m):
        if m==self.m:
            y=(self.birth,)+x[1:]
            return self.exterior(y,self.m)@self.path(y,x,self.m)
        V=[self.value(y,2*m)@self.path(y,x,m) for y in parents(x,m,self.lag)]
        return interpolation(V)

    def err(self,x,i,m):
        return dist(self.value(x,m)@self.line(x,i,m),self.value(move(x,i,m),m))

    def check_edge(self,x,i,m):
        y=move(x,i,m)
        lo=min(x,y)
        P=parents(x,m)+parents(y,m)
        bounds=[(min(q),max(q)) for q in zip(*P)]
        def sites(B,r):
            return product(*(range(a,b+1,r) for a,b in B))
        def valid(z,B):
            return all(a<=v<=b for v,(a,b) in zip(z,B))
        d=max([0]+[self.err(a,j,2*m) for a in sites(bounds,2*m) for j in range(4)
                 if valid(move(a,j,2*m),bounds)])
        H=[(min(q),max(q)) for q in zip(*P,x,y)]
        e=0.
        for a in sites(H,m):
            for j,k in combinations(range(4),2):
                if valid(move(move(a,j,m),k,m),H):
                    e=max(e,dist(self.line(a,j,m)@self.line(move(a,j,m),k,m),
                                 self.line(a,k,m)@self.line(move(a,k,m),j,m)))
        v=self.err(lo,i,m)
        if max(d,e)<1/1024:
            ck(v<=(17/32)*d+11*e+1.e-11,x,i,v,d,e)
        return v,d,e


def setup(N,M,T,mag):
    pts=[(t,)+x for t in range(-4*M,T+1) for x in product(range(N+1),repeat=3)]
    # Include references one step ahead on the terminal slice.
    g={x:su(rng.normal(size=4)) for x in pts}
    U={}
    for x in pts:
        for i in range(4):
            y=move(x,i,1)
            if y in g:
                U[x,i]=rng.choice((-1.,1.))*g[x]@near(mag)@star(g[y])
    return U


def check_frames():
    N=8
    M=4
    T=2
    U=setup(N,M,T,1.e-6)
    C=Frame(U,N,M,T)
    phases={e:rng.choice((-1,1)) for e in U}
    W={e:phases[e]*u for e,u in U.items()}
    D=Frame(W,N,M,T)
    tested=0
    for t in range(T+1):
        for a in product(range(3,6),repeat=3):
            x=(t,)+a
            h=C.value(x,1)
            ck(dist(h,D.value(x,1))<1.e-10)
            for i in range(4):
                if i==0 and t==T:
                    continue
                v,d,e=C.check_edge(x,i,1)
                ck(max(v,d,e)<1/1024)
                tested+=1
    ck(C.used<=T)
    A=Frame(U,N,M,T)
    for t in range(T+1):
        for x in product(range(N+1),repeat=3):
            A.value((t,)+x,1)
        ck(A.used<t,t,A.used)
    # Removing the temporal lag accesses a future input.
    F=Frame(U,N,M,T,lag=False)
    F.value((0,3,3,3),1)
    ck(F.used>=0,F.used)
    # Sign-aligned averages avoid a spurious pole.
    ck(dist(interpolation([I,-I]),I)<1.e-12 and norm(I-I)==0)
    print(tested,"local recurrence checks, sign gauges and future-dependency foil passed")
    for X in (A,C,D,F):
        X.line.cache_clear()
        X.exterior.cache_clear()
        X.value.cache_clear()


def inverse():
    M=N=4
    T=2
    U=setup(N,M,T,1.)
    a={e:rng.uniform(-1.5,1.5) for e in U if 0<=e[0][0]<T and e[1] in (0,1)}
    def rotate(W,s,recover):
        H=Frame(W,N,M,T)
        V=W.copy()
        for t in range(T):
            if recover:
                H=Frame(V,N,M,T)
            for e,theta in a.items():
                x,i=e
                if x[0]!=t:
                    continue
                h=H.value(x,1)
                V[e]=star(h)@color(s*theta)@h@W[e]
                ck(H.used<t,H.used,t)
        return V
    V=rotate(U,1,False)
    B=rotate(V,-1,True)
    wrong=rotate(V,-1,False)
    err=max(norm(B[e]-U[e]) for e in U)
    foil=max(norm(wrong[e]-U[e]) for e in U)
    ck(err<1.e-10 and foil>.01,err,foil)
    ck(abs(sum(norm(V[e]-U[e])**2 for e in a)
           -sum(4*np.sin(t/2)**2 for t in a.values()))<1.e-8)
    print("sequential inverse and single-pass error",err,foil)


def schedules():
    q=17/32
    ck(q*sqrt(2)<1 and q**(2/3)<2**(-.5))
    for j in range(8,513):
        J=ceil(2*j/3)
        b=2.**j
        ck(q**J*sqrt(b)<1)
        w=sum((sqrt(2)*q)**l for l in range(J))
        ck(w<5)
        # Subdivision of a spatial cube charges 1/side per site.
        # A failed test at spacing m has (side/m)^3 possible locations.
        h=sum(2**(3*i)*exp(-(2.**i)) for i in range(32))
        ck(h<6)
    # A useful exponent margin in a synthetic preasymptotic schedule.
    for j in (12,24,48,96,192):
        B=2.**j
        R=2.**ceil(2*j/3)
        ratio=B/R
        s=sum(2.**k*exp(-ratio*2.**k) for k in range(30))
        ck(s*ratio<2.)
    print("505 scale and adaptive boundary checks passed")


def partial_grid():
    # Partition a cyclic spatial slice by assignments to covered root
    # boxes. Each full box has dyadic grids. The last may overlap.
    for L in (25,32,48,53,75):
        B=8
        def root(x):
            return tuple(u//B for u in x)
        starts=list(range(0,L,B))
        ck((L-1)//B<len(starts))
        # A rejected box of side a introduces at most 3 a^2 new
        # internal spatial separations, even if it is clipped.
        for a in (2,4,8):
            for _ in range(30):
                heights=rng.integers(1,a+1,size=3)
                edges=0
                for x in product(*(range(t) for t in heights)):
                    for i,u in enumerate(x):
                        if u+1<heights[i] and u<a//2<=u+1:
                            edges+=1
                ck(edges<=3*a*a)
        # Count root-seam edges in a full slice by 1D counting.
        changes=sum(root((j,))!=root(((j+1)%L,)) for j in range(L))
        ck(changes==len(starts) and changes/L<=2/B)
    # Test the spatial shell charge and the geometric summation.
    q=17/32
    for J in range(3,160):
        b=2.**J
        K=ceil(2*J/3)
        M=2.**K
        ck(b*b/M**3<=1.)
        h=(1+log(b))
        s=sum(2.**j*(q/sqrt(2))**j for j in range(K))
        ck(s<5)
        for k in range(K,J+1):
            m=2.**k
            v=sum((2.**j)**2/m**3 for j in range(k,J+1))
            ck(v<=2*b*b/m**3)
        w=sum(t**3*exp(-t) for t in (2.**j for j in range(J-K+1)))
        ck(w<6.)
    print("clipped spatial roots and 157 exponential charge budgets passed")


if __name__=="__main__":
    check_frames()
    inverse()
    schedules()
    partial_grid()
