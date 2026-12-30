"""Finite checks for simultaneous winding observables.
Exact group, combinatorial and extremal tests use the standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from random import Random

def require(x,*msg):
    if not x:
        raise ArithmeticError(msg)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def cross(a,b):
    l,m,n=a
    x,y,z=b
    return (m*z-n*y,n*x-l*z,l*y-m*x)

def qprod(a,b):
    u,v=a[1:],b[1:]
    return (a[0]*b[0]-dot(u,v),
            *(a[0]*y+b[0]*x+t for x,y,t in zip(u,v,cross(u,v),strict=True)))

def obs(q):
    a,b,c=(p[0] for p in q)
    i,j,k=(p[1:] for p in q)
    u,v,w=dot(i,j),dot(j,k),dot(i,k)
    T=dot(cross(i,j),k)
    require(a*b-qprod(q[0],q[1])[0]==u)
    require(a*b*c-c*u-b*w-a*v-qprod(qprod(q[0],q[1]),q[2])[0]==T)
    require(T*T==(1-a*a)*(1-b*b)*(1-c*c)+2*u*v*w
            -(1-a*a)*v*v-(1-b*b)*w*w-(1-c*c)*u*u)
    require(a*a+b*b+c*c+2*(u*u+v*v+w*w)+T*T>=1)
    return a,b,c,u,v,w,T

def flip(o,s):
    a,b,c,u,v,w,t=o
    i,j,k=s
    return (i*a,j*b,k*c,i*j*u,j*k*v,i*k*w,i*j*k*t)

def rot(o):
    a,b,c,u,v,w,t=o
    return b,c,a,v,w,u,t

def stab(q):
    o=obs(q)
    G=list(product([-1,1],repeat=3))
    orbit={flip(o,s) for s in G}
    fixed=[s for s in G if flip(o,s)==o]
    require(len(fixed)<=4 and len(fixed)*len(orbit)==8)
    require(sum(s.count(-1)==1 for s in fixed)<=2)
    commuting=all(qprod(a,b)==qprod(b,a) for a,b in combinations(q,2))
    if commuting:
        require(len(fixed)<=2)
    if any(o[:3]):
        total=orbit|set(map(rot,orbit))|{rot(rot(u)) for u in orbit}
        require(len(total)>=(8 if commuting else 6))
    return len(fixed)

def small_groups():
    Q8=[tuple(s*int(j==i) for j in range(4)) for s in [1,-1] for i in range(4)]
    h=Counter()
    for q in product(Q8,repeat=3):
        h[stab(q)]+=1
    I,i,j,k=Q8[:4]
    # All three single and pair traces vanish, leaving the triple.
    require(obs([i,j,k])==(0,0,0,0,0,0,1))
    require(stab([I,i,j])==4)
    # Finite classical identity transfer on six configurations.
    ex=[(d,s) for d in range(3) for s in [1,-1]]
    values=[tuple(int(a==d)*s for a in range(3)) for d,s in ex]
    require(len(set(values))==6 and all(sum(p*p for p in v)==1 for v in values))
    for d in range(3):
        V=Q(sum(v[d]**2 for v in values),6)
        odd=Q(sum(1 for a,s in ex if a==d and s==-1),6)
        require(V==2*odd==Q(1,3))
    rng=Random(6060)
    def randomq():
        x=[rng.randrange(-4,5) for _ in range(3)]
        s=dot(x,x)
        return (Q(1-s,1+s),*(Q(2*u,1+s) for u in x))
    for _ in range(600):
        q=[randomq() for _ in range(3)]
        stab(q)
    print("512 Q8 and 600 rational triples, stabilizer histogram",dict(h))

def short_window():
    # States 0=central, 1=traceless, 2=other in a commuting quadruple.
    for state in product(range(3),repeat=4):
        K=sum(s!=0 for s in state)
        T=state.count(1)
        A=sum(state[i]==1 and all(state[j]==0 for j in range(4) if j!=i and j!=t)
              for t,i in permutations(range(4),2))
        require(A==(3*T if K==1 else T if K==2 else 0))
        b=int(K==T==1)
        d=int(K==1 and T==0)
        a=int(K==0)
        # 13 A <= 36 + 3 (b - 12a - 3d). Uniform distributions
        # obeying E[b] <= E[12a+3d] thus have E[A]<=36/13.
        require(13*A<=36+3*(b-12*a-3*d))
    # Equality witness. Conditional on all other coordinates central,
    # a trace has second moment one quarter.
    require(Q(1,13)/(Q(1,13)+Q(3,13))==Q(1,4))
    require(Q(3*12,13)/12==Q(3,13) and (1-Q(3,13))/2==Q(5,13))
    print("81 four-winding patterns and conditional moment witness passed")

def geometric(m,L):
    # Common set with all three transverse-coordinate projections bijective.
    S=[(a,b,(-a-b)%m) for a,b in product(range(m),repeat=2)]
    support=[set() for _ in range(3)]
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        require(len({(x[j],x[k]) for x in S})==m*m)
        d=L-3*m
        M=d//m
        blocks=[(None,2*m)]+[(2*m+r*m, (3+r)*m if r<M-1 else L-m)
                              for r in range(M)]+[(L-m,None)]
        last=set()
        for lo,hi in blocks:
            current=Counter()
            n=0
            turns=range(lo+1 if lo is not None else m,
                        hi if hi is not None else L)
            for a,b,h in product(S,S,turns):
                n+=1
                x=list(a)
                x[i]=lo if lo is not None else a[i]
                final=hi if hi is not None else L+b[i]
                path=[]
                for ax,dest in ((i,h),(j,b[j]),(k,b[k]),(i,final)):
                    while x[ax]!=dest:
                        delta=1 if x[ax]<dest else -1
                        if delta<0:
                            x[ax]-=1
                        path.append((tuple(c%L for c in x),ax))
                        if delta>0:
                            x[ax]+=1
                require(len(set(path))==len(path) and len(path)<=4*m)
                current.update(path)
            require(max(current.values())*m*m<=2*n)
            require(last.isdisjoint(current))
            last.update(current)
            support[i].update(current)
    require(all(x.isdisjoint(y) for x,y in combinations(support,2)))
    # Degenerate common set with constant first coordinate has only m
    # possible transverse choices for the last two axial directions.
    bad=[(0,j,k) for j,k in product(range(m),repeat=2)]
    require(len({(a,b) for a,b,c in bad})==m)


def affinity():
    rng=Random(139)
    for _ in range(120):
        N=6
        U=[[rng.randrange(11) for _ in range(5)] for _ in range(N)]
        P=list(product(range(N),repeat=2))
        K={(i,j):dot(U[i],U[j])+dot(U[i^1],U[j^1]) for i,j in P}
        f=[rng.randrange(-4,5) for _ in range(N)]
        Z=sum(t*t for t in K.values())
        r=Q(sum(K[i,j]*K[i^1,j] for i,j in P),Z)
        E=Q(sum(K[i,j]**2*(f[i]-f[j])**2 for i,j in P),Z)
        for eps in [1,2,3,4]:
            p=Q(sum(K[i,j]**2 for i,j in P if abs(f[i]-f[i^1])<=eps),Z)
            require(max(r-p,0)**2*eps**2<=4*E)
    # The sharp prefactor two cannot be replaced by one.
    # K=[[10,1],[1,10]], f=(1,-1), C swaps states, no small-delta event.
    r,e=Q(20,101),Q(4,101)
    require(r*r*Q(19,10)**2>e)
    print("480 rational two-kernel comparisons, unit-prefactor test failed as expected")

if __name__=="__main__":
    affinity()
    small_groups()
    short_window()
    for m in range(2,6):
        for L in (4*m,5*m+1,8*m-1):
            geometric(m,L)
    print("12 common-site layouts and failed constant-coordinate layout checked")
    print("TRIPLE_CHECKS_OK")
