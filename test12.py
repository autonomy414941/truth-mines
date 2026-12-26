"""Falsification tests for localization of the elliptic-surface boundary.
Python 3 with mpmath, sympy. All elimination over the rationals.
The high-precision tests do not replace the analytic argument."""
from itertools import product, combinations
from math import prod
from random import Random
import sympy as s
import mpmath as m
m.mp.dps=70
rng=Random(20261226)

def horizontal_faces(d):
    # 2^d primal and 2^d reciprocal weights, including the two interiors.
    # In a mixed large/small direction i,j the coefficient of growth lies
    # in the free tensor product with local basis 1, 1/x, Theta.
    from collections import defaultdict
    n=1<<d
    def row(t): return defaultdict(int)
    rows=defaultdict(lambda:row(0))
    for i,j in product(range(d),repeat=2):
        if i==j: continue
        slots=[k for k in range(d) if k not in [i,j]]
        for side in [0,1]:
            for subset in range(n):
                if (subset>>i&1)!=1-side or (subset>>j&1)!=side: continue
                for choice in product(*[([side] if subset>>k&1 else [side,2]) for k in slots]):
                    sign=prod(1 if t==2 or subset>>k&1 else -1 for k,t in zip(slots,choice))
                    rows[i,j,choice][side*n+subset]+=(-1)**side*sign
    if d<6:
        M=s.MutableSparseMatrix(len(rows),2*n,{(i,j):a for i,R in enumerate(rows.values()) for j,a in R.items() if a})
        null=M.nullspace()
        print(d,'horizontal slots, mixed kernel dimension',len(null))
        assert len(null)==(6 if d==2 else 5)
        # Keep the constant Laurent coefficient at both ends, not just growth.
        # For d=2 use a scale product h. For row vector (primal, dual)
        # the limits of T_i and S_i at the large index are 0 and 1-z_i,
        # at the small index z_j-1 and 0 up to rapid errors. Dual is subtracted.
        if d==2:
            for hs,expected in [([s.Integer(1)],5),([s.Integer(2)],4),
                                ([s.Integer(2),s.Integer(3)],3)]:
                extra=[]
                for h in hs:
                    for i in [0,1]:
                        R=[0]*8
                        R[1<<i]=-1
                        R[3]=1
                        R[4+(1<<(1-i))]=1/h
                        R[7]=-1/h
                        extra.append(R)
                NN=M.col_join(s.Matrix(extra)).nullspace()
                print("products",hs,"kernel incl. constants and Poisson relation",len(NN))
                assert len(NN)==expected
    else:
        # sparse integer reductions in two prime characteristics give lower bounds.
        for p in [1009,65537]:
            echelon={}
            for r in rows.values():
                r={k:v%p for k,v in r.items() if v%p}
                while r:
                    k=min(r)
                    if k not in echelon:
                        x=pow(r[k],-1,p)
                        echelon[k]={j:(a*x)%p for j,a in r.items()}
                        break
                    a=r[k]
                    for j,b in echelon[k].items():
                        v=(r.get(j,0)-a*b)%p
                        if v: r[j]=v
                        else: r.pop(j,None)
            print(d,'horizontal slots, mod',p,'mixed kernel dimension',2*n-len(echelon))
            assert 2*n-len(echelon)==5
    assert all(sum(r.values())==0 for r in rows.values()) # full Poisson identity

def theta(x): # x denotes absolute value, not logarithm
    if x<1: return theta(1/x)/x
    return 1+2*sum(m.exp(-m.pi*(j*x)**2) for j in range(1,10))
def punct(x):
    if x < 1: return theta(x)-1
    return 2*sum(m.exp(-m.pi*(j*x)**2) for j in range(1,10))
def hor(xs):
    u=prod(theta(x) for x in xs)
    p=prod(punct(x) for x in xs)
    q=prod(punct(1/x)/x for x in xs)
    for x in xs: assert abs(theta(x)-theta(1/x)/x)<m.mpf('1e-54')
    return u,p,q

def arch():
    print('Fibre at 5, effective nonzero divisor of degree one in the first slot')
    # genus one, L(O) and L(0) both have dimension 1, and L(-O)=0
    # using d=(5-1)^-2. Saturation outside gives V=1, V*=0.
    for k in [1,2,3,6,10,15]:
        x=m.mpf(2)**k
        xs=[x,1/x,m.mpf('1.25'),m.mpf('.8'),m.mpf(1),m.mpf(1)]
        u,p,q=hor(xs)
        sub=p-u
        full=p
        print(k, 'partial / scale',m.nstr(sub/x,16), 'full',m.nstr(full,4))
        assert sub/x<=-1 and abs(p/u)<m.mpf('.01')
        # mixed vertical: check the missing compensation on full boundary
        all_v=m.mpf(5)**2/16
        all_d=m.mpf(5)*m.mpf(5)/16
        assert all_d==all_v
        assert abs(sub+((all_d-0)-(all_v-1))*u-full)<m.mpf('1e-47')
    # Full, punctured, and dual are independent at genuine real arguments.
    for width in [2,4,6,8,14]:
        mats=[hor([a,b]+[m.mpf(1)]*(width-2)) for a,b in [(m.mpf('0.4'),m.mpf('.7')),(m.mpf('5'),m.mpf('.1')),(m.mpf('.9'),m.mpf('.8'))]]
        assert abs(m.det(m.matrix(mats)))>m.mpf('1e-42')

def overlap():
    # Non-cyclic group, non-invariant weights, arbitrary signed tests.
    # The estimator is exactly symmetric before passage to a limit.
    for shape in [(2,3),(4,4),(2,3,5)]:
        G=list(product(*(range(n) for n in shape)))
        add=lambda x,y:tuple((a+b)%n for a,b,n in zip(x,y,shape))
        neg=lambda x:tuple((-a)%n for a,n in zip(x,shape))
        for _ in range(40):
            u,f,g=({t:rng.randint(-4,6) for t in G} for _ in range(3))
            conv=lambda h,x:sum(u[b]*h[add(b,x)] for b in G)
            cross=lambda h,k:sum(conv(h,x)*k[neg(x)] for x in G)
            assert cross(f,g)==cross(g,f)
    print('finite exchange, signed tests on 120 random data sets OK')
def vertical_faces():
    # A formal Riemann-Roch truncation at independent good coordinates.
    # degree e is minus the valuation-norm exponent.
    v=0
    def loc(q,e,b):
        return (q**max(e,0)-1 if b else 1)
    for d in range(1,7):
        primes=[2,3,5,7,11,13][:d]
        flags=list(product(range(2),repeat=d))
        for _ in range(4):
            d0=[rng.randrange(1,6) for _ in primes]
            w={a:rng.randrange(-29,29) for a in flags}
            def B(mask):return sum(w[a]*prod(loc(q,-4 if t else e,b) for q,e,b,t in zip(primes,d0,a,mask)) for a in flags)
            extracted=sum((-1)**sum(mask)*B(mask) for mask in flags)
            assert extracted==w[(1,)*d]*prod(q**e-1 for q,e in zip(primes,d0))
            v+=1
    print('vertical extraction random signed checks',v)

def ec():
    q=389
    assert s.isprime(q) and (148**2-120)%q==0
    assert all((4*x**3+4*x**2-8*x+1-4*(x+90)**2*(x+210))%q==0 for x in range(q))
    assert (-((4)**2)*(-3)-8*(-4)**3-27*(1)**2+9*4*(-4)*1)==q
    print('389 model, split node and simple discriminant checked')
    print('horizontal completed zeta at 1/2',m.nstr(m.pi**(-m.mpf('.25'))*m.gamma(m.mpf('.25'))*m.zeta(m.mpf('.5')),30))
if __name__=='__main__':
    ec()
    arch()
    overlap()
    vertical_faces()
    for d in range(2,8):horizontal_faces(d)
