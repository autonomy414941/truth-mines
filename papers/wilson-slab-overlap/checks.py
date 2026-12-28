"""Deterministic adversarial checks for a two-replica Wilson slab.
All numbers used for assertions are integers or rationals."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

I = (1, 0, 0, 0)
Z = (0,)*4


def add(*args):
    return tuple(map(sum, zip(*args)))


def neg(q):
    return tuple(-x for x in q)


def sub(a,b):
    return add(a, neg(b))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def norm2(a):
    return dot(a,a)


def mul(p,q):
    a,b,c,d = p
    w,x,y,z = q
    return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
            a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)


def inv(p):
    return (p[0],-p[1],-p[2],-p[3])


def chain(*args):
    p = I
    for a in args:
        p = mul(p,a)
    return p


def im(q):
    return (0,*q[1:])


def act(q,v):
    return chain(q,v,inv(q))


def unit(j,k):
    return (F(k*k-1,k*k+1),*(F(2*k,k*k+1)*(-1)**(j//3) * (a==j%3) for a in range(3)))


def checksquare(K,u,L):
    # Small temporal and spatial plaquette defects, unrelated vertex frames.
    gau = [unit(i+u, 2+(i*u+1)%4) for i in range(10)]
    g,h = gau[:4],gau[4:8]
    G,H = gau[8:]
    a,b = [[chain(t[i],unit(i+u+v,K),inv(t[(i+1)%4])) for i in range(4)]
           for v,t in [(0,g),(2,h)]]
    A,B = chain(*a), chain(*b)
    P,Q = [chain(r,*(unit(j+i+2*u,K) for j in range(L)),inv(t[0]))
           for i,r,t in [(1,G,g),(2,H,h)]]
    X = act(P,im(A))
    rho = F(8,K)
    assert all(norm2(sub(c,I))<=rho**2 for c in (A,B))
    score,wrong,target,positive = [],[],[],[]
    for v in range(2):
        t = unit(4*v+u,1+v+u%3)
        anchor = chain(G,t,inv(H))
        s = [chain(g[i],t,unit(i+u+v,K),inv(h[i])) for i in range(4)]
        assert norm2(sub(mul(Q,inv(s[0])),mul(inv(anchor),P))) <= ((L+1)*rho)**2
        factors,values,errors = [],[],[]
        for i in range(4):
            d = chain(inv(s[i]),a[i],s[(i+1)%4])
            e = mul(d,inv(b[i]))
            assert norm2(sub(e,I)) <= rho**2
            f = act(chain(*b[:i]),e)
            factors.append(f)
            values.append(act(Q,im(f)))
            errors.append(act(Q,im(e)))
        assert chain(*factors)==chain(inv(s[0]),A,s[0],inv(B))
        assert norm2(sub(im(chain(*factors)),add(*map(im,factors))))<=121*rho**4
        # Compare two positively oriented paths to a common endpoint.
        z = chain(inv(s[0]),A,s[0])
        c = chain(inv(s[0]),inv(a[3]),s[3],b[3])
        d = act(inv(b[3]),chain(inv(s[3]),inv(a[2]),s[2],b[2]))
        assert chain(factors[0],factors[1],B)==chain(z,c,d)
        tpos = sub(add(*map(im,factors[:2])),add(im(c),im(d)))
        assert norm2(sub(tpos,sub(im(z),im(B))))<=36*rho**4
        positive.append(act(Q,tpos))
        score.append(add(*values))
        wrong.append(add(*errors))
        target.append(act(inv(anchor),X))
    bound = (32+4*(L+1))**2*rho**4
    assert norm2(sub(sub(*score),sub(*target)))<=bound
    assert norm2(sub(sub(*positive),sub(*target)))<=(12+4*(L+1))**2*rho**4
    return int(norm2(sub(sub(*wrong),sub(*target)))>bound)


def checks():
    count,discarded = 0,0
    for K,u,L in product([47,1009,65537],range(25),[1,3,6,9,18]):
        discarded += checksquare(K,u,L)
        count+=1
    print(count,'noncommuting holonomy tests,',discarded,'wrong-prefix counterexamples')
    assert discarded>40

def discretegrady():
    # Two replicas of a Q8 pair under the same fixed orientation data.
    e=[tuple(int(j==i) for j in range(4)) for i in range(4)]
    g=e+list(map(neg,e))
    collapse = F(0)
    for a in g:
        for b in g:
            w={(x,y):F(2)**dot(x,chain(a,y,inv(b))) for x in g for y in g}
            Z=sum(w.values())
            q=sum(t*p*dot(x,u)*dot(y,v) for (x,y),t in w.items()
                  for (u,v),p in w.items())/Z**2
            v=[sum(t*x[i]*y[j] for (x,y),t in w.items())/Z for i,j in product(range(4),repeat=2)]
            assert norm2(v)==q and q>0
            collapse+=v[0]
    assert collapse==0
    print('64 exact replica identities and one charged cancellation')


def onecolor():
    # Match left scores to left perturbations of both link orientations.
    E = [unit(j,2+j%5) for j in range(8)]
    checks=0
    for k,i in product(range(8),range(3)):
        for lr in [False,True]:
            q = E[k] if lr else inv(E[k])
            w=add(*[E[(k+j)%8] for j in range(6)])
            v=mul(w, inv(q))
            t=unit(i,19)
            p=dot(w, mul(t,q));n=dot(w,mul(inv(t),q))
            assert p+n==2*t[0]*dot(w,q)
            assert p-n==2*t[1+i]*v[1+i]
            checks+=1
    print(checks,'conditional score checks')


def perpendicular():
    # For successful pairs, the sum of the two squared commutators detects any axis.
    def comm(x,y): return sub(mul(x,y),mul(y,x))
    total=0
    path=[(0,*x) for x in product(range(-1,2),repeat=3) if any(x)]
    for u,v in product(path,repeat=2):
        ca=norm2(comm(u,v))
        if ca==0:continue
        ma=max(norm2(u),norm2(v))
        for w in path:
            assert ca*norm2(w)<=2*ma*(norm2(comm(v,w))+norm2(comm(u,w)))
            total+=1
    # Collinear data permit a macroscopic relative rotation.
    for x in path:
        for factor in [-7, -2, 2, 5]:
            y = tuple(factor*t for t in x)
            assert x != y and norm2(comm(x,y))==0
            assert norm2(comm(neg(x),y))==0
    print(4*len(path), "distinct collinear pairs")
    print(total,'commutator lower bounds')


def projection():
    # The projection bound only needs rank three, also in rank deficient cases.
    for k in range(6):
        X=[tuple((i**(j+1)+1)%7 for i in range(1,10)) for j in range(k)]
        V=[]
        for x in X:
            for v in V:
                x=sub(x,tuple(t*F(dot(x,v),norm2(v)) for t in v))
            if norm2(x):V.append(x)
        def p(u):
            return tuple(sum(t*F(dot(u,v),norm2(v)) for t,v in zip(z,V)) for z in zip(*V)) if V else (0,)*9
        assert all(p(x)==x for x in X)
        unitvecs=[tuple(int(i==j) for i in range(9)) for j in range(9)]
        assert sum(norm2(p(u)) for u in unitvecs)==len(V)
    print('6 orthogonal projection identities')


def vert(x,lo,hi):return {(x,i) for i in range(min(lo,hi),max(lo,hi)+1)}


def path(row,i,j):
    return vert(i,i,row)|vert(64+j,j,row)|{(a,row) for a in range(i,65+j)}


def geometry():
    # Exhaust every pair of supporting majorities and both plane directions.
    S=list(combinations([0,16,32],2));d=100
    for (i,I),(j,J) in product(S,repeat=2):
        for low,high in [(-16,48),(0,32)]:
            A=path(low,i,j)
            B=path(high,I,J)
            assert max(len(A),len(B))<=161
            for x,y in A:
                for u,v in B:
                    sep=max(abs(x-u),abs(y-v))
                    assert sep>=16
                    d=min(d,sep)
                    assert sep<512-16
    assert 5*64 - 2*96 >= 5 and 63+32+32+512//2<=512
    assert d==16 and 96+2<=2*64 and 16-4>=5
    assert len(S)**2*160**2<10**7
    # Disjoint score and anti-concentration columns on periodic boxes.
    for N in range(1,5):
        for L in range(6*N+12,6*N+26,2):
            def dist(x,y):
                return max(min((a-b)%L,(b-a)%L) for a,b in zip(x,y))
            for a,b in [(0,5),(0,L-5),(L-2,3)]:
                S=[(i,j,3*k) for k in range(1,2*N+1) for i,j in [(a,a),(b,a),(a,b)]]
                assert min(dist(v,w) for v,w in combinations(S,2))>=3
    print('all majority choices, minimum separation',d,'and 28 periodic column tests')


if __name__=='__main__':
    checks();discretegrady();onecolor();perpendicular();projection();geometry()
