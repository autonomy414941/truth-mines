"""Finite checks for the twist/ordinary-trace comparison. Standard library only.
Run with or without -O. No assertion, data file, or Monte Carlo input is used.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt

def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")

def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))

def cross(a, b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)

def roots(x):
    """Enclose sqrt(x) on a decimal grid by two integer comparisons."""
    scale = 10**35
    a = isqrt(x.numerator * scale**2 // x.denominator)
    lo, hi = Q(a,scale), Q(a+1,scale)
    require(lo**2 <= x < hi**2)
    return lo, hi

def exp_bounds(x):
    require(0 <= x <= 1)
    partial = term = Q(1)
    for k in range(1, 36):
        term *= x / k
        partial += term
    return partial, partial + term*x/36/(1-x/37)

def cost_bounds(q):
    """Enclose -log(1-2q)."""
    x = 2*q
    require(0 <= x < 1)
    lo = sum(x**i/i for i in range(1,30))
    return lo, lo + x**30/(30*(1-x))

def height(q, p, side):
    x,y,w = [q*t for t in p]
    z = 1-3*x-3*y-w
    return sum(roots(t)[side] for t in (z,x,x,x,y,y,y,w))

def cone():
    # Recompute the projections after reading along spatial direction 1.
    odd = [(1,a,b) for a,b in product(range(2),repeat=2)]
    rows = []
    for h in product(range(2), repeat=2):
        rows.append(tuple(sum((-1)**dot(e[1:],h) for e in odd if sum(e)==j)
                          for j in (1,2,3)))
    require(rows == [(1,2,1),(1,0,-1),(1,0,-1),(1,-2,1)])
    C = rows[1:] + [(1,0,0),(0,1,0),(0,0,1)]
    vertices = set()
    for a,b in combinations(C,2):
        v = cross(a,b)
        d = dot(rows[0],v)
        if d:
            p = tuple(Q(k,d) for k in v)
            if all(dot(p,r)>=0 for r in C):
                vertices.add(p)
    A = (Q(1), Q(0), Q(0))
    B = (Q(1,2), Q(0), Q(1,2))
    C1 = (Q(1,2), Q(1,4), Q(0))
    D = (Q(1,4),)*3
    require(vertices == {A, B, C1, D})
    # Compare all vertices on the entire range q <= 1/50.
    # The possible loss from the neutral term in units of sqrt(q)
    # is bounded by (3-2)*sqrt(1/50)/(2*sqrt(1-3/50)).
    loss = roots(Q(1,50))[1]/(2*roots(Q(47,50))[0])
    for v in vertices-{B}:
        charged = dot((3,3,1), tuple(roots(k)[0] for k in v))
        require(charged - 2*roots(Q(2))[1] > loss)
    # Stress both ends and 199 interior values. Include an invalid 111-only
    # ansatz that would defeat the bound with axis exchange omitted.
    bad = (Q(0), Q(0), Q(1))
    require(dot(bad,rows[1]) < 0)
    for j in range(1,201):
        q = Q(j,10000)
        require(height(q,bad,1)<height(q,B,0))
        for v in vertices-{B}:
            require(height(q,v,0)>height(q,B,1))
        # All seven temporal insertions for the extremizer at L and L/2.
        for t in (1,2):
            for h in product(range(2),repeat=3):
                vals = (1-2*q, q/2, Q(0), q/2)
                def term(e):
                    s = (-1)**dot(e,h)
                    a = vals[sum(e)]
                    return s*(a if t==2 else roots(a)[int(s<0)])
                require(sum(term(e) for e in product(range(2),repeat=3)) > 0)
    # Outside this interval the binary estimate suffices.
    require(1+2*roots(Q(49,2500))[0] > exp_bounds(Q('.03962'))[1])
    print("charge projection rows and four vertices verified")
    return B

def thresholds(B):
    e0=Q('.01981')
    lo,hi=Q('0.00005028947237570'),Q('0.00005028947237573')
    require(height(lo,B,1)<exp_bounds(e0)[0])
    require(height(hi,B,0)>exp_bounds(e0)[1])
    require(Q('0.0001005840031526') < cost_bounds(lo)[0])
    require(Q('0.0001005840031528') > cost_bounds(hi)[1])
    require(Q('.04042623') < cost_bounds(e0)[0] < cost_bounds(e0)[1] < Q('.04042625'))
    for q,d in [(Q(1,100),Q('.24121')), (Q(1,200),Q('.17813'))]:
        require(height(q,B,0)>exp_bounds(d)[1])
        require(height(q,B,1)<exp_bounds(d+Q('.00001'))[0])
    require(Q('.02020270') < cost_bounds(Q('.01'))[0])
    require(Q('.02020271') > cost_bounds(Q('.01'))[1])
    require(cost_bounds(Q('.015'))[1]<Q('.03046'))
    require(cost_bounds(Q('.005'))[1]<Q('.0202027')-Q('.01'))
    require(cost_bounds(Q('.015'))[0]>Q('.02020271')+Q('.01'))
    require(Q('.01')+cost_bounds(Q('.00975')/2)[1]<e0)
    # q=.01 violates the replica threshold despite passing F with room.
    # q=.005 permits all 7 temporal twists to pass simultaneously.
    for q,k in [(Q('.01'),24),(Q('.02'),210)]:
        # Ribbon lower and charge Cauchy upper if beta>=k L^2.
        require(1-Q(7,k) > (4+2*roots(Q(2))[1])*roots(q)[1])
    for q,k in [(Q('.01'),18),(Q('.02'),48)]:
        require(1-Q(7,k)>6*roots(q)[1])
    print("replica pass forces F < 0.0001005840031528")
    print("F=-log(.98) in (.02020270,.02020271) forces D > .24121")
    print("all temporal twists can pass while D > .17813")
    print("Wilson crossing and perturbation constants verified")

def mul(a,b):
    c=cross(a[1:],b[1:])
    return (a[0]*b[0]-dot(a[1:],b[1:]),) + tuple(
        a[0]*y+b[0]*x+z for x,y,z in zip(a[1:],b[1:],c,strict=True))

def inv(a):
    return (a[0],-a[1],-a[2],-a[3])

def check_holonomies():
    # Distinct rational unit quaternions, including traceless and central.
    S=[tuple(Q(z,k) for z in t) for k in (1,3,5)
       for t in product(range(-k,k+1),repeat=4)
       if dot(t,t)==k*k]
    S=sorted(set(S))
    for a,b in product(S, repeat=2):
        x,y=a[0],b[0]
        v,w=mul(a,b)[0],mul(a,inv(b))[0]
        comm=mul(mul(a,b),mul(inv(a),inv(b)))[0]
        require(x*x+y*y+(v*v+w*w)/2 == 1+2*x*x*y*y-(1-comm)/2)
    # If both generators are the same traceless unit quaternion, no
    # individual fundamental trace survives despite perfect commutation.
    i=(0,1,0,0)
    require(i[0]==0 and mul(i,i)[0]==-1)
    print(len(S)**2,"rational holonomy pairs verified")

if __name__=="__main__":
    thresholds(cone())
    check_holonomies()
    print("FLUX_COMPARISON_OK")
