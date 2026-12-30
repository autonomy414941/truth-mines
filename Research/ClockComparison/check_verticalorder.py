"""Exact quotient test and order statistic checks for verticalorder.tex."""
from fractions import Fraction as Q
from random import Random
import sympy as sy

rng = Random(611542)


def quotient():
    t,z,u,v,r,p = sy.symbols('t z u v r p', real=True)
    L = sy.symbols('L', positive=True)
    eta = sy.Matrix([[0,-1],[-1,0]])
    J = sy.diag(1/L,L)
    assert J.T*eta*J == eta
    polar = sy.Matrix([-r*sy.exp(p)/sy.sqrt(2),
                       -r*sy.exp(-p)/sy.sqrt(2)])
    P = polar.jacobian([r,p])
    assert (P.T*eta*P - sy.diag(-1,r*r)).applyfunc(sy.simplify)==sy.zeros(2)
    clock = sy.Matrix([(u/L+v*L)/2,(v*L-u/L)/2])
    C = clock.jacobian([u,v])
    assert C.T*sy.diag(-2,2)*C == eta
    assert C[1,1]==C[0,1]==L/2 and C[0,0]==1/(2*L)
    ti = z+u/L
    vi = (2*z+u/L)/L
    assert (clock.subs(v,vi)-sy.Matrix([ti,z])).applyfunc(sy.simplify)==sy.zeros(2,1)
    assert sy.simplify(C[0,1]*vi.diff(z))==1
    # Every sheet in the sequence covers the same target spatial interval.
    for u in [Q(-19,10),Q(-3,2),Q(-11,10)]:
        for z in [Q(-51,100),Q(-1,2),Q(-49,100)]:
            previous_t, previous_depth = Q(-3,4), Q(1)
            for j in range(4,200):
                L = 4**j
                t, s = z+u/L, -(2*z+u/L)/L
                assert previous_t < t < z and 0 < s < previous_depth
                assert L*(t-z)==u and (t+z)/L==-s
                assert Q(9,10) < s*L < Q(11,10)
                assert Q(9,10) < -t-z < Q(11,10)
                assert Q(9,10)*L < 1/s < Q(11,10)*L
                previous_t, previous_depth = t,s


def vertical_rank(n, values):
    result = []
    prior = []
    for a in values:
        cutoff = prior[n-1] if len(prior)>=n else 0
        result.append(1-cutoff)
        prior.append(a)
        prior.sort(reverse=True)
    return result


def order():
    for _ in range(250):
        N = rng.randrange(5,220)
        n = rng.randrange(1,N)
        entries = [Q(rng.randint(0,5),5) for _ in range(N)]
        delta = Q(1,500)
        moved = [min(1,max(0,a+rng.randint(-1,1)*delta)) for a in entries]
        e = vertical_rank(n,entries)
        alt = vertical_rank(n,moved)
        assert sum(x>0 and y==1 for x,y in zip(e,entries)) <= n
        assert max(abs(a-b) for a,b in zip(e,alt)) <= delta
        # Adding zero-valued entries before an intersection has no effect.
        k = rng.randrange(N)
        assert vertical_rank(n,entries[:k]+[0]+entries[k:])[k+1:]==e[k:]


if __name__=="__main__":
    quotient()
    print("Exact boost quotient, graph projections and 1764 ordered sheet samples")
    order()
    print("250 perturbed vertical ranks, counts and zero-entry checks passed")
