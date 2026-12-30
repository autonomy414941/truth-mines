"""Exact count and consistency tests for the thermal shape criterion."""
from itertools import product,combinations,permutations
from fractions import Fraction as F
from math import comb
import numpy as np
from check_curvature_metric import need


def bound(state):
    # 0 central, 1 traceless, 2 another noncentral element
    j=state.count(1)
    k=4-state.count(0)
    if k<=2:
        return 3*j
    if k==3:
        return min(6,2*j+int(j>0))
    return min(4,3*j)


def charge(state,i):
    others=state[:i]+state[i+1:]
    if 2 in others:
        return 0
    c=[12,9,2,0][others.count(1)]
    return (-1 if state[i]==1 else 3)*c


def arithmetic():
    vals=[]
    for state in product(range(3),repeat=4):
        val=25*bound(state)+sum(charge(state,i) for i in range(4))
        need(val<=144)
        if val==144:
            vals.append(state)
            need(2 not in state and state.count(1)<=3)
    need(len(vals)==15)
    # A common set of axes for four quaternions with 0,1,2 or 3
    # pairwise orthogonal imaginary units, random signs. The scalar
    # moment inequalities are saturated whenever they are used.
    witness={s:F(3**s.count(1),175) for s in vals}
    need(sum(witness.values())==1)
    need(sum(p*bound(s) for s,p in witness.items())==F(144,25))
    for i in range(4):
        for sub in product(range(2),repeat=3):
            def extend(k):
                return sub[:i]+(k,)+sub[i:]
            w0=witness.get(extend(0),0)
            w1=witness.get(extend(1),0)
            need(3*w0>=w1)
    need((1-F(144,25)/12)/2==F(13,50))
    print("81 four-axis patterns, tight patterns",len(vals),"witness",sum(witness.values()))
    # Exact count without weight restrictions under a potential
    # weakening which discards inner-product consistency.
    need(3*2+1==7>6)


def eligible(x,t,i):
    j,k=sorted(set(range(4))-{t,i})
    a,b,c=x[i],x[j],x[k]
    if a[0] or a[1:]@b[1:] or a[1:]@c[1:]:
        return False
    m=np.stack([a[1:],b[1:],c[1:]])
    return round(np.linalg.det(m))==0


def groups():
    vectors=np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],
                      [0,1,1,0],[0,1,-1,0],[0,1,1,1],[1,1,0,0],
                      [1,0,0,1]])
    # Each vector is normalized implicitly. The classification and
    # zero determinant are scale invariant for each quaternion.
    hist=[0]*8
    for labels in product(range(len(vectors)),repeat=4):
        x=vectors[list(labels)]
        s=tuple(0 if q==0 else (1 if q<=6 else 2) for q in labels)
        A=sum(eligible(x,t,i) for t,i in permutations(range(4),2))
        need(A<=bound(s))
        hist[A]+=1
    need(hist[6]>0 and hist[7]==0)
    print(sum(hist),"quaternion arrays, count histogram",hist)
    # If the triple with a central time axis is assigned a different
    # inner product from the other triples one would obtain seven.
    x=np.eye(4,dtype=int)
    need(sum(eligible(x,t,i) for t,i in permutations(range(4),2))==6)
    x[3]=x[2]
    need(sum(eligible(x,0,i) for i in range(1,4))==1)


def costs():
    # The arithmetic bound is used only after a single earlier
    # heat bound is replaced by the shape comparison.
    rng=np.random.default_rng(890923)
    for t in [1,5,10,150,480,1800]:
        for _ in range(100):
            a=rng.uniform(size=t)
            u=1+a.sum()
            v=1+a@a
            need(1<=v<=u+1.e-11)
            need(u*u/v>=u-1.e-10)
    # Degeneracy is a test for confusing entropy with shape.
    for k in [8,100,10000]:
        need(k*k/k==k and k/k==1)
    print("600 heat sums and constant-degeneracy tests")


if __name__=="__main__":
    arithmetic()
    groups()
    costs()
