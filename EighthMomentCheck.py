"""Exact local and exponent checks for EighthMoment.md, standard library only."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Do not disable assertions")

d=36
theta=Q(35,148)
b=Q(17,72)
def f(r):
    return 1+(min(8,r)-4)*b+max(r-8,0)*theta

assert (Q(1,2)-Q(1,37))/2==theta
assert Q(1,4)-Q(1,58)<b
assert theta-b==Q(1,2664)
assert f(6)==Q(53,36) and f(8)==Q(35,18)==2-Q(2,d)
assert 1-Q(35,37)>Q(1,24)>Q(1,d)
assert (Q(2,d)*Q(d,2)-Q(1,d))==1-Q(1,d)
assert Q(d,2)-1>0
# The slack is piecewise affine on [4,5], [5,8], [8,infinity).
for r in [4,5,8,9]:
    assert f(r)-r*theta>=f(8)-8*theta>0
    assert (f(r)-max(r-5,0)*theta>1)==(r!=4)
assert f(9)-f(8)==theta

def add(x,y):
    return tuple(i+j for i,j in zip(x,y))
def sub(x,y):
    return tuple(i-j for i,j in zip(x,y))
def symmetric_square(V):
    return [add(x,y) for x,y in combinations_with_replacement(V,2)]
def end(V):
    return [sub(x,y) for x,y in product(V,repeat=2)]

V=[(1,0,0),(0,1,0),(0,0,1)]
B=end(V)
B.remove((0,0,0))
D=symmetric_square(B)
assert len(D)==d and Counter(D)==Counter(end(symmetric_square(V)))
slopes=Counter(x[0]-x[1] for x in D)
assert max(slopes)==4 and slopes[4]==1
assert all(slopes[i]==slopes[-i] for i in slopes)
print("Exact exponent and GL(3) weight-multiplicity checks passed.")
print("Symmetric square of the adjoint, multiplicities by slope",sorted(slopes.items()))
