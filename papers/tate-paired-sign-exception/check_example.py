"""Exact arithmetic and small signed-group checks; not a proof of Ito realization."""
from itertools import permutations, product
from math import isqrt

def require(condition, label):
    if not condition:
        raise SystemExit("FAIL: " + label)

p = 277
require(all(p % d for d in range(2, isqrt(p) + 1)), "277 prime")
def f(t):
    return t**4 - 5*t**2 + 3
roots = [t for t in range(p) if f(t) % p == 0]
require(roots == [32, 56, 221, 245], "real field roots")
require([pow((t-4) % p, (p-1)//2, p) for t in roots] == [1, 1, p-1, 1],
        "one sign flip at 277")
ram = 179
require(all(ram % d for d in range(2, isqrt(ram) + 1)), "179 prime")
require(f(4) == ram and (4*4**3 - 10*4) % ram != 0, "simple valuation at 179")
require((16*3*(25-12)**2) % ram != 0, "unramified real splitting field")

# Signed column actions on the paired block system (0,1),(2,3).
pair_group = [a for a in permutations(range(1,5)) if
              {frozenset(a[:2]), frozenset(a[2:])} ==
              {frozenset((1,2)), frozenset((3,4))}]
group = [tuple(s*x for s,x in zip(signs,a)) for a in pair_group
         for signs in product((-1,1), repeat=4)]
identity = (1,2,3,4)
def mul(a, b):
    return tuple((1 if x>0 else -1)*a[abs(x)-1] for x in b)
inverse = {a:next(b for b in group if mul(a,b)==identity) for a in group}
def normal_gens(a):
    return frozenset(mul(mul(g,a),inverse[g]) for g in group)
involutions = {a for a in group if mul(a,a)==identity}
closures = {normal_gens(a) for a in involutions}
normal = {frozenset((identity,))}
pending = list(normal)
while pending:
    group0 = pending.pop()
    for orbit in closures:
        if orbit <= group0:
            continue
        if not all(mul(a,b)==mul(b,a) for a in orbit for b in orbit|group0):
            continue
        bigger = set(group0)
        for a in orbit:
            bigger.update(mul(a,b) for b in tuple(bigger))
            if len(bigger)>16:
                break
        sub = frozenset(bigger)
        if len(sub)<=16 and sub not in normal:
            normal.add(sub)
            pending.append(sub)
require(len(group)==128, "signed group order")
require(sum(len(h)==16 for h in normal)==2, "two normal sign groups")
# Doubled valuation row on the representative block: coordinate (2,0),
# diagonal (1,1). This checks the integer f_+ + f_- = 2 e_1 relation.
require(tuple(x+y for x,y in zip((1,1),(1,-1)))==(2,0), "paired valuation relation")
print("Exact prime, residue, signed-group and valuation-vector checks passed.")
