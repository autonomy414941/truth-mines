"""Exact checks for the three-moment separation, using the transient generator."""

from fractions import Fraction as Q
from itertools import accumulate


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def moments(n, p):
    """Solve (-T) v_j = j v_(j-1) along the loop, with v_0 = 1."""
    require(n >= 2 and 0 <= p < 1, "invalid chain")
    vector = [Q(1)] * n
    raw = []
    for order in range(1, 4):
        rhs = [order * value for value in vector]
        first = sum(rhs) / (1 - p)
        vector = [first - prefix for prefix in accumulate(rhs[:-1], initial=0)]
        require(vector[-1] - p * vector[0] == rhs[-1], "feedback equation")
        raw.append(first)
    return tuple(raw)


def acyclic_upper(n, x, root):
    """Bobbio--Horvath--Telek (5),(6); x=m2/m1^2; value=m3/(m1*m2)."""
    require(Q(n+1, n) <= x <= Q(n, n-1), "outside compact strip")
    require(root >= 0 and root**2 == 1 + n * (x-2) / (n-1), "wrong root")
    return (2*(n-2)*(n*x-n-1)*root + (n+2)*(3*n*x-2*n-2)) / (n*n*x)


checks = 0
for n in range(2, 17):
    for t in {Q(0), Q(1, n), Q(1, 2*n), Q(1, n-1)}:
        p = t*t
        if p == 1:
            continue
        mean, second, third = moments(n, p)
        x = second / mean**2
        cap = acyclic_upper(n, x, t)
        gap = (third - cap*mean*second) / mean**3
        expected = Q((n-1)*(n-2), n*n) * p * (1-t)**2
        require(gap == expected, "gap factorization")
        require((gap > 0) == (n >= 3 and p > 0), "strictness")
        if gap > 0:
            require(x > Q(n+1, n), "above the next order finite-cap strip")
            require(third*mean/second**2 > Q(n+3, n+2), "next order lower bound")
        checks += 1
require(moments(3, Q(1, 4)) == (4, 24, 200), "three-state witness")
endpoint_cap = acyclic_upper(3, Q(3, 2), Q(1, 2)) * 4 * 24
require(endpoint_cap == Q(1792, 9), "three-state upper bound")
mean, second, third = moments(3, Q(7, 40))
x, y = second/mean**2, third/(mean*second)
require(x == Q(29, 20), "reported interior slice")
require(y > Q(19574, 10000), "reported numerical upper endpoint")
print(f"{checks} rational parameter checks passed")
print(f"Three-state raw moments (4,24,200); acyclic raw upper bound {endpoint_cap}")
print(f"Interior check at x={x}: y={y} > 1.9574")
