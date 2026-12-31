"""Exact Hausdorff certificates for three separate Wilson energy windows."""
from fractions import Fraction as Q
from math import comb, factorial
from hashlib import sha256
from pathlib import Path


def weights(l, r, a, b):
    """P(t)=t^a (1-t)^b (t-l)(r-t), ascending coefficients."""
    out = [Q()]*(a+b+3)
    for j in range(b+1):
        for d, c in enumerate((-l*r, l+r, -1)):
            out[a+j+d] += c * (-1)**j * comb(b, j)
    return out


def moment(coef):
    return sum(c / (h+1)**8 for h, c in enumerate(coef))


def evaluate(coef, x):
    ret = Q()
    for c in reversed(coef):
        ret = ret*x+c
    return ret


windows = [(Q(1, 7), Q(4, 21), 45, 225),
           (Q(1, 5), Q(3, 10), 25, 75),
           (Q(3, 10), Q(11, 30), 81, 162)]
# Taylor's theorem by a geometric bound on the positive tail of e.
elow = sum(Q(1, factorial(i)) for i in range(12))
ehi = elow + Q(1, factorial(12))*Q(13, 12)
previous = 1/elow**2
for l, r, a, b in windows:
    assert previous <= l < r < 1/ehi
    assert Q(a, a+b) == (l+r)/2
    previous = r
    c = weights(l, r, a, b)
    v = moment(c)
    assert v > 0 and sum(c) == 0 and c[0] == 0
    for x in (Q(), l/2, l, (l+r)/2, r, (r+1)/2, Q(1)):
        exact = x**a*(1-x)**b*(x-l)*(r-x)
        assert evaluate(c, x) == exact
        assert (exact > 0) == (l < x < r)
    # A per-reading absolute error of this size still certifies positivity.
    tol = v/(2*sum(abs(w) for w in c))
    assert v-tol*sum(abs(w) for w in c) == v/2
    # A too broad polynomial has the correct sign but integrates negatively.
    assert moment(weights(l, r, a//2, b//2)) < 0
    print(l, r, "highest lag", len(c), "positive integral, exact L1 error budget")
assert Q(1)-Q(1, 2**8) == Q(255, 256)
# A measure at one atom realizes arbitrary large absolute correlation and
# no finite positive energy. All the signed tests exclude that case.
assert all(evaluate(weights(*w), Q(1)) == 0 for w in windows)
print("three distinct open subintervals of 1 < m E < 2, vacuum atom excluded")
spec = Path(__file__).with_name("Statement.lean")
if spec.exists():
    assert sha256(spec.read_bytes()).hexdigest() == (
        "92130a985a24573b1c082a88bb84c951a5d39827c928074f1411413ae81e4b71")
    print("draft source matches the checked specification")
