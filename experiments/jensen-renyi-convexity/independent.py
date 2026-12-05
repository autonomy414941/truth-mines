#!/usr/bin/env python3
"""Float-free certificates for Jensen-Renyi convexity counterexamples (stdlib only).
Exact numbers are pairs (a, b) = a + b*sqrt2 with Fraction parts. A log form {atom: c} is
sum c*log(atom) over atoms > 0; its sign is exact: scale the c's by their common denominator
and compare the two integer-power products. a = 1 means Shannon. For pairs A, B:
defect = J(w*A + (1-w)*B) - w*J(A) - (1-w)*J(B); defect > 0 means convexity fails."""

from fractions import Fraction as F
from math import isqrt, lcm

HALF, ONE = F(1, 2), (F(1), F(0))


def mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def sgn(x):  # exact sign of a + b*sqrt2
    a, b = x
    sa, sb = (a > 0) - (a < 0), (b > 0) - (b < 0)
    if sa == sb or not sa or not sb:
        return sa or sb
    return (
        sa if a * a > 2 * b * b else sb
    )  # a*a == 2*b*b has no nonzero rational solution


def power(p, a):  # p**a for integer a, or a = 1/2 when p = r^2 or 2*r^2
    if a.denominator == 1:
        return (p**a.numerator, F(0))
    for k in (1, 2):
        r = F(isqrt((p / k).numerator), isqrt((p / k).denominator))
        if a == HALF and r * r == p / k:
            return (r, F(0)) if k == 1 else (F(0), r)
    raise ValueError(f"{p}^{a} is not handled")


def comb(*terms):  # linear combination of log forms
    out = {}
    for c, f in terms:
        for x, e in f.items():
            out[x] = out.get(x, 0) + c * e
    return out


def H(P, a):
    if a == 1:
        return comb(*((-p, {(p, F(0)): 1}) for p in P if p))
    v = [power(p, a) for p in P if p]
    return {(sum(x[0] for x in v), sum(x[1] for x in v)): 1 / (1 - a)}


def J(P, Q, a):
    M = [(p + q) / 2 for p, q in zip(P, Q)]
    return comb((1, H(M, a)), (-HALF, H(P, a)), (-HALF, H(Q, a)))


def mix(w, A, B):
    return tuple([w * u + (1 - w) * v for u, v in zip(X, Y)] for X, Y in zip(A, B))


def defect(a, w, A, B):
    return comb((1, J(*mix(w, A, B), a)), (-w, J(*A, a)), (w - 1, J(*B, a)))


def sign(f):
    D, side = lcm(*(F(c).denominator for c in f.values())), [ONE, ONE]
    for x, c in f.items():
        if sgn(x) < 1:
            raise ValueError(f"atom {x} is not positive")
        for _ in range(abs(int(c * D))):
            side[c < 0] = mul(side[c < 0], x)
    return sgn((side[0][0] - side[1][0], side[0][1] - side[1][1]))


def ok(label, got, want=True):
    if got != want:
        raise RuntimeError(f"FAIL {label}: got {got}, want {want}")
    print(f"ok  {label}: {got}")


def gap(f):
    return sign(comb((1, f), (-1, {(F(2), F(0)): 1})))  # sign of f - log 2


def unit(i, n):
    return [F(int(j == i)) for j in range(n)]


e1, e2, e3 = (unit(i, 3) for i in range(3))

# (i) order 1/2: (e1,e2) and (e1,e3) mixed equally; Shannon (a=1) is the equality control
A, B = (e1, e2), (e1, e3)
ok("(i) midpoint pair == (e1, (0,1/2,1/2))", mix(HALF, A, B) == (e1, [0, HALF, HALF]))
for a, want in ((HALF, 1), (F(1), 0)):
    for X in (A, B):
        ok(f"(i) a={a}: sign(J(e1,e{X[1].index(1) + 1}) - log2)", gap(J(*X, a)), 0)
    ok(f"(i) a={a}: sign(J(midpoint) - log2)", sign(defect(a, HALF, A, B)), want)
s = mul(
    (F(1), HALF), (F(1), HALF)
)  # S_{1/2}(1/2,1/4,1/4)^2 = (1 + sqrt2/2)^2 = 3/2 + sqrt2
ok("(i) direct: 3/2 + sqrt2 > 2*sqrt2, i.e. 9/4 > 2", sgn((s[0], s[1] - 2)), 1)

# (ii) orders 2,3,4: (e1,e2) and (e3,e3) with weights 2/3, 1/3, then swapped; a=1 control
A, B, w = (e1, e2), (e3, e3), F(2, 3)
ok(
    "(ii) mixed pair == ((2/3,0,1/3), (0,2/3,1/3))",
    mix(w, A, B) == ([w, 0, 1 - w], [0, w, 1 - w]),
)
for a in map(F, (2, 3, 4, 1)):
    ok(f"(ii) a={a}: sign(J(e1,e2) - log2)", gap(J(*A, a)), 0)
    ok(f"(ii) a={a}: sign J(e3,e3)", sign(J(*B, a)), 0)
    ok(f"(ii) a={a}: sign defect at 2/3,1/3", sign(defect(a, w, A, B)), int(a > 1))
    ok(
        f"(ii) a={a}: sign defect at swapped 1/3,2/3",
        sign(defect(a, 1 - w, A, B)),
        -int(a > 1),
    )
    k = int(a)  # independent closed form: 3(k-1)*defect = log((2^k+1)^3 / (27*4^(k-1)))
    if k > 1:
        ok(f"(ii) a={k}: (2^a+1)^3 > 27*4^(a-1)", (2**k + 1) ** 3 > 27 * 4 ** (k - 1))

# (iii) order 2 (a=1 control): U_i uniform on disjoint size-n blocks, d_i a point in block i
for n in (1, 2, 3, 4, 6, 8):  # n = 1 is the degenerate equality control
    U1 = [F(1, n)] * n + [F(0)] * n
    U2 = U1[n:] + U1[:n]
    A, B = (unit(0, 2 * n), U2), (U1, unit(n, 2 * n))
    for a, s in ((F(2), int(n > 1)), (F(1), 0)):
        ok(
            f"(iii) a={a} n={n}: sign(J(U1,U2) - log2), block control",
            gap(J(U1, U2, a)),
            0,
        )
        ok(
            f"(iii) a={a} n={n}: sign(J(mixed pair) - log2)",
            gap(J(*mix(HALF, A, B), a)),
            0,
        )
        ok(f"(iii) a={a} n={n}: sign(J(d1,U2) - log2)", gap(J(*A, a)), -s)
        ok(
            f"(iii) a={a} n={n}: sign of midpoint excess",
            sign(defect(a, HALF, A, B)),
            s,
        )
print("ALL CERTIFICATES PASSED")
