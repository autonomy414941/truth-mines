"""Finite dimension, point count, symmetry and support checks for trilinear F."""

from collections import Counter
from itertools import combinations, product
from math import comb


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def check_indices(limit):
    tests = 0
    for n in range(1, limit+1):
        for N in range(n+2, 2*limit+1):
            l, s = N+1, 2*N-n
            check(2*l > 2*n+4, n, N)
            m = 2*l
            low, high = 2*s-1, 2*s+2*n
            check(2*l-1 < low <= high, n, N)
            for i in range(3, 2*n+5):
                k = 2*(n+2)-i
                j = 2*m-i-1
                check(low <= j <= high and j == k+2*s-1, n, N, i)
                for c in (0, 1, n//2, n, n+1):
                    check(m-(s-1+c)-1 == n+2-c, n, N, c)
                # Each summand contributes in weight j+1, j+2 or j+3.
                for neg in range(min(1, k)+1):
                    v = k-neg
                    weight = v+int(v > n)+2*(s+neg)
                    check(1 <= weight-j <= 3, n, N, i)
                    check((weight == j+1) == (neg == 0 and k <= n), n, N, i)
                    if k == n+1:
                        check(j == n+2*s and weight == j+2, n, N)
                tests += 1
    return tests


def twisted_cubic(q):
    """Twisted cubic in P^3, using three polarized quadratic generators."""
    rows = list(product(range(q), repeat=4))
    ij = list(combinations(range(4), 2))
    axes = other = count_x = 0
    for x in rows:
        a, b, c, d = x
        if not ((a*c-b*b) % q or (a*d-b*c) % q or (b*d-c*c) % q):
            count_x += 1
        for y in rows:
            if any((x[i]*y[j]-x[j]*y[i]) % q for i, j in ij):
                continue
            e, f, g, h = y
            if ((a*g+c*e-2*b*f) % q or (a*h+d*e-b*g-c*f) % q
                    or (b*h+d*f-2*c*g) % q):
                continue
            if not any(x) or not any(y):
                axes += 1
            else:
                other += 1
    check(count_x == q*q, q)
    check(axes == 2*q**4-1 and other == (q+1)*(q-1)**2, q, axes, other)
    b, l = 3, 4
    r = comb(l, 2)+b
    dim = 2*l+r-1
    # Direct affine-fiber count versus the polynomial from the Tate terms.
    total = (q**(2*l)-axes-other)*q**(r-1)
    pred = q**dim-2*q**(dim-l)-q**(dim-5)+q**(dim-6)+q**(dim-7)
    check(total == pred, q, total, pred)
    return q, axes, other, total


def projective_test(limit):
    """Pad X=P^n. Check every Tate contribution against polynomial counts."""
    tests = 0
    for n in range(1, limit+1):
        for N in range(n+2, n+10):
            l = N+1
            r = comb(l, 2)+l
            dim = 2*l+r-1
            s = 2*N-n
            # The punctured bundle has cohomology in degrees 0 and 2n+1.
            coeff = Counter({dim: 1, dim-l: -2})
            for base in (0, 2*n+1):
                for neg in (0, 1):
                    k = base+neg
                    if k > 2*n+1:
                        continue
                    deg = 2*s-1+k
                    exponent = dim-(s+neg+(n+1 if base else 0))
                    coeff[exponent] += (-1)**deg
            for q in (3, 5, 7):
                direct = (q**(2*l)-2*q**l+1-(q-1)*(q**(n+1)-1))*q**(r-1)
                pred = sum(c*q**e for e, c in coeff.items())
                check(direct == pred, n, N, q)
                tests += 1
    return tests


def quotient_test(limit):
    """Substitute u=-H and independently divide monomials by u+H."""
    tests = 0
    for d in range(1, limit+1):
        for i in range(d+1):
            for j in range(d+1):
                terms = Counter({(i, j): 1})
                for k in reversed(range(1, j+1)):
                    # i counts the powers of H, k the current power of u.
                    a = i+j-k
                    c = terms.pop((a, k), 0)
                    if c and a+1 <= d:
                        terms[a+1, k-1] -= c
                target = {(i+j, 0): (-1)**j} if i+j <= d else {}
                check(dict(terms) == target, d, i, j)
                tests += 1
    return tests


def rank_test(limit):
    tests = 0
    for t in range(2, limit+1):
        for a in (1, 2, 3, 10, 100):
            ranks = [1]*(2*t+2)
            for k in range(1, t+2):
                for j in range(t):
                    ranks[k+j] += a
            check(ranks == ranks[::-1] and ranks[t]-ranks[t-1] == a, a, t)
            for N in range(2*t+2, 4*t+3):
                s = 2*N-2*t
                step = lambda support: s-1+2*t-support
                check(step(t) == s-1+t and step(2*t-1) == s, t, N)
                tests += 1
    return tests


def involution_test(limit):
    # On two copies, in any initial splitting, tau(x,y) = (x, A x-y).
    tests = 0
    for x, y, a in product(range(-limit, limit+1), repeat=3):
        def tau(z, w):
            return z, a*z-w
        check(tau(*tau(x, y)) == (x, y), x, y, a)
        sym, anti = (2*x, a*x), (0, 2*y-a*x)
        check(tau(*sym) == sym and tau(*anti) == (0, -anti[1]), x, y, a)
        check((sym[0]+anti[0], sym[1]+anti[1]) == (2*x, 2*y), x, y, a)
        tests += 1
    return tests


if __name__ == '__main__':
    print("support indices", check_indices(55))
    for prime in (3, 5):
        print("twisted cubic: q, axes, off axes, F", twisted_cubic(prime))
    print("projective point polynomial", projective_test(23))
    print("quotient monomials", quotient_test(42))
    print("primitive steps", rank_test(45))
    print("involution splittings", involution_test(19))
