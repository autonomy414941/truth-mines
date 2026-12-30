"""Check an actual quartic family and the limits of two local sign tests.

All point counts and critical values are exact. The second check computes
the norm by elimination in the affine critical algebra, independently of
the subset product used for the divided discriminant.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod, isqrt


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def chi(a, p):
    return (pow(a, (p-1)//2, p) + 1) % p - 1


def rational_square(x):
    return (x >= 0 and isqrt(x.numerator)**2 == x.numerator and
            isqrt(x.denominator)**2 == x.denominator)


def critical(L):
    """In each variable, x=0 once and x^2=lambda twice over the closure."""
    C = Counter()
    for e in product((0, 1), repeat=5):
        C[sum(a*b for a, b in zip(L, e))] += 2**sum(e)
    check(sum(C.values()) == 243)
    return C


def divided(a, L):
    C = critical(L)
    return (Fraction(4**(6*243-182), prod(L)**243)
            * prod((a-j)**m for j, m in C.items()))


def critical_norm_mod(a, L, p):
    """Norm of a-sum x_i^2 on F_p[x_i]/(x_i^3-L_i*x_i), by a matrix."""
    index = list(product(range(3), repeat=5))
    loc = {e: i for i, e in enumerate(index)}
    size = len(index)
    M = [[0]*size for _ in index]
    for i, e in enumerate(index):
        M[i][i] = a % p
        for j in range(5):
            if e[j] != 0:
                M[i][i] = (M[i][i] - L[j]) % p
            else:
                v = e[:j] + (2,) + e[j+1:]
                M[loc[v]][i] = -1
    ans = 1
    for i in range(size):
        pivot = next((u for u in range(i, size) if M[u][i] % p), None)
        if pivot is None:
            return 0
        if pivot != i:
            M[i], M[pivot] = M[pivot], M[i]
            ans = -ans
        ans = ans * M[i][i] % p
        inv = pow(M[i][i], -1, p)
        for j in range(i+1, size):
            b = M[j][i] * inv % p
            if b:
                for k in range(i, size):
                    M[j][k] = (M[j][k] - b*M[i][k]) % p
    return ans


def zero_sum_count(p, columns):
    dist = Counter({0: 1})
    for col in columns:
        new = Counter()
        for value, n in Counter(x % p for x in col).items():
            for s, m in dist.items():
                new[(s + value) % p] += n*m
        dist = new
    return dist[0]


def quadric_sign(p, entries):
    """Use the split/nonsplit point excess of a projective four-quadric."""
    check(len(entries) == 6 and prod(entries) % p)
    count = zero_sum_count(p, [[a*x*x for x in range(p)] for a in entries])
    N = (count-1)//(p-1)
    excess = N - sum(p**i for i in range(5))
    check(abs(excess) == p**2 and excess == chi(-prod(entries), p)*p**2)
    return excess//(p*p)


def quartic_count(p, a, L):
    # Two charts z=1 and z=0. No division by a nonunit in the affine equation.
    def chart(z):
        cols = [[pow(b, -1, p)*x**4 - 2*x*x*z*z for x in range(p)] for b in L]
        return zero_sum_count(p, cols + [[a*z**4]])
    return chart(1) + (chart(0)-1)//(p-1)


def check_node(p, a, L):
    C = critical(L)
    check(a % p == 0 and a % (p*p) != 0 and prod(L) % p != 0)
    check([s for s in C if (a-s) % p == 0] == [0] and C[0] == 1)
    D = divided(a, L)
    check(D.numerator % p == 0 and D.numerator % (p*p) != 0 and D.denominator % p)
    det_unit = D.numerator//p * pow(D.denominator, -1, p) % p
    vanishing = quadric_sign(p, [-2]*5 + [a//p])
    ratio = chi(det_unit, p)*vanishing
    check(ratio == chi(2*prod(L), p), p, L)
    target = quadric_sign(p, [pow(v, -1, p) for v in L] + [a-sum(L)])
    check(target == chi((sum(L)-a)*prod(L), p))
    return ratio, vanishing, target


def main():
    a, L = 11*13, (1,)*5
    C = critical(L)
    check(a not in C and C[0] == 1)
    check(rational_square(divided(a, L)/a))
    check(not rational_square(Fraction(sum(L)-a, a)))
    print("F_a smooth over Q; critical-value multiplicities", sorted(C.items()))
    print("global determinant class 143, vanishing class 286, quadric class -138")
    for p in (11, 13):
        ratio, vanishing, target = check_node(p, a, L)
        check(ratio == -1)
        print(f"p={p} unique node, #X(F_p)={quartic_count(p, a, L)}, "
              f"unit-vanishing={vanishing:+d} ratio={ratio:+d} target={target:+d}")
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41):
        split = Counter()
        for u in range(1, p):
            coeff = (1, 1, 1, 1, u)
            if any(j and j % p == 0 for j in critical(coeff)):
                continue
            ratio, _, _ = check_node(p, p, coeff)
            split[ratio] += 1
        check(sum(split.values()) == p-5 and split[1]*split[-1] > 0)
        print(f"p={p} transverse cuts with L=(1,1,1,1,u): "
              f"ratio +1: {split[1]}   -1: {split[-1]}")
    n = 0
    for p in (11, 13, 17):
        for coeff in (L, (2, 1, 4, 3, 2)):
            C = critical(coeff)
            for value in (0, 1, p-1, 143):
                direct = critical_norm_mod(value, coeff, p)
                expected = prod(pow(value-j, m, p) for j, m in C.items()) % p
                check(direct == expected, p, value, coeff)
                n += 1
    print(f"critical algebra determinants verified: {n} matrices of size 243")
    print("Two sign exclusions coexist with a geometric quadric line.")


if __name__ == '__main__':
    main()
