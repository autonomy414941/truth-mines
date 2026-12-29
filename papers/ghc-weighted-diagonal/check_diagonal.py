"""Rational checks for the weighted diagonal, with no geometry assumed.

Solve the boundary value problem by forward substitution with a free first
entry. Test the closed formula and the transpose, generate matrix units on
the direct sum of strings and check the even-power product arguments.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


@lru_cache(None)
def solve(q, w):
    # t_0=0. Run with t_1=0 and t_1=1 and solve for t_(w+1)=0.
    def trial(first):
        t = [F(0), F(first)]
        for i in range(w):
            t.append((1+q-2*q*t[-1]-t[-2])/q**2)
        return t

    a, b = trial(0), trial(1)
    check(a[-1] != b[-1], (q, w, "singular"))
    c = a[-1]/(a[-1]-b[-1])
    return tuple((1-c)*x+c*y for x, y in zip(a, b))


def coefficients():
    count = 0
    ratios = {F(a, b) for a, b in product(range(1, 12), repeat=2)}
    zeros = set()
    for q, w in product(ratios, range(29)):
        t, rev = solve(q, w), solve(1/q, w)
        j, z = w+1, -q
        check(t[0] == t[-1] == 0, (q, w))
        for i in range(1, j):
            check(t[i] == (z**i-1-i*(z**j-1)/j)/((1+q)*z**i), (q, i, j))
            check(rev[i] == q*t[j-i], (q, i, j, "reversal"))
            if not t[i]:
                zeros.add((q, w, i))
                check(q == 1 or t[j-i], (q, i, j, "simultaneous"))
            if q == 1:
                val = (i % 2 if w % 2 else
                       F(i, j) if not i % 2 else 1-F(i, j))
                check(t[i] == val, (q, i, j, val))
            count += 1
    expected = {(F(2), 2, 1), (F(1, 2), 2, 2)}
    expected.update((F(1), w, i) for w in range(1, 29, 2) for i in range(2, w, 2))
    check(zeros == expected, zeros ^ expected)
    return count


def units():
    count = 0
    n = 9
    slots = [(w, i) for w in range(n+1) for i in range(w+1)]
    for q in map(F, (2, 4, "1/2", "3/4", "7/5")):
        # A rational combination with the transpose. Use T alone for q=4.
        for scale in range(2*n*n):
            table = {w: [x+scale*y for x, y in zip(solve(q, w), reversed(solve(q, w)))]
                     for w in range(n+1)}
            if all(table[w][i] for w, i in slots if i):
                break
        else:
            raise ArithmeticError(q)
        check(q != 4 or scale == 0, (q, scale))
        # S is represented by its diagonal. Every matrix unit tested on
        # every basis vector uses products of L and the normalized lowering.
        keep = {x: F(1) for x in slots}
        for w in reversed(range(n+1)):
            correction = {x: F(0) for x in slots}
            factor = prod(table[w][1:-1], start=F(1))
            for a, b in product(range(w+1), repeat=2):
                for v, i in slots:
                    start = i+w-b
                    end = start-w
                    val = keep[v, i]
                    if start > v or end < 0 or end+a > v:
                        val = F(0)
                    else:
                        val *= prod(table[v][end+1:start+1])/factor
                        val *= keep[v, end]
                    check(val == int((w, b) == (v, i)), (q, w, a, b, v, i))
                    if val:
                        check(end+a == a and v == w, (w, a, v, end))
                    if a == b:
                        correction[v, i] += val
                    count += 1
            keep = {x: keep[x]-correction[x] for x in slots}
        check(not any(keep.values()), (q, "residual"))
    return count


def projection():
    # On a slot, beta_0 = (1-QK)/e and beta_1=K/b. Check both
    # coefficients in D beta = h [diagonal] by the two operators.
    count = 0
    for a, b, e, w in product(range(1, 8), range(1, 8), (2, 3, 5), range(16)):
        t = solve(F(a, b), w)
        k = [r/b for r in t]
        beta = [(1-a*k[i+1]-b*k[i])/e for i in range(w+1)]
        for i in range(w+1):
            check(e*beta[i]+a*k[i+1]+b*k[i] == 1, (a, b, e, w, i))
            if i < w:
                check(a*beta[i+1]+b*beta[i] == 0, (a, b, e, w, i))
            count += 1
    return count


def product_inverse():
    # Tensor a string with the two even slots 1 and J on the curve.
    # P^t carries a pair (y,z) to (L^t y, t L^(t-1)y+L^t z).
    # Solve the actual restricted matrix for input x times J.
    count = 0
    for w in range(1, 45):
        for s in range(1, w+1, 2):
            if (w-s) % 2:
                continue
            t, start = s+1, (w-s)//2
            src = [(start, 0)] + ([(start-1, 1)] if start else [])
            dst = [(i, j) for i, j in product(range(w+1), range(2))
                   if 2*(i+j) == w+s+2]
            mat = [[F(int((i+t, j) == xy)+t*int((i+t-1, j+1) == xy))
                    for i, j in src] for xy in dst]
            rhs = [F(j) for i, j in dst]
            if len(mat) == 1:
                y, z = rhs[0]/mat[0][0], F(0)
            else:
                (a, b), (c, d) = mat
                det = a*d-c*b
                y = (d*rhs[0]-b*rhs[1])/det
                z = (a*rhs[1]-c*rhs[0])/det
            check(t*y+z == 1, (s, w, y, z))
            count += 1
    # Odd cohomology of the elliptic curve. The coefficient matrix of the
    # identity is the inverse alternating form. Cup products carry a sign.
    for c in map(F, (1, 3, -2, "7/3")):
        pair = [[0, c], [-c, 0]]
        pi = [[0, -1/c], [1/c, 0]]
        for i, j in product(range(2), repeat=2):
            check(sum(pair[i][u]*pi[u][j] for u in range(2)) == int(i == j), (i, j))
        square = -sum(pi[i][j]*pi[k][l]*pair[i][k]*pair[j][l]
                      for i, j, k, l in product(range(2), repeat=4))
        check(square == -2, (c, square))
        count += 1
    return count


if __name__ == "__main__":
    values = [coefficients(), units(), projection(), product_inverse()]
    print("coefficients, matrix units, projection, product cases", values)
    print("All checks passed", sum(values))
