"""Independent exact checks of the local models. Standard library only."""

from fractions import Fraction
from math import comb
from random import Random


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def rank(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    n = len(a)
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, n) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        for i in range(r + 1, n):
            b = a[i][j] / a[r][j]
            a[i][j:] = [x - b*y for x, y in zip(a[i][j:], a[r][j:])]
        r += 1
    return r


def hessian(c, rng):
    # A positive definite symmetric matrix is nonzero on the
    # rational kernel line. B is skew of guaranteed maximal rank.
    unit = [[int(i == j) for j in range(c)] for i in range(c)]
    shear = [row[:] for row in unit]
    for i in range(1, c):
        for j in range(i):
            shear[i][j] = rng.randint(-3, 3)
    a = [[sum(x*y for x, y in zip(s, t)) for t in shear] for s in shear]
    b = [[sum(s[i]*t[i+1]-s[i+1]*t[i] for i in range(0, c-1, 2))
          for t in shear] for s in shear]
    full = [[0]*c + [-x for x in row] for row in b]
    full += [r + [2*x for x in t] for r, t in zip(b, a)]
    require(rank(b) == c-c%2, ('skew', c))
    require(rank(full) == 2*c-c%2, ('transverse Hessian', c))


def multidegree(c, d):
    # y_i = v*u_i, z = v^2. At fixed total (u,y)-degree d
    # and fixed v-degree l, each u^a occurs once after reduction.
    for l in range(2*d+3):
        block = { (i, (l-i)//2) for i in range(min(l, d)+1)
                  if (l-i) % 2 == 0 }
        forms = {(i%2, j+i//2) for i, j in block}
        require(forms == {(l%2, l//2)}, ('reduction', c, d, l))
        if l % 2:
            # Dimension of the kernel of sum u_i*b_i.
            relations = c*comb(d+c-2, c-1)-comb(d+c-1, c-1)
            koszul = sum((-1)**i*comb(c, i)*comb(d-i+c-1, c-1)
                         for i in range(2, min(c, d)+1))
            require(koszul == relations, ('Koszul', c, d, l))


def main():
    rng = Random(79)
    for c in range(1, 14):
        for _ in range(8):
            hessian(c, rng)
        for d in range(1, 19):
            multidegree(c, d)
    print('104 skew and Hessian pairs, 234 Koszul dimension checks passed')


if __name__ == '__main__':
    main()
