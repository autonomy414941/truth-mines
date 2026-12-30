"""Exact arithmetic for mixed spin factors. Python 3, standard library."""

from itertools import permutations, product
from math import gcd


def require(ok, *info):
    if not ok:
        raise ArithmeticError(info)


N = 60
U = tuple(g for g in range(N) if gcd(g, N) == 1)
P, Y, Q = (28, 52, 50, 50), (32, 3, 25), (57, 33, 15, 15)


def act(v, g):
    return tuple(g*a % N for a in v)


def hol(v, g):
    """Dimension in H^{0,1} is zero on this nontrivial character."""
    return sum(act(v, g)) == N


def sgn(condition):
    return 1 if condition else -1


def sig(v, g):
    z = act(v, g)
    require(len(z) == 3 and all(z) and sum(z) in (N, 2*N))
    return sgn(hol(v, g))


def glue(v, w):
    return ((v[0]+w[0]) % N, (v[1]+w[1]) % N, *v[2:], *w[2:])


def two_pencils():
    require(len(U) == 16 and len({act(Y, g) for g in U}) == 16)
    for g in U:
        p, y, q = act(P, g), act(Y, g), act(Q, g)
        a, b, e = g % 4 == 1, g % 3 == 1, g % 5 in (1, 4)
        require(sum(p) == (N*(3 if b else 1) if e else 2*N), g)
        require(sum(q) == (2*N if e else N*(1 if a else 3)), g)
        require(sig(Y, g) == (sgn(a) if e else -sgn(b)), g)
        v = glue(p, y)
        require(v[0] == 0 and all(v[1:]), v)
        require(sum(v) == (3*N if b else N), v)
        require(v[-1] % N and (v[1]+v[-1]) % N, v)
        for vj in p[2:]:
            require((vj+y[-1]) % N == g*15 % N != 0)
        r0 = (y[1], y[1])
        ri = (p[1], y[0])
        rest = ((p[2]+y[2]) % N, (p[3]+y[2]) % N)
        require(all(r0+ri+rest), g)
        ah = (sum(r0+ri+rest) - 2*N)//N
        require(ah == (0 if a else 2) if e else ah == 1)
        z0 = tuple((j+q[0]) % N for j in r0)
        zi = tuple((j+q[1]) % N for j in ri)
        nonzero = z0+zi+rest+(q[2], q[2], q[3], q[3])
        require(z0 == (0, 0) and all(nonzero[2:]), g)
        require(sum(nonzero) == (2*N if a else 6*N), g)
        if a:
            require(sorted(zi) == [5, 25], g)
            print(g, r0, ri, q[:2], z0, zi, sum(rest), sum(nonzero))
    print('All 16 conjugates checked for both pencils')


def cm():
    # (g0, first representative, second representative, third line,
    #  character of last line (a,b,ae,be) with sign).
    rows = [
        (41, (3, 32, 25), (27, 28, 5), (10, 55, 55), (0, 0, -1, 0)),
        (31, (3, 32, 25), (57, 8, 55), (20, 20, 20), (0, 0, 0, -1)),
        (7, (25, 32, 3), (56, 55, 9), (6, 57, 57), (0, 1, 0, 0)),
    ]
    for g0, x, y, l, w in rows:
        v = glue(x, y)
        count = sum(j != 0 for j in v)
        for g in U:
            a, b, e = sgn(g % 4 == 1), sgn(g % 3 == 1), sgn(g % 5 in (1, 4))
            require(sig(x, g) == sig(Y, g) and sig(y, g) == sig(Y, g0*g))
            u = sig(l, g)
            require(u == {41: -a, 31: b, 7: -a*e}[g0])
            require(sum(act(v, g)) == (1 if u == -1 else count-1)*N)
            last = sum(i*j for i, j in zip(w, [a, b, a*e, b*e]))
            require(sig(x, g)+sig(y, g)+u+last == 0, g, g0)
            require((x[2]+y[2]) % N != 0)
        require([g for g in U if hol(y, g)] == {
            41: [1, 7, 13, 29, 37, 41, 43, 49],
            31: [11, 17, 19, 23, 31, 47, 53, 59],
            7: [7, 11, 23, 29, 41, 43, 47, 59],
        }[g0])
        print('CM', g0, x, y, v, count)

def lattice():
    # Basis (A,A',B,B',Y1,Y2,Y3,Y4), weights (a1,a2,b1,b2).
    basis = [(1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
             (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, -1, 1, 0)]
    rows = [(-1, -1, 0, 0, 1, 1, 0, 0), (0, 0, 1, -1, -1, 1, 0, 0),
            (0, -1, 1, 0, 0, 1, -1, 0), (0, -1, -1, 0, 1, 0, 0, 1)]
    def wt(v):
        return tuple(sum(a*b for a, b in zip(v, x)) for x in zip(*basis))
    for v in rows:
        require(not any(wt(v)))
    def reduce_relation(v):
        for i, r, s in [(7, rows[3], 1), (6, rows[2], -1), (4, rows[0], 1)]:
            v = tuple(k-s*v[i]*j for k, j in zip(v, r))
        require(v[5] % 2 == 0)
        v = tuple(k-(j+l)*(v[5]//2) for k, j, l in zip(v, *rows[:2]))
        require(not any(v))
    n = 0
    for d in product(range(-6, 7), repeat=4):
        a, x, b, y = wt((0, 0, 0, 0)+d)
        if (a+x) % 2 or (b+y) % 2:
            continue
        v = ((-a-x)//2, (-a+x)//2, (-b-y)//2, (-b+y)//2)+d
        require(not any(wt(v)))
        reduce_relation(v)
        n += 1
    print('Integral relation tests:', n)


def single_pencil():
    count = 0
    for i, j in product(permutations(range(4), 2), repeat=2):
        positive = [g for g in U if sum(act(P, g))+sum(act(Q, g)) == 3*N]
        require(len(positive) == 8)
        if all(all(act(P, g)[a]+act(Q, g)[b] >= N for a, b in zip(i, j))
               for g in positive):
            count += 1
    require(count == 0, count)
    print('One-pencil matches for the given two moving labels: 0/144')


if __name__ == '__main__':
    two_pencils()
    cm()
    lattice()
    single_pencil()
