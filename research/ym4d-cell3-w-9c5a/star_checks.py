"""A persistent star of rough links, and its deterministic decay to a good endpoint.

Enumerate all ordered paths without assuming the star transfer formula.
Use exact fractions for the recurrence, plus independent full-lattice evaluations.
"""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import atan, cos, sin
from collections import Counter

import numpy as np

from stencil import E, ONE, adj, average, check, energy, expq, fresh, noise_cost, qmul, unit

DIRECTIONS = (1, 2, 3, 4, -1, -2, -3, -4)


def first_edge(direction):
    """Track whole paths, reducing every consecutive backtrack."""
    law = Counter()
    count = 0
    for z in product((-1, 0, 1), repeat=4):
        orders = list(permutations([i*x for i, x in enumerate(z, 1) if x]))
        w = Q(1, 16*2**sum(map(abs, z))*len(orders)**2)
        for start in orders:
            for end in orders:
                stack = []
                for v in start + (direction, direction) + tuple(-x for x in reversed(end)):
                    if stack and stack[-1] == -v:
                        stack.pop()
                    else:
                        stack.append(v)
                pos = [0]*4
                for v in stack:
                    pos[abs(v)-1] += 1 if v > 0 else -1
                    check(any(pos), 'nontrivial revisit')
                law[stack[0]] += w
                count += 1
    return count, law


def enumeration():
    rows = []
    for d in DIRECTIONS:
        count, row = first_edge(d)
        check(count == 10473 and sum(row.values()) == 1, 'probability')
        expect = [Q(15 + 12*(r == d) - 4*(r == -d), 128) for r in DIRECTIONS]
        check([row[r] for r in DIRECTIONS] == expect, 'exact row')
        rows.append(expect)
    print('first row times 128', [int(128*x) for x in rows[0]])
    tested = Counter()
    for subset in combinations(range(8), 4):
        x = [1-2*(i in subset) for i in range(8)]
        y = [sum(q*z for q, z in zip(row, x)) for row in rows]
        check(all(a*b >= Q(1, 16) for a, b in zip(x, y)), 'balanced stability')
        s = sum(1-x[i]*x[j] for i, j in combinations(range(8), 2) if j-i != 4)
        tested[s] += 1
    print('balanced patterns by Wilson action', sorted(tested.items()))
    check(tested == {24: 16, 28: 48, 32: 6}, 'action spectrum')


def put_star(l, dirs):
    u = fresh(l)
    for i in range(4):
        u[0, 0, 0, 0, i] = dirs[i]
        u[tuple(-E[i])+(i,)] = adj(dirs[i+4])
    return u


def orbit(t):
    angle = atan(t)
    return np.array([[cos(angle), sign*sin(angle), 0., 0.]
                     for sign in (1, -1) for _ in range(4)])


def explicit():
    rng = np.random.default_rng(905)
    x = unit(rng.normal(size=(8, 4)))
    for dirs in (x, np.vstack((x[:4], -x[:4])), orbit(8), orbit(.01)):
        y = 15*dirs.sum(0)/128+(3*dirs-np.roll(dirs, 4, axis=0))/32
        got = average(put_star(8, dirs))
        check(np.max(abs(got-put_star(4, y))) < 2.e-14, 'nonlinear path law')
    for t in (1/64, 1, 8, 64, 512, 4096):
        u = put_star(8, orbit(t))
        m = average(u)
        v = put_star(4, orbit(t/8))
        check(abs(energy(u)-24*t*t/(1+t*t)) < 2.e-13, 'orbit action')
        check(np.max(abs(unit(m)-v)) < 3.e-14, 'orbit recursion')
        check(noise_cost(m, v) < 1.e-25, 'deterministic loss')
        print('t, energy, minimum |M|, loss', t, float(energy(u)),
              float(np.linalg.norm(m, axis=-1).min()), noise_cost(m, v))
    # Non-centered, unbalanced sign pattern. It should not reproduce itself.
    alt = np.vstack((np.tile(ONE, (5, 1)), np.tile(-ONE, (3, 1))))
    check(noise_cost(average(put_star(8, alt)), put_star(4, alt)) > .5, 'unbalanced control')
    # Small-link perturbations along the unstable eigenvector.
    base = np.vstack((np.tile(ONE, (4, 1)), np.tile(-ONE, (4, 1))))
    eps = 1.e-6
    pert = unit(base + eps*np.array([0., 1., 0., 0.]))
    amplified = unit(average(put_star(8, pert)))[0, 0, 0, 0, 0, 1]/eps
    print('linear gain near sign split', float(amplified))
    check(abs(amplified-8.) < 1.e-7, 'linear gain')


def exact_depth():
    for k in (1, 4, 16, 64, 256):
        t = Q(8**k)
        initial = 24*t*t/(1+t*t)
        for _ in range(k):
            check(4*t*t/(1+t*t) > Q(19, 10)**2, 'bad chord')
            check((1+t*t/64)/(1+t*t) < Q(1, 4)**2, 'small mean')
            t /= 8
        check(t == 1 and initial < 24, 'postponed exit')
        t /= 8**5
        check(4*t*t/(1+t*t) < Q(1, 10000)**2, 'good endpoint')
        print('bad levels, bare cost ceiling per flag', k, float(initial/k))


if __name__ == '__main__':
    enumeration()
    explicit()
    exact_depth()
