"""Check the correlation graph, hard-core collection and localization powers."""
from itertools import combinations, product
from math import exp, factorial, log
import numpy as np


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def macro_weights():
    for widths in [[15, 14, 21, 24, 20, 19], [8]*7]:
        R = min(widths)
        n = sum(widths)
        shift = (np.arange(n)[None, :]-np.arange(n)[:, None]) % n
        owners = np.repeat(np.arange(len(widths)), widths)
        M = np.eye(len(widths))[owners].T@(shift < R)/R
        check(max(abs(M.sum(axis=0)-1)) < 1.e-12, 'partition of weights')
        check(np.sum(M > 0, axis=0).max() <= 2, 'bounded overlap')
        for flags in product([0., 1.], repeat=len(widths)):
            sm = np.array(flags)@M
            check(max(abs(sm-np.roll(sm, 1))) <= 1/R+1.e-12, 'all partial sums are slow')
    print('unequal terminal tilings and all partial weights verified')


def subsets(S):
    return (frozenset(x) for n in range(len(S)+1) for x in combinations(sorted(S), n))


def connected_terms():
    # Gaussian characteristic functions as factors. Sum weights of every
    # selected support using two independent decompositions.
    N = 6
    V = frozenset(range(N))
    X = np.arange(N)
    C = .16**abs(X[None, :]-X[:, None])
    t = np.linspace(.11, .42, N)
    single = np.exp(-.5*t*t)
    def base(S):
        e = list(S)
        h = C[np.ix_(e, e)]
        return exp(-.5*t[e]@h@t[e])
    def edge(i, j):
        return exp(-C[i, j]*t[i]*t[j])-1
    def connected(S):
        parts = list(combinations(sorted(S), 2))
        total = 0.
        for mask in range(1 << len(parts)):
            sub = [p for i, p in enumerate(parts) if (mask >> i) & 1]
            touched = {min(S)}
            for _ in S:
                for i, j in sub:
                    if i in touched or j in touched:
                        touched.update([i, j])
            if touched == S:
                a = np.prod(single[list(S)])
                for i, j in sub:
                    a *= edge(i, j)
                total += a
        return total
    activities = {}
    z = {frozenset(): 1.}
    for S in subsets(V):
        if not S:
            continue
        activities[S] = connected(S)
        z[S] = sum(activities[A]*z[S-A] for A in subsets(S) if min(S) in A)
        check(abs(z[S]-base(S)) < 1.e-13, 'connectivity and exact partition')
    w = .025
    hard_core = sum(z[S]*w**len(S) for S in z)
    direct = sum(base(S)*w**len(S) for S in z)
    check(abs(hard_core-direct) < 1.e-12, 'hard-core gas')
    # Exact finite absolute tree sum on every support, reporting the total
    # size-two and larger connected weights.
    check(sum(abs(v) for S, v in activities.items() if len(S) >= 2) < .1,
          'connected mass in this numerical example')
    print('six-site complex test, hard-core partition and log', hard_core, log(hard_core))


def growing_powers():
    # Scalar dimensions m^28, norm m^5, inverse row bound m^29.
    for k in [1, 3, 17, 58, 1024]:
        m = 1 << k
        B = m**128
        check(m**29*m**50 < m**90, 'contraction scale')
        check(m**(28+12+5) < m**50, 'global barrier collar')
        check(m**(28+5) < m**34, 'small-field exponential tilt')
        check(m**(2*34+5+28) < B, 'rough Gaussian suppression')
        check(m**(2*51) < B, 'polymer smallness')
    print('growing support exponent checks passed')


if __name__ == '__main__':
    macro_weights()
    connected_terms()
    growing_powers()
