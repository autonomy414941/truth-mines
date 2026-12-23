# Small library: partitions, S_n characters (Murnaghan-Nakayama), Kronecker and LR coefficients, RSK.
import sys, itertools, functools
from fractions import Fraction
from math import factorial
from collections import defaultdict, Counter

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p

def conj(lam):
    if not lam: return ()
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0]))

def zee(rho):
    c = Counter(rho); z = 1
    for k, m in c.items():
        z *= k**m * factorial(m)
    return z

# Murnaghan-Nakayama via beta-numbers
@functools.lru_cache(maxsize=None)
def chi(lam, rho):
    # lam partition (tuple), rho cycle type (tuple, any order -> sort)
    if not rho:
        return 1 if not lam else 0
    r = rho[0]; rest = rho[1:]
    l = len(lam)
    beta = [lam[i] + (l - 1 - i) for i in range(l)]  # strictly decreasing
    bset = set(beta)
    tot = 0
    for i, b in enumerate(beta):
        nb = b - r
        if nb < 0 or nb in bset: continue
        # sign = (-1)^(number of beta strictly between nb and b)
        cnt = sum(1 for x in beta if nb < x < b)
        newbeta = sorted([x for x in beta if x != b] + [nb], reverse=True)
        newlam = tuple(newbeta[j] - (l - 1 - j) for j in range(l))
        newlam = tuple(x for x in newlam if x > 0)
        tot += (-1)**cnt * chi(newlam, rest)
    return tot

def dimf(lam):
    return chi(lam, (1,) * sum(lam))

@functools.lru_cache(maxsize=None)
def kron(lam, mu, nu):
    n = sum(lam)
    assert sum(mu) == n and sum(nu) == n
    tot = Fraction(0)
    for rho in partitions(n):
        tot += Fraction(chi(lam, rho) * chi(mu, rho) * chi(nu, rho), zee(rho))
    assert tot.denominator == 1
    return int(tot)

def rsk(perm):
    """Row insertion of a word (tuple of ints). Returns (P, Q) as tuples of tuples."""
    P = []; Q = []
    for idx, x in enumerate(perm):
        r = 0
        while True:
            if r == len(P):
                P.append([x]); Q.append([idx + 1]); break
            row = P[r]
            # find first element > x
            lo, hi = 0, len(row)
            while lo < hi:
                mid = (lo + hi) // 2
                if row[mid] > x: hi = mid
                else: lo = mid + 1
            if lo == len(row):
                row.append(x); Q[r].append(idx + 1); break
            x, row[lo] = row[lo], x
            r += 1
    return tuple(tuple(r) for r in P), tuple(tuple(r) for r in Q)

def shape(perm):
    P, _ = rsk(perm)
    return tuple(len(r) for r in P)

def compose(s, t):
    # (s*t)(i) = s(t(i)), perms as tuples of 1..n in one-line notation
    return tuple(s[t[i] - 1] for i in range(len(s)))

def inverse(s):
    inv = [0] * len(s)
    for i, x in enumerate(s):
        inv[x - 1] = i + 1
    return tuple(inv)
