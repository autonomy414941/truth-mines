"""EXACT at constant error from a few small primes.

For L in [-n/2, n/2], the average over a set P of primes of [p divides L]/2 is 1/2 at L = 0
and at most (number of p in P dividing L)/(2|P|) otherwise.  Each summand is a real multiple
of the indicator of a linear form modulo p, hence has torus degree O(p) after rounding the
real coefficient to a multiple of p^(-l).  This script reports the worst error for
P = primes in (q, 16q] and l = 2, and checks the indicator congruence
R(t) = (1 - t^((p-1) l))^l = [p | t]  (mod p^l).
"""
import sys


def primes_upto(m):
    s = bytearray([1]) * (m + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(m ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(m + 1) if s[i]]


def check_congruence():
    for p in (3, 5, 7, 11):
        for l in (1, 2, 3):
            mod = p ** l
            for t in range(-3 * p, 3 * p + 1):
                r = pow(1 - pow(t, (p - 1) * l, mod), l, mod)
                assert r == (1 if t % p == 0 else 0), (p, l, t)
    print("indicator congruence modulo p^l: ok")


def worst(n, q, l=2):
    P = [p for p in primes_upto(16 * q) if p > q]
    rounding = sum(p ** (-l) for p in P)
    best = 0
    for L in range(1, n // 2 + 1):
        c = sum(1 for p in P if L % p == 0)
        best = max(best, c)
    err = best / (2 * len(P)) + rounding
    return len(P), best, err, 16 * q * l * l


if __name__ == "__main__":
    check_congruence()
    for e in (10, 14, 18, 22):
        n = 2 ** e
        for q in (e, 2 * e, 4 * e):
            cnt, best, err, deg = worst(n, q)
            print("n=2^%d q=%d |P|=%d max#divisors=%d error<=%.4f degree<=%d" % (e, q, cnt, best, err, deg))
