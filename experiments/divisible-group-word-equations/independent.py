#!/usr/bin/env python3
"""Exhaustive comparison of two definitions on words over {X, A}.

Totally decomposable: built from "X" by adjoining "A" at either end, or by
replacing the whole word v with (v A^k)^(r-1) v for r >= 2, k >= 0.

Cyclotomic filter: strip exterior A's; a_i counts the A's before X number
i+1; P(x, y) = sum_i x^i y^a_i. The word passes if P is a (possibly empty)
product of Phi_m(x^u y^v) with m >= 2, u >= 1, v >= 0, gcd(u, v) = 1.

Words without X fail both. All arithmetic is exact over Z. A polynomial is
a dict {(i, j): c} meaning sum c x^i y^j with nonzero c.
"""
import sys
from itertools import product
from math import gcd

MAXLEN = 13
ONE = {(0, 0): 1}
FAILURES = []
_CYCLOTOMIC = {}


def divide(p, f):
    """Return p / f if f divides p in Z[x, y], else None.

    Uses lex order with x > y; f must have leading coefficient 1. With a
    single divisor the remainder is zero exactly when f divides p, so a
    leading term not divisible by lead(f) proves non-divisibility.
    """
    lead = max(f)
    if f[lead] != 1:
        raise ValueError("divisor must be monic in lex order")
    p, q = dict(p), {}
    while p:
        top = max(p)
        e = (top[0] - lead[0], top[1] - lead[1])
        if e[0] < 0 or e[1] < 0:
            return None
        c = p[top]
        q[e] = c
        for (i, j), d in f.items():
            key = (i + e[0], j + e[1])
            val = p.get(key, 0) - c * d
            if val:
                p[key] = val
            else:
                p.pop(key, None)
    return q


def cyclotomic(m):
    """Phi_m(x), from x^m - 1 = product over d | m of Phi_d(x)."""
    if m not in _CYCLOTOMIC:
        p = {(m, 0): 1, (0, 0): -1}
        for d in range(1, m):
            if m % d == 0:
                p = divide(p, cyclotomic(d))
                if p is None:
                    raise ArithmeticError(f"inexact division building Phi_{m}")
        _CYCLOTOMIC[m] = p
    return _CYCLOTOMIC[m]


def substitute(phi, u, v):
    """phi(x^u y^v) for a polynomial phi in x alone."""
    return {(u * i, v * i): c for (i, _), c in phi.items()}


def word_poly(word):
    """P(x, y) of the word after stripping exterior A's; None without X."""
    core = word.strip("A")
    if not core:
        return None
    p, a = {}, 0
    for ch in core:
        if ch == "A":
            a += 1
        else:
            p[(len(p), a)] = 1
    return p


def is_product(p, factors, start=0):
    """Whether p is a product of factors[start:], repetition allowed.

    Factors are tried in nondecreasing index order, so each multiset of
    factors is considered once. Every factor has positive x-degree, so
    the recursion terminates.
    """
    if p == ONE:
        return True
    for idx in range(start, len(factors)):
        q = divide(p, factors[idx])
        if q is not None and is_product(q, factors, idx):
            return True
    return False


def passes_filter(word):
    p = word_poly(word)
    if p is None:
        return False
    n = len(p)  # number of X's
    degy = max(j for _, j in p)
    factors = []
    for m in range(2, n + 1):
        phi = cyclotomic(m)
        deg = max(phi)[0]
        for u in range(1, n // m + 1):
            # At y = 1, P = (x^n - 1)/(x - 1), and Phi_m(x^u) has a root of
            # order m*u, so m*u must divide n.
            if n % (m * u):
                continue
            # y-degrees add under multiplication: v * deg(Phi_m) <= deg_y P.
            for v in range(degy // deg + 1):
                if gcd(u, v) == 1:
                    factors.append(substitute(phi, u, v))
    return is_product(p, factors)


def decomposable_words(maxlen):
    """All totally decomposable words of length <= maxlen.

    Every rule lengthens the word, so all words of a given length are
    known before that length is expanded.
    """
    found = {"X"}
    for n in range(1, maxlen + 1):
        for v in [w for w in found if len(w) == n]:
            new = ["A" + v, v + "A"]
            for r in range(2, maxlen // n + 1):
                for k in range((maxlen - r * n) // (r - 1) + 1):
                    new.append((v + "A" * k) * (r - 1) + v)
            found.update(w for w in new if len(w) <= maxlen)
    return found


def check(name, got, want):
    passed = got == want
    if not passed:
        FAILURES.append(name)
    print(("ok   " if passed else "FAIL ") + name)


def poly(*terms):
    """Polynomial from (coefficient, x-exponent, y-exponent) triples."""
    return {(i, j): c for c, i, j in terms}


POSITIVE = ["X", "AXA", "AAX", "XX", "XAX", "XAAX", "XAXAX", "XAXXAX",
            "XXAXX", "XAAXAAXA", "XXXAXXX", "XXXXXX", "XXAXXAAXXAXX"]
NEGATIVE = ["", "A", "AAA", "XXAX", "XAXX", "AXAXXA", "XAXXX", "XXXXAXX",
            "AXXXXAXXA"]


def self_tests(decomposable):
    check("Phi_2", cyclotomic(2), poly((1, 1, 0), (1, 0, 0)))
    check("Phi_6", cyclotomic(6), poly((1, 2, 0), (-1, 1, 0), (1, 0, 0)))
    check("Phi_9", cyclotomic(9), poly((1, 6, 0), (1, 3, 0), (1, 0, 0)))
    check("Phi_10", cyclotomic(10),
          poly((1, 4, 0), (-1, 3, 0), (1, 2, 0), (-1, 1, 0), (1, 0, 0)))
    check("Phi_12", cyclotomic(12), poly((1, 4, 0), (-1, 2, 0), (1, 0, 0)))
    check("(x^3 y^3 + 1) / (x y + 1)",
          divide(poly((1, 3, 3), (1, 0, 0)), poly((1, 1, 1), (1, 0, 0))),
          poly((1, 2, 2), (-1, 1, 1), (1, 0, 0)))
    check("(1 + x + x^2 y) / (1 + x) is inexact",
          divide(poly((1, 0, 0), (1, 1, 0), (1, 2, 1)), cyclotomic(2)), None)
    check("P of AXXAXXA", word_poly("AXXAXXA"),
          poly((1, 0, 0), (1, 1, 0), (1, 2, 1), (1, 3, 1)))
    check("P of AAA", word_poly("AAA"), None)
    for word in POSITIVE + NEGATIVE:
        want = word in POSITIVE
        check(f"decomposable {word!r} is {want}", word in decomposable, want)
        check(f"filter {word!r} is {want}", passes_filter(word), want)


def main():
    decomposable = decomposable_words(MAXLEN)
    self_tests(decomposable)
    columns = ["length", "words", "with_X", "decomposable", "filter",
               "both", "only_decomposable", "only_filter"]
    print(" ".join(columns))
    total = [0] * 7
    mismatches = []
    for n in range(MAXLEN + 1):
        row = [0] * 7
        for letters in product("XA", repeat=n):
            word = "".join(letters)
            d, f = word in decomposable, passes_filter(word)
            flags = (True, "X" in word, d, f, d and f, d and not f, f and not d)
            row = [a + b for a, b in zip(row, flags)]
            if d != f:
                mismatches.append(word)
        total = [a + b for a, b in zip(total, row)]
        print(n, *row)
    print("total", *total)
    check("all words enumerated", total[0], 2 ** (MAXLEN + 1) - 1)
    check("generated decomposable set matches enumeration",
          len(decomposable), total[2])
    print("mismatches:", len(mismatches))
    for word in mismatches[:50]:
        side = "decomposable only" if word in decomposable else "filter only"
        print("  mismatch", repr(word), side)
    print("self-test failures:", len(FAILURES))
    if mismatches:
        print(f"result: the definitions disagree on {len(mismatches)} "
              f"words of length <= {MAXLEN}")
    else:
        print(f"result: the definitions agree on all {total[0]} "
              f"words of length <= {MAXLEN}")
    sys.exit(1 if FAILURES or mismatches else 0)


if __name__ == "__main__":
    main()
