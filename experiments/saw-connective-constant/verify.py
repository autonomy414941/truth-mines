"""Check a lower-bound certificate for the connective constant of Z^3 in exact arithmetic.

    python3 verify.py WEIGHTS CERTIFICATE [--mu P/Q]

WEIGHTS has lines "A e N*2^-64": an upper bound N/2^64 for the loop weight w(A, e) of each
canonical pair (A, e).  CERTIFICATE is JSON with k, q, lambda = [num, den], mu_lower and a
positive integer for each canonical state.  Either file may be gzip-compressed.

The script takes the weights as given; weights.py certifies them (README, "Reproduce").  It
enumerates every state (all k-step self-avoiding paths ending at 0) up to symmetry, checks that
every pair (A, e) it needs has a weight of at least 1 (the empty loop alone contributes 1),
checks M v <= lambda v at every state, and checks mu_lower^(q-1) * lambda <= 5^q.  It prints
CERTIFIED and the bound mu >= mu_lower, or REFUTED and the first failure, and then exits with
status 1.  --mu replaces mu_lower.
"""
import gzip
import itertools
import json
import sys
from fractions import Fraction

UNIT = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
O = (0, 0, 0)
GROUP = [(p, s) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3)]


def act(g, p):
    perm, sg = g
    return (sg[0] * p[perm[0]], sg[1] * p[perm[1]], sg[2] * p[perm[2]])


def state_key(path):
    return min(tuple(act(g, p) for p in path) for g in GROUP)


def pair_key(A, e):
    return min((tuple(sorted(act(g, a) for a in A)), act(g, e)) for g in GROUP)


def point(s):
    return tuple(int(t) for t in s.split(","))


def points(s):
    return tuple(point(p) for p in s.split(";"))


def read(path):
    return (gzip.open(path, "rt") if path.endswith(".gz") else open(path)).read()


def refute(reason):
    print(f"REFUTED: {reason}")
    sys.exit(1)


def states(k):
    keys = set()

    def rec(path):
        if len(path) == k:
            keys.add(state_key(path))
            return
        for e in UNIT:
            p = (path[-1][0] + e[0], path[-1][1] + e[1], path[-1][2] + e[2])
            if p != O and p not in path:
                rec(path + [p])

    rec([(1, 0, 0)])
    return keys


def main():
    args = sys.argv[1:]
    mu = None
    if "--mu" in args:
        i = args.index("--mu")
        mu = Fraction(args[i + 1])
        del args[i:i + 2]
    wpath, cpath = args
    weights = {}
    for line in read(wpath).splitlines():
        A, e, u = line.split()
        n, scale = u.split("*2^")
        if scale != "-64" or int(n) < 1 << 64:
            refute(f"malformed weight line or weight below 1: {line!r}")
        weights[(points(A), point(e))] = int(n)
    cert = json.loads(read(cpath), parse_constant=lambda c: refute(f"non-finite number {c} in the certificate"))
    k, q, (num, den) = cert["k"], cert["q"], cert["lambda"]
    if not all(type(x) is int for x in (k, q, num, den)) or k < 1 or q < 2 or num <= 0 or den <= 0:
        refute("k must be a positive integer, q an integer of at least 2, lambda a pair of positive integers")
    lam = Fraction(num, den)
    mu = Fraction(cert["mu_lower"]) if mu is None else mu
    if mu <= 0:
        refute("mu must be positive")
    vec = {points(s): v for s, v in cert["vector"].items()}
    keys = states(k)
    for s in keys:
        if type(vec.get(s)) is not int or vec[s] <= 0:
            refute(f"no positive integer vector entry for state {s}")
    scale = 1 << (64 * q)  # weights are N/2^64, so w^q = N^q / 2^(64 q)
    for s in keys:
        total = 0
        for e in UNIT:
            if e in s:
                continue
            t = state_key(((-e[0], -e[1], -e[2]),) + tuple((p[0] - e[0], p[1] - e[1], p[2] - e[2]) for p in s[:-1]))
            n = weights.get(pair_key(s, e))
            if n is None:
                refute(f"no weight for A = {sorted(s)}, e = {e}")
            total += n ** q * vec[t]
        if total * lam.denominator > lam.numerator * scale * vec[s]:
            refute(f"(M v)(s) > lambda v(s) at state {s}")
    if mu ** (q - 1) * lam > 5 ** q:
        refute(f"mu^(q-1) * lambda > 5^q for mu = {mu}")
    print(f"CERTIFIED: {len(keys)} states, k = {k}, q = {q}; mu(Z^3) >= {mu} = {float(mu):.7f}")


if __name__ == "__main__":
    main()
