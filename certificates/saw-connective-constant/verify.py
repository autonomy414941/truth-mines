"""Check a lower-bound certificate for the connective constant of Z^d in exact arithmetic.

    python3 verify.py WEIGHTS CERTIFICATE [--mu P/Q]

WEIGHTS has lines "P e N*2^-64": an upper bound N/2^64 for the loop weight w(A, e), where P is
a canonical path p_1;...;p_k, A is its set of sites and e a unit vector.  CERTIFICATE is JSON
with d, k, q, lambda = [num, den], mu_lower and a positive integer for each canonical state.
Either file may be xz-compressed (.xz).

The script takes the weights as given; weights.py certifies them (README, "Reproduce").  It
enumerates every state (all k-step self-avoiding paths ending at 0) up to symmetry, checks that
every pair (A, e) it needs has exactly one weight, of at least 1 (the empty loop alone
contributes 1), and that the files hold no other weights or states, checks M v <= lambda v at
every state, and checks mu_lower^(q-1) * lambda <= (2d - 1)^q, where mu_lower is an exact
rational written as a string, such as "23170387/5000000".  It prints CERTIFIED and the bound
mu >= mu_lower, or REFUTED and the first failure, and then exits with status 1.  --mu replaces
mu_lower.

Canonical form: the 2^d d! signed permutations of the axes act on sequences of vectors.  The
canonical image of a sequence renumbers the axes in the order in which they first become nonzero
along the sequence and makes each axis positive where it first becomes nonzero.
"""
import json
import lzma
import sys
from fractions import Fraction


def units(d):
    return [tuple((s if j == i else 0) for j in range(d)) for i in range(d) for s in (1, -1)]


def canon(seq):
    d = len(seq[0])
    order, sign = [], {}
    for p in seq:
        new = [i for i in range(d) if p[i] != 0 and i not in sign]
        if len(new) > 1:
            raise ValueError(f"two axes first used at once in {seq}")
        for i in new:
            order.append(i)
            sign[i] = 1 if p[i] > 0 else -1
    order += [i for i in range(d) if i not in sign]
    return tuple(tuple(sign.get(i, 1) * p[i] for i in order) for p in seq)


def step(s, e):
    """The state after the step e from state s, relative to the new endpoint."""
    return (tuple(-x for x in e),) + tuple(tuple(a - b for a, b in zip(p, e)) for p in s[:-1])


def states(d, k):
    """All k-step self-avoiding paths p_1, ..., p_k ending next to 0, in canonical form."""
    out = []
    origin = (0,) * d

    def rec(path, used):
        if len(path) == k:
            out.append(tuple(path))
            return
        for i in range(min(used + 1, d)):
            for sg in ((1, -1) if i < used else (1,)):
                p = tuple(c + (sg if j == i else 0) for j, c in enumerate(path[-1]))
                if p != origin and p not in path:
                    rec(path + [p], max(used, i + 1))

    rec([tuple((1 if j == 0 else 0) for j in range(d))], 1)
    return out


def point(s):
    return tuple(int(t) for t in s.split(","))


def points(s):
    return tuple(point(p) for p in s.split(";"))


def fmt(seq):
    return ";".join(",".join(map(str, p)) for p in seq)


def read(path):
    return (lzma.open(path, "rt") if path.endswith(".xz") else open(path)).read()


def refute(reason):
    print(f"REFUTED: {reason}")
    sys.exit(1)


def main():
    args = sys.argv[1:]
    mu = None
    if "--mu" in args:
        i = args.index("--mu")
        mu = Fraction(args[i + 1])
        del args[i:i + 2]
    wpath, cpath = args
    cert = json.loads(read(cpath), parse_constant=lambda c: refute(f"non-finite number {c} in the certificate"))
    d, k, q, (num, den) = cert["d"], cert["k"], cert["q"], cert["lambda"]
    if not all(type(x) is int for x in (d, k, q, num, den)) or d < 3 or k < 1 or q < 2 or num <= 0 or den <= 0:
        refute("d must be an integer of at least 3, k positive, q at least 2, lambda a pair of positive integers")
    lam = Fraction(num, den)
    if type(cert["mu_lower"]) is not str:
        refute("mu_lower must be an exact rational written as a string")
    mu = Fraction(cert["mu_lower"]) if mu is None else mu
    if mu <= 0:
        refute("mu must be positive")
    weights = {}
    for line in read(wpath).splitlines():
        P, e, u = line.split()
        n, scale = u.split("*2^")
        if scale != "-64" or int(n) < 1 << 64:
            refute(f"malformed weight line or weight below 1: {line!r}")
        key = (points(P), point(e))
        if key in weights:
            refute(f"two weights for {P} {e}")
        weights[key] = int(n)
    vec = {points(s): v for s, v in cert["vector"].items()}
    keys = states(d, k)
    if set(vec) != set(keys):
        refute("the vector entries are not exactly the states")
    used = set()
    for s in keys:
        if type(vec.get(s)) is not int or vec[s] <= 0:
            refute(f"no positive integer vector entry for state {s}")
    scale = 1 << (64 * q)  # weights are N/2^64, so w^q = N^q / 2^(64 q)
    for s in keys:
        total = 0
        for e in units(d):
            if e in s:
                continue
            key = canon(s + (e,))
            n = weights.get((key[:-1], key[-1]))
            used.add((key[:-1], key[-1]))
            if n is None:
                refute(f"no weight for path {fmt(s)}, e = {e}")
            t = canon(step(s, e))
            if t not in vec:
                refute(f"successor {fmt(t)} of {fmt(s)} is not a state")
            total += n ** q * vec[t]
        if total * lam.denominator > lam.numerator * scale * vec[s]:
            refute(f"(M v)(s) > lambda v(s) at state {fmt(s)}")
    if used != set(weights):
        refute("the weights file has weights that no state uses")
    if mu ** (q - 1) * lam > (2 * d - 1) ** q:
        refute(f"mu^(q-1) * lambda > (2d - 1)^q for mu = {mu}")
    t = mu.numerator * 10 ** 7 // mu.denominator  # mu rounded down to 7 decimals
    print(f"CERTIFIED: {len(keys)} states, d = {d}, k = {k}, q = {q}; mu(Z^{d}) >= {mu} >= {t // 10 ** 7}.{t % 10 ** 7:07d}")


if __name__ == "__main__":
    main()
