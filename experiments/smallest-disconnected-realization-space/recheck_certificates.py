"""Check disconnection certificates with sympy alone, independently of constructions.py and separate.py.

    python3 recheck_certificates.py CERTIFICATES.jsonl [FIRST] [COUNT]

Each line of the file holds a construction ("steps"), two rational parameter values p1 and p2, and the polynomials
("reasons") claimed to have opposite signs at them.  For each certificate the script rebuilds the construction from
the definitions in the README, with the same convention as constructions.py: a vector is divided by the gcd of its
coordinates (integer content included, positive leading coefficient in lex order p0 > p1 > p2) only when that gcd
has positive degree.  It rejects malformed input (unknown steps, point numbers out of range, a wrong number of
parameters, polynomials that are not exact integer polynomials in the parameters), and checks, in exact arithmetic:

  1. every step is nondegenerate: the points of a line step are distinct, the two lines of a meet are distinct
     lines, and no new point equals an earlier one;
  2. the brackets that vanish at p1, and those that vanish at p2, are exactly the brackets that vanish identically;
  3. the chirotopes at p1 and p2 agree up to reorientation (a solution r of r_i r_j r_k = chi1(ijk) chi2(ijk));
  4. some claimed polynomial f divides a bracket that does not vanish identically, and f(p1) f(p2) < 0.

It checks only certificates of kind (a).  It prints one line per certificate and a final count, and exits with
status 1 unless every certificate in the range passes.
"""
import itertools
import json
import sys

import sympy as sp

FRAME = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def det(u, v, w):
    return sum(a * b for a, b in zip(u, cross(v, w)))


def is_zero(v):
    return all(c.is_zero for c in v)


ARITY = {"line": 2, "plane": 0, "meet": 4}


def construct(steps):
    """The vectors of a construction as sympy polynomials in p0, p1, ..., or a description of what is wrong."""
    for i, s in enumerate(steps):
        if not (isinstance(s, list) and s and s[0] in ARITY and len(s) == 1 + ARITY[s[0]]
                and all(isinstance(j, int) and 0 <= j < 4 + i for j in s[1:])):
            return (), "step %d is malformed: %s" % (i, s)
    k = sum(1 if s[0] == "line" else 2 if s[0] == "plane" else 0 for s in steps)
    gens = sp.symbols("p0:%d" % max(k, 1))
    poly = lambda e: sp.Poly(e, *gens, domain="ZZ")
    vecs = [[poly(c) for c in f] for f in FRAME]
    used = 0
    for s in steps:
        if s[0] == "line":
            a, b = vecs[s[1]], vecs[s[2]]
            if is_zero(cross(a, b)):
                return gens, "line step %s through equal points" % s
            v = [a[i] + poly(gens[used]) * b[i] for i in range(3)]
            used += 1
        elif s[0] == "plane":
            v = [poly(gens[used]), poly(gens[used + 1]), poly(1)]
            used += 2
        else:
            l1, l2 = cross(vecs[s[1]], vecs[s[2]]), cross(vecs[s[3]], vecs[s[4]])
            if is_zero(l1) or is_zero(l2) or is_zero(cross(l1, l2)):
                return gens, "meet step %s of equal points or equal lines" % s
            v = cross(l1, l2)
        g = sp.gcd(sp.gcd(v[0], v[1]), v[2])
        if g.total_degree() > 0:
            v = [sp.div(c, g)[0] for c in v]
        if any(is_zero(cross(v, w)) for w in vecs):
            return gens, "step %s repeats a point" % s
        vecs.append(v)
    return gens, vecs


def exact_polynomial(text, gens):
    """The integer polynomial that text denotes in the parameters, or None if text is anything else."""
    names = {str(g): g for g in gens}
    if not set(text) <= set("0123456789p+-*^() ") or not text.strip():
        return None
    try:
        expr = sp.sympify(text.replace("^", "**"), locals=names)
    except (sp.SympifyError, SyntaxError, TypeError):
        return None
    if expr.atoms(sp.Float) or not expr.free_symbols <= set(gens):
        return None
    f = sp.Poly(expr, *gens)
    if f.is_zero or f.total_degree() == 0 or f.domain != sp.ZZ:
        return None
    return f


def signs_at(vecs, gens, point):
    at = dict(zip(gens, point))
    values = [[c.as_expr().subs(at) for c in v] for v in vecs]
    return {t: sp.sign(det(*(values[i] for i in t))) for t in itertools.combinations(range(len(vecs)), 3)}


def reorientation(chi1, chi2, n):
    """A set of elements whose reorientation turns chi1 into chi2, as a bit mask, or None if there is none."""
    rows = []
    for t, s in chi1.items():
        if s != 0:
            rows.append((1 << t[0]) | (1 << t[1]) | (1 << t[2]) | (int(s != chi2[t]) << n))
    pivots = {}
    for row in rows:
        for bit, prow in pivots.items():
            if row >> bit & 1:
                row ^= prow
        low = row & ((1 << n) - 1)
        if low == 0:
            if row >> n & 1:
                return None
            continue
        bit = low.bit_length() - 1
        for b, prow in list(pivots.items()):
            if prow >> bit & 1:
                pivots[b] = prow ^ row
        pivots[bit] = row
    return sum(1 << bit for bit, prow in pivots.items() if prow >> n & 1)


def verify(cert):
    gens, vecs = construct(cert["steps"])
    if isinstance(vecs, str):
        return vecs
    n = len(vecs)
    k = sum(1 if s[0] == "line" else 2 if s[0] == "plane" else 0 for s in cert["steps"])
    if cert.get("n", n) != n or cert.get("params", k) != k:
        return "the certificate states n = %s and params = %s, the construction has %d and %d" % (
            cert.get("n"), cert.get("params"), n, k)
    if not all(len(cert[key]) == k for key in ("p1", "p2")):
        return "p1 and p2 must have exactly %d coordinates" % k
    brackets = {t: det(*(vecs[i] for i in t)) for t in itertools.combinations(range(n), 3)}
    zero = {t for t, b in brackets.items() if b.is_zero}
    p1, p2 = ([sp.Rational(x) for x in cert[key]] for key in ("p1", "p2"))
    chi1, chi2 = signs_at(vecs, gens, p1), signs_at(vecs, gens, p2)
    for name, chi in (("p1", chi1), ("p2", chi2)):
        if {t for t, s in chi.items() if s == 0} != zero:
            return "the zero set at %s is not the set of identically vanishing brackets" % name
    if reorientation(chi1, chi2, n) is None:
        return "the chirotopes at p1 and p2 differ by more than a reorientation"
    for label, text in cert["reasons"]:
        f = exact_polynomial(text, gens)
        if label != "opposite signs" or f is None:
            continue
        divides = [t for t, b in brackets.items() if t not in zero and sp.div(b, f)[1].is_zero]
        at = lambda p: f.as_expr().subs(dict(zip(gens, p)))
        if divides and at(p1) * at(p2) < 0:
            return "ok: %s divides bracket %s and has signs %d, %d" % (text, divides[0], sp.sign(at(p1)),
                                                                     sp.sign(at(p2)))
    return "no claimed polynomial divides a bracket and changes sign"


def main():
    lines = open(sys.argv[1]).read().splitlines()
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    count = int(sys.argv[3]) if len(sys.argv) > 3 else len(lines)
    passed = 0
    for i, line in enumerate(lines[first:first + count], first):
        result = verify(json.loads(line))
        passed += result.startswith("ok")
        print(i, result, flush=True)
    total = len(lines[first:first + count])
    print("verified %d of %d" % (passed, total))
    sys.exit(0 if passed == total else 1)


if __name__ == "__main__":
    main()
