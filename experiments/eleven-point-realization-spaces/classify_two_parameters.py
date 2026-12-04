"""Decide connectedness of the realization spaces of constructible classes with two parameters.

A construction (steps as in experiments/smallest-disconnected-realization-space) with parameters x and y
parametrizes, for each chirotope chi of it, the realization space of chi by the open set P(chi) of parameter
values with normalized chirotope chi.  P(chi) is a union of components of the complement U of the zero sets of
the irreducible factors of the brackets that do not vanish identically, since the chirotope is constant on each
component.  plane_cells.py splits U into sectors, proves some of them connected, and labels them; the
chirotope of a sector follows from the signs of the factors.  If all sectors with the same chirotope get one
label, every realization space of the class is connected.  Otherwise the class is tried again with the roles of x
and y exchanged, which cuts the plane along the other axis; the components of U do not depend on the axis.  If
neither joins all sectors with the same chirotope, the class is reported as split.
Usage: classify_two_parameters.py CLASSES_JSONL WORKERS OUT_JSONL
"""
import collections
import itertools
import json
import multiprocessing
import os
import sys
import time

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "smallest-disconnected-realization-space"))

from constructions import Builder, cross, det  # noqa: E402
from plane_cells import Arrangement  # noqa: E402


def structure(steps):
    """Factors (canonical, positive leading coefficient), bracket structure and reference brackets."""
    b = Builder(2)
    for s in steps:
        if not b.add(tuple(s)):
            raise RuntimeError("degenerate construction")
    n = len(b.vecs)
    index, factors, brackets = {}, [], {}
    for t in itertools.combinations(range(n), 3):
        d = det(*(b.vecs[i] for i in t))
        if d == 0:
            brackets[t] = None
            continue
        content, fs = d.factor()
        sign = 1 if content > 0 else -1
        parts = []
        for f, e in fs:
            if f.leading_coefficient() < 0:
                f = -f
                sign *= (-1) ** e
            key = str(f)
            if key not in index:
                index[key] = len(factors)
                factors.append(f)
            parts.append((index[key], e))
        brackets[t] = (sign, parts)
    refs = []
    for i in range(4, n):
        refs.append(next(tuple(sorted((i, j, k))) for j, k in itertools.combinations(range(4), 2)
                         if brackets[tuple(sorted((i, j, k)))] is not None))
    return n, factors, brackets, refs


def chirotope(signs, brackets, refs):
    raw = {}
    for t, v in brackets.items():
        if v is None:
            raw[t] = 0
        else:
            s = v[0]
            for i, e in v[1]:
                s *= signs[i] ** e
            raw[t] = s
    flip = [1] * 4 + [raw[r] for r in refs]
    return tuple(raw[t] * flip[t[0]] * flip[t[1]] * flip[t[2]] for t in sorted(raw))


def exchange(f):
    """f(y, x) for a polynomial f(x, y)."""
    return f.context().from_dict({(e[1], e[0]): c for e, c in f.to_dict().items()})


def joined(factors, brackets, refs, exchanged):
    """(arrangement, sectors, chirotopes, chirotopes whose sectors are not all joined) in the given axes."""
    arr = Arrangement([exchange(f) for f in factors] if exchanged else factors)
    comps = arr.components()
    by_chi = collections.defaultdict(set)
    for (s, point, label) in comps.values():
        by_chi[chirotope(s, brackets, refs)].add(label)
    return arr, len(comps), len(by_chi), sum(1 for v in by_chi.values() if len(v) > 1)


def certificate(steps):
    """Data for the independent check in verify.py: the reduced vectors with the polynomial each was divided by,
    the factors, the factorization of every bracket, and the segments that join sectors."""
    b = Builder(2)
    gs = []
    for s in steps:
        v = b.candidate(tuple(s))
        if s[0] == "meet":
            a, bb, c, d = (b.vecs[i] for i in s[1:])
            w = cross(cross(a, bb), cross(c, d))
        elif s[0] == "line":
            w = tuple(b.vecs[s[1]][i] + b.gens[b.used] * b.vecs[s[2]][i] for i in range(3))
        else:
            w = (b.gens[b.used], b.gens[b.used + 1], b.one)
        g = next(w[i] // v[i] for i in range(3) if v[i] != 0)
        gs.append(g)
        b.add(tuple(s))
    n, factors, brackets, refs = structure(steps)

    def content(t):
        """The constant c with bracket = c * product of the stored factors."""
        d = det(*(b.vecs[i] for i in t))
        prod = d.context().from_dict({(0, 0): 1})
        for i, e in brackets[t][1]:
            prod *= factors[i] ** e
        return int((d // prod).to_dict()[(0, 0)])

    for exchanged in (False, True):
        arr, _, _, split = joined(factors, brackets, refs, exchanged)
        if not split:
            break
    poly = lambda p: sorted([[int(x) for x in e], int(c)] for e, c in p.to_dict().items())
    return {"steps": steps, "vectors": [[poly(c) for c in v] for v in b.vecs], "divisors": [poly(g) for g in gs],
            "factors": [poly(f) for f in factors],
            "brackets": [[list(t), None if v is None else [content(t), [[int(i), int(e)] for i, e in v[1]]]] for t, v in sorted(brackets.items())],
            "exchanged": exchanged,
            "segments": [[[str(p[0]), str(p[1])], [str(q[0]), str(q[1])]] for p, q in arr.segments]}


def classify(steps):
    n, factors, brackets, refs = structure(steps)
    for exchanged in (False, True):
        _, sectors, chis, split = joined(factors, brackets, refs, exchanged)
        if not split:
            break
    return {"points": n, "factors": len(factors), "sectors": sectors, "chirotopes": chis, "split_chirotopes": split,
            "exchanged": exchanged, "status": "connected" if not split else "split"}


def work(item):
    start = time.time()
    try:
        r = classify(item["steps"])
    except Exception as e:
        r = {"status": "error: " + repr(e)[:160]}
    r["steps"] = item["steps"]
    r["seconds"] = round(time.time() - start, 2)
    return r


if __name__ == "__main__":
    items = [json.loads(l) for l in open(sys.argv[1])]
    items = [it for it in items if it.get("params") == 2]
    stats = collections.Counter()
    with multiprocessing.Pool(int(sys.argv[2]), maxtasksperchild=200) as pool, open(sys.argv[3], "w") as out:
        for done, r in enumerate(pool.imap_unordered(work, items, chunksize=8), 1):
            out.write(json.dumps(r) + "\n")
            stats[r["status"]] += 1
            if done % 5000 == 0:
                print(json.dumps({"done": done, **stats}), flush=True)
    print(json.dumps({"classes": len(items), **stats}), flush=True)
