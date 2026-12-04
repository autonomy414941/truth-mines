"""Classify the realization spaces of matroids whose systems all have dimension at most 1.

For each matroid every system is decomposed exactly (rigid.py for dimension 0, curves.py for dimension 1) into
components with their normalized chirotopes.  Two components with the same chirotope mean a disconnected
realization space.  Matroids with a system of dimension 2 or more are outside the class and are only counted.
Usage: classify_low_dimension.py ROWS WORKERS OUT_JSONL
"""
import collections, itertools, json, multiprocessing, sys, time

import sympy

from curves import OutOfTime, Piece, PlaneCurve, Quadratic, TimeLimit, Undecided, VerticalLines
from realization_spaces import Matroid, Space, dimension
from dimension import witness
from rigid import realizations

FRAME_SECONDS = 600


def frames(m):
    """The given frame first, then every other ordered-by-label 4-set with no three on a line."""
    yield m.frame
    for f in itertools.combinations(range(m.n), 4):
        if f != m.frame and not any(t in m.nonbases for t in itertools.combinations(f, 3)):
            yield f


def classify(row):
    """Classify with the frame of the row; if some system is not handled, or the frame takes more than FRAME_SECONDS,
    retry with every other frame, since the realization space does not depend on the frame."""
    m = Matroid.from_row(row)
    first = None
    for k, f in enumerate(frames(m)):
        limit = TimeLimit(FRAME_SECONDS)
        try:
            with limit:
                r = classify_matroid(Matroid(m.n, f, m.nonbases))
        except OutOfTime as e:
            if e.limit is not limit:
                raise
            r = {"status": "unhandled: more than %d seconds with this frame" % FRAME_SECONDS}
        except Exception as e:
            r = {"status": "error: " + repr(e)[:160]}
        if k:
            r["frame"] = list(f)
        if first is None:
            first = r
        if not r["status"].startswith(("unhandled", "error", "unresolved")):
            return r
    return first


def semidefinite(h, gens):
    """True if the polynomial h of total degree 2 satisfies h >= 0 on all of R^n or h <= 0 on all of R^n: the symmetric
    matrix of its homogenization is positive or negative semidefinite (all principal minors checked exactly)."""
    n = len(gens)
    P = sympy.Poly(h, *gens)
    M = sympy.zeros(n + 1, n + 1)
    for e, c in P.terms():
        idx = [i for i, k in enumerate(e) for _ in range(k)] + [n] * (2 - sum(e))
        i, j = idx
        if i == j:
            M[i, i] += c
        else:
            M[i, j] += sympy.Rational(c, 2)
            M[j, i] += sympy.Rational(c, 2)
    for sign in (1, -1):
        if all((sign * M).extract(list(S), list(S)).det() >= 0
               for size in range(1, n + 2) for S in itertools.combinations(range(n + 1), size)):
            return True
    return False


def singular_system(space, s):
    """A system of dimension at least 2 whose one remaining equation h, after elimination, is a semidefinite
    quadratic: every real zero of h is a minimum or a maximum, so the gradient of h vanishes there.  Returns the
    system with the partial derivatives added, which has the same real realizations as s (its dimension may still be
    2 or more), or None if this does not apply or s has a realization where an elimination coefficient vanishes."""
    piece = Piece(space, s)
    if piece.status != "ok" or len(piece.rem) != 1:
        return None
    h = piece.rem[0]
    if sympy.Poly(h, *piece.free).total_degree() != 2 or not semidefinite(h, piece.free):
        return None
    exc = piece.exceptional_realizations()
    if exc is None or exc > 0:
        return None
    factors = tuple(s["factors"]) + tuple(str(d) for d in (sympy.diff(h, v) for v in piece.free) if d != 0)
    gens = list(space.gens[:space.k])
    G = list(sympy.groebner([space.sym(f) for f in factors], *gens, order="lex"))
    return {"factors": factors, "groebner": G, "dim": -1 if G == [1] else dimension(G, gens)}


def low_systems(space, kinds):
    """The systems of the space, each of dimension at most 1, with the same real realizations as space.systems():
    a system of dimension at least 2 is replaced by its singular system when singular_system applies.  Returns
    (systems, None), or (None, status) when a witness shows dimension at least 2 or a system stays unresolved."""
    systems = space.systems()
    for s in systems:
        if s["dim"] >= 2:
            w = witness(space, s)
            if w is not None:
                return None, {"status": "outside: real dimension at least 2", "witness": w}
    out = []
    for s in systems:
        if s["dim"] >= 2:
            r = singular_system(space, s)
            if r is not None and r["dim"] >= 2:
                w = witness(space, r)
                if w is not None:
                    return None, {"status": "outside: real dimension at least 2", "witness": w}
            if r is None or r["dim"] >= 2:
                return None, {"status": "unresolved: a system of dimension %d without a witness" % s["dim"]}
            kinds["semidefinite systems reduced to their singular points"] += 1
            if r["dim"] < 0:
                continue
            s = r
        out.append(s)
    return out, None


def classify_matroid(m):
    space = Space(m)
    if space.status != "ok":
        return {"status": space.status}
    kinds = collections.Counter()
    systems, status = low_systems(space, kinds)
    if status is not None:
        return status
    comps = []
    for s in systems:
        if s["dim"] == 0:
            found = realizations(space, s["groebner"])
            if found is None:
                return {"status": "unhandled: rigid system not in shape position"}
            comps += [chi for _, chi in found]
            kinds["points"] += len(found)
            continue
        piece = Piece(space, s)
        if piece.status.startswith("unhandled"):
            return {"status": piece.status}
        exc = piece.exceptional_realizations()
        if exc is None or exc > 0:
            return {"status": "unhandled: realizations where an elimination denominator vanishes"}
        if piece.status.startswith("empty"):
            kinds["empty systems"] += 1
            continue
        if not piece.rem and len(piece.free) == 1:
            if any(piece.brs[t][0] != 0 for t in space.nb):
                return {"status": "error: a non-basis bracket does not vanish"}
            found = piece.components_one_free()
            kinds["rational arcs"] += len(found)
        elif len(piece.rem) == 1 and len(piece.free) == 2:
            h = piece.rem[0]
            for t in space.nb:
                num = piece.brs[t][0]
                if num != 0 and sympy.div(num, h, *piece.free)[1] != 0:
                    return {"status": "unhandled: a non-basis bracket is not a multiple of the curve"}
            if not set(piece.free) <= h.free_symbols:
                found = VerticalLines(piece).components()
                kinds["vertical line components"] += len(found)
            else:
                try:
                    q = Quadratic(piece)
                except ValueError as e:
                    if str(e) != "not quadratic in a free variable":
                        return {"status": "unhandled: " + str(e)}
                    q = PlaneCurve(piece)
                try:
                    found = q.components()
                except Undecided as e:
                    return {"status": "unhandled: " + str(e)}
                kinds["curve components" if isinstance(q, Quadratic) else "components of curves of higher degree"] += len(found)
        else:
            return {"status": "unhandled: %d free variables and %d equations" % (len(piece.free), len(piece.rem))}
        comps += found
    counts = collections.Counter(comps)
    shared = sum(1 for v in counts.values() if v > 1)
    return {"status": "decided", "dimension": max((s["dim"] for s in systems), default=0), "components": len(comps),
            "chirotopes": len(counts), "disconnected_chirotopes": shared, "kinds": dict(kinds)}


def work(row):
    start = time.time()
    try:
        r = classify(row)
    except Exception as e:
        r = {"status": "error: " + repr(e)[:160]}
    r["row"] = Matroid.from_row(row).row()
    r["seconds"] = round(time.time() - start, 1)
    return r


if __name__ == "__main__":
    rows = open(sys.argv[1]).read().split()
    stats = collections.Counter()
    with multiprocessing.Pool(int(sys.argv[2]), maxtasksperchild=20) as pool, open(sys.argv[3], "w") as out:
        for r in pool.imap_unordered(work, rows, chunksize=1):
            out.write(json.dumps(r) + "\n")
            key = r["status"]
            if key == "decided":
                key += " dim %d%s" % (r["dimension"], " DISCONNECTED" if r["disconnected_chirotopes"] else "")
            stats[key] += 1
    for k, v in sorted(stats.items()):
        print(v, k)
