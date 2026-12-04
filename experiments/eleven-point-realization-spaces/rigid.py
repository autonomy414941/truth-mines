"""Exact real realizations of matroids whose systems are all 0-dimensional.

For each system and each irreducible factor q of its elimination polynomial that divides no basis bracket, the
radical of the system plus q is brought into shape position, possibly after adjoining z = sum c_i p_i: then
q(z) = 0 and p_i = g_i(z).  Every real root of q gives a configuration whose coordinates lie in Q[z]/(q); its
brackets are decided exactly at the root.  The configuration is a realization if no basis bracket vanishes.
"""
import itertools

import sympy

from exact import RealRoot, X, real_roots
from realization_spaces import Space

Z = sympy.Symbol("z")


def radical(polys, gens):
    """Radical of a 0-dimensional ideal (Seidenberg's lemma)."""
    extra = []
    for v in range(len(gens)):
        order = [g for u, g in enumerate(gens) if u != v] + [gens[v]]
        H = list(sympy.groebner(polys, *order, order="lex"))
        uni = [h for h in H if sympy.Poly(h, *order).free_symbols <= {gens[v]}]
        if uni:
            extra.append(sympy.sqf_part(uni[-1]))
    return list(sympy.groebner(list(polys) + extra, *gens, order="lex"))


def shape(G, gens, skip):
    """[(q, {i: g_i})] with q irreducible in the last generator, or None if not in shape position."""
    k = len(gens)
    last = gens[-1]
    uni = [g for g in G if sympy.Poly(g, *gens).free_symbols <= {last}]
    if len(uni) != 1:
        return None
    out = []
    for q, _ in sympy.factor_list(uni[0], last)[1]:
        if sympy.expand(q) in skip or sympy.expand(-q) in skip:
            continue
        H = radical(list(G) + [q], gens)
        if H == [1]:
            continue
        sol = {}
        for h in H:
            P = sympy.Poly(h, *gens)
            lead = next(u for u, e in enumerate(P.monoms()[0]) if e)
            if lead == k - 1:
                continue
            a = sympy.expand(h).coeff(gens[lead], 1)
            if not a.is_number or P.degree(gens[lead]) != 1 or any(P.degree(gens[u]) for u in range(k - 1) if u != lead):
                return None
            sol[lead] = sympy.expand(-(sympy.expand(h) - a * gens[lead]) / a)
        if len(sol) != k - 1:
            return None
        out.append((sympy.Poly(q, last), sol))
    return out


def parametrize(space, G):
    """[(q(z), [p_0(z), ..., p_{k-1}(z)])] covering the real solutions of the 0-dimensional system G."""
    gens = list(space.gens[:max(space.k, 1)])
    skip = {sympy.expand(space.sym(f)) for f in space.nonzero}
    if not G:
        return [(sympy.Poly(Z, Z), [sympy.Integer(0)] * len(gens))]
    return parametrize_ideal(G, gens, skip)


def parametrize_ideal(G, gens, skip=frozenset()):
    """[(q(z), [g_0(z), ..., g_{k-1}(z)])] covering the solutions of the 0-dimensional ideal with lex Groebner basis
    G in gens, leaving out the irreducible factors of the eliminating polynomial that are in skip; None if no shape
    position is found.  The generators must not include z."""
    gens = list(gens)
    if Z in gens:
        raise ValueError("the generators include z")
    for attempt in range(0, 6):
        if attempt == 0:
            H, hg = G, gens
        else:
            form = Z - sum((attempt * (u + 1) + u * u) * g for u, g in enumerate(gens))
            hg = gens + [Z]
            H = list(sympy.groebner(list(G) + [form], *hg, order="lex"))
        sh = shape(H, hg, skip)
        if sh is None:
            continue
        out = []
        for q, sol in sh:
            qz = sympy.Poly(q.as_expr().subs(hg[-1], Z), Z)
            coords = []
            for u in range(len(gens)):
                e = hg[-1] if (attempt == 0 and u == len(gens) - 1) else sol[u]
                coords.append(sympy.expand(sympy.sympify(e).subs(hg[-1], Z)))
            out.append((qz, coords))
        return out
    return None


def realizations(space, G):
    """Exact real realizations of one 0-dimensional system: [(RealRoot, normalized chirotope)]."""
    par = parametrize(space, G)
    if par is None:
        return None
    out = []
    for qz, coords in par:
        subs = {space.gens[u]: coords[u] for u in range(len(coords))}
        vec = [[sympy.Poly(space.sym(c).subs(subs), Z, domain="QQ").rem(qz) for c in v] for v in space.vecs]
        brs = {}
        for t in itertools.combinations(range(space.matroid.n), 3):
            a, b, c = (vec[i] for i in t)
            d = (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                 + a[2] * (b[0] * c[1] - b[1] * c[0])).rem(qz)
            brs[t] = d
        for r in real_roots(qz.as_expr().subs(Z, X)):
            raw = {t: r.sign(d.as_expr().subs(Z, X)) for t, d in brs.items()}
            if {t for t, s in raw.items() if s == 0} != space.nb:
                continue
            out.append((r, space.normalized(raw)))
    return out


def classify(row):
    """Exact classification of a matroid whose systems are all 0-dimensional; None otherwise."""
    from realization_spaces import Matroid
    space = Space(Matroid.from_row(row))
    if space.status != "ok":
        return {"row": row, "status": space.status}
    systems = space.systems()
    if any(s["dim"] != 0 for s in systems):
        return None
    reals = []
    for s in systems:
        found = realizations(space, s["groebner"])
        if found is None:
            return {"row": row, "status": "not in shape position"}
        reals += found
    chis = {}
    for r, chi in reals:
        chis.setdefault(chi, []).append(r)
    return {"row": row, "status": "rigid", "realizations": len(reals), "chirotopes": len(chis),
            "shared": [[[str(r.m.as_expr()), str(r.lo), str(r.hi)] for r in rs] for rs in chis.values() if len(rs) > 1]}
