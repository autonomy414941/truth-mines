#!/usr/bin/env python3
"""Independent audit of the 86-triple five-petal witness (f(3,5) >= 86).

Family: the 46 triples in five-petal-block.txt (digits are points 0..9),
plus point 10 with every pair inside A={0..4} and inside B={5..9},
plus a disjoint apex component: apex 'z' over two disjoint K5's.

A 5-sunflower is 5 distinct triples whose pairwise intersections all equal
one core K. Two independent checks are run:
  (A) direct backtracking over the definition;
  (B) the three caps: pair degree <= 4 (|K|=2), every point link has
      matching number <= 4 (|K|=1), family matching number <= 4 (|K|=0).
Run with --selftest to also check that corrupted families are rejected.
"""
import sys
from itertools import combinations
from pathlib import Path

R = 5          # petals
D = R - 1


def parse_block(text):
    toks = text.split()
    out = []
    for t in toks:
        if len(t) != 3 or not t.isdigit() or len(set(t)) != 3:
            raise ValueError(f"bad token {t!r}")
        out.append(frozenset(int(c) for c in t))
    return out


def build_family(block):
    A, B = range(5), range(5, 10)
    fam = list(block)
    for S in (A, B):
        fam += [frozenset({10, x, y}) for x, y in combinations(S, 2)]
    P, Q = [f"p{i}" for i in range(5)], [f"q{i}" for i in range(5)]
    for S in (P, Q):
        fam += [frozenset({"z", x, y}) for x, y in combinations(S, 2)]
    return fam


# ---------- (A) direct definition search ----------
def find_sunflower(fam, r=R):
    fam = list(fam)
    n = len(fam)

    def ext(chosen, core, start):
        if len(chosen) == r:
            return chosen
        for k in range(start, n):
            T = fam[k]
            if all(T & fam[c] == core for c in chosen):
                res = ext(chosen + [k], core, k + 1)
                if res:
                    return res
        return None

    for i in range(n):
        for j in range(i + 1, n):
            res = ext([i, j], fam[i] & fam[j], j + 1)
            if res:
                return [fam[k] for k in res]
    return None


# ---------- (B) three caps, by exact search ----------
def max_matching(sets):
    """Exact maximum number of pairwise disjoint sets (branch and bound)."""
    sets = [frozenset(s) for s in set(map(frozenset, sets))]
    best = 0

    def go(rem, size):
        nonlocal best
        best = max(best, size)
        if not rem or size + len(rem) <= best:
            return
        s, rest = rem[0], rem[1:]
        go([t for t in rest if not (t & s)], size + 1)  # take s
        go(rest, size)                                    # skip s

    go(sets, 0)
    return best


def caps(fam):
    pts = set().union(*fam)
    pdeg = {}
    for T in fam:
        for p in combinations(sorted(T, key=str), 2):
            pdeg[frozenset(p)] = pdeg.get(frozenset(p), 0) + 1
    links = {x: [T - {x} for T in fam if x in T] for x in pts}
    link_nu = {x: max_matching(L) for x, L in links.items()}
    return pdeg, links, link_nu, max_matching(fam)


def audit(fam, verbose=True):
    """Return list of failure strings (empty == certified)."""
    fails = []
    if len(set(fam)) != len(fam):
        fails.append("duplicate triples")
    if any(len(T) != 3 for T in fam):
        fails.append("non-triple member")
    pdeg, links, link_nu, nu = caps(list(set(fam)))
    cap_fails = []
    if max(pdeg.values()) > D:
        cap_fails.append(f"pair degree {max(pdeg.values())} > {D}")
    bad = {x: v for x, v in link_nu.items() if v > D}
    if bad:
        cap_fails.append(f"link matching > {D} at {bad}")
    if nu > D:
        cap_fails.append(f"matching number {nu} > {D}")
    fails += cap_fails
    sf = find_sunflower(set(fam))  # definition is about distinct triples
    if bool(sf) != bool(cap_fails):
        fails.append("METHODS DISAGREE")
    if sf:
        fails.append(f"sunflower found: {[sorted(T, key=str) for T in sf]}")
    if verbose:
        print(f"  triples={len(fam)} distinct={len(set(fam))} "
              f"maxpairdeg={max(pdeg.values())} maxlinknu={max(link_nu.values())} nu={nu}")
    return fails


def main():
    path = Path(__file__).with_name("five-petal-block.txt")
    block = parse_block(path.read_text())
    assert len(block) == 46 and len(set(block)) == 46, "block is not 46 distinct"
    fam = build_family(block)
    print("Witness audit:")
    fails = audit(fam)
    assert len(set(fam)) == 86

    # README pair-degree table on points 0..10 (block + triples through 10)
    core11 = fam[:66]
    deg = {frozenset(p): 0 for p in combinations(range(11), 2)}
    for T in core11:
        for p in combinations(sorted(T), 2):
            deg[frozenset(p)] += 1
    partners = {frozenset({i, i + 5}) for i in range(5)}
    table_ok = (all(deg[p] == 0 for p in partners) and deg[frozenset({1, 8})] == 2
                and sum(1 for p, d in deg.items() if d == 4) == 49
                and all(d in (0, 2, 4) for d in deg.values()))
    print(f"  README pair-degree table matches: {table_ok}")
    # link at 10 is two disjoint K5; each x<10 misses its partner in its link
    l10 = {T - {10} for T in core11 if 10 in T}
    k5 = {frozenset(p) for S in (range(5), range(5, 10)) for p in combinations(S, 2)}
    miss = all((x + 5) % 10 not in set().union(*(T for T in core11 if x in T))
               for x in range(10))
    print(f"  link(10)==2K5: {l10 == k5}; every x<10 misses partner: {miss}")
    print(f"  block matching number: {max_matching(core11)} (README: <=3)")

    # Prior recursion value at D=4 (arithmetic only; formula cited from Axante et al.)
    def C(Dd, q):
        return Dd * q + (Dd // 2) * (q // -(-Dd // 2))
    h, g = C(D, D), C(D, D - 1)
    rec = D * g + (D // 2) * D + h
    print(f"  h={h} g={g} recursion Dg+(D/2)D+h={rec}, D^3+D^2+D={D**3+D**2+D}")
    gen = D * (D + 1) * (2 * D + 1) // 3 + (D - (2 * D + 2) // 3) * D * (D + 1)
    print(f"  general lower construction at D=4: {gen}")
    ok = not fails and table_ok and l10 == k5 and miss and rec == 84
    print("VERDICT:", "CERTIFIED 86-triple 5-sunflower-free family" if ok else fails)

    if "--selftest" in sys.argv:
        selftest(block, fam)
    return 0 if ok else 1


def selftest(block, fam):
    print("Corruption tests (each must be rejected):")
    cases = {}
    cases["duplicate"] = fam + [fam[0]]
    # pair {0,1} already has degree 4; add a fresh triple through it
    extra = next(frozenset({0, 1, k}) for k in range(2, 11) if frozenset({0, 1, k}) not in fam)
    cases["pair degree"] = fam + [extra]
    # link(10) = 2K5 has matching 4; a cross edge 4-9 completes a 5-matching
    cases["link matching"] = fam + [frozenset({10, 4, 9})]
    cases["total matching"] = fam + [frozenset({"n1", "n2", "n3"})]
    cases["swap block triple"] = [frozenset({0, 5, 1}) if T == block[0] else T for T in fam]
    # find a single added triple that breaks ONLY the link cap (core size 1)
    pts = list(range(11)) + ["n1", "n2", "z", "p0"]
    for t in combinations(pts, 3):
        T = frozenset(t)
        if T in fam:
            continue
        f = audit(fam + [T], verbose=False)
        if f and all(x.startswith(("link", "sunflower")) for x in f):
            cases[f"link only {sorted(t, key=str)}"] = fam + [T]
            break
    else:
        raise AssertionError("no link-only corruption found")
    for name, F in cases.items():
        f = audit(F, verbose=False)
        print(f"  {name:18s} rejected={bool(f)}  {f[:2]}")
        assert f, name
    for bad in ("012 01", "012 0a3", "011"):
        try:
            parse_block(bad)
            raise AssertionError(f"parser accepted {bad!r}")
        except ValueError as e:
            print(f"  parser rejects {bad!r}: {e}")
    # positive control: removing a triple keeps the family certified
    assert not audit(fam[1:], verbose=False)
    print("  positive control (85 triples) accepted")
    print("SELFTEST PASSED")


if __name__ == "__main__":
    sys.exit(main())
