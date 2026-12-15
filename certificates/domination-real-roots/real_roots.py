"""Find the leafed graphs whose domination polynomial has only real roots.

Reads the output of leafed.c ("<graph6 of H> <u> <coefficients>"), tests
each distinct polynomial exactly with PARI, and checks every real-rooted
case against Oboudi's conjecture (Discrete Appl. Math. 2016, Conjecture 1):
a connected graph of order at least two whose domination polynomial has
only real roots is a sunlike graph G(v_1^{m_1}, ..., v_r^{m_r}), that is a
connected graph G with m_i in {1, 2} pendant vertices attached at every
vertex v_i.

    python3 real_roots.py [--emit FILE] leafed-H8.txt [more files]

The first pass over a file keeps only the distinct polynomials; the second
pass revisits the graphs whose polynomial has only real roots. Prints a
summary per file and every counterexample, if any, and exits non-zero if
any counterexample is found. With --emit, writes every graph with only real
roots in graph6 to FILE, so that nauty's labelg can count them up to
isomorphism.
"""
import sys

import cypari2

pari = cypari2.Pari()
SUNLIKE_FACTORS = {str(pari(f)) for f in ("x", "x+2", "x^2+3*x+1")}


def parse_graph6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return n, adj


def with_leaf(g6, u):
    """H with a leaf at u, or H itself when u is -1."""
    m, adj = parse_graph6(g6)
    if u < 0:
        return adj
    adj.append({u})
    adj[u].add(m)
    return adj


def is_sunlike(adj):
    """Connected graph: every vertex is a leaf or carries one or two leaves."""
    n = len(adj)
    if n == 2:
        return True
    leaves = {v for v in range(n) if len(adj[v]) == 1}
    for v in range(n):
        if v in leaves:
            continue
        pendant = sum(1 for w in adj[v] if w in leaves)
        if pendant not in (1, 2):
            return False
    return True


def graph6(adj):
    n = len(adj)
    bits = [1 if i in adj[j] else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    return chr(n + 63) + "".join(
        chr(63 + int("".join(map(str, bits[k:k + 6])), 2)) for k in range(0, len(bits), 6))


def polynomial(coeffs):
    return pari.Pol(list(reversed(coeffs)))


def real_rooted(f):
    squarefree = f / pari.gcd(f, f.deriv())
    return int(pari.polsturm(f)) == int(squarefree.poldegree())


def records(path):
    with open(path) as fh:
        for line in fh:
            g6, u, *coeffs = line.split()
            yield g6, int(u), tuple(int(c) for c in coeffs)


def main():
    args = sys.argv[1:]
    emit = None
    if args[:1] == ["--emit"]:
        emit = open(args[1], "w")
        args = args[2:]
    counterexamples = 0
    try:
        for path in args:
            distinct = {coeffs for _, _, coeffs in records(path)}
            factors_of = {}
            for coeffs in distinct:
                f = polynomial(list(coeffs))
                if real_rooted(f):
                    factors_of[coeffs] = {str(p) for p in pari.factor(f)[0]}
            real_pairs = 0
            for g6, u, coeffs in records(path):
                if coeffs not in factors_of:
                    continue
                real_pairs += 1
                adj = with_leaf(g6, u)
                if emit:
                    emit.write(graph6(adj) + "\n")
                sunlike = is_sunlike(adj)
                if not (factors_of[coeffs] <= SUNLIKE_FACTORS and sunlike):
                    counterexamples += 1
                    print("COUNTEREXAMPLE", path, g6, u, list(coeffs), sorted(factors_of[coeffs]),
                          "sunlike" if sunlike else "not sunlike")
            print(f"{path}: distinct polynomials passing Newton {len(distinct)}, "
                  f"real-rooted {len(factors_of)}, (H,u) pairs with real roots {real_pairs}",
                  flush=True)
    finally:
        if emit:
            emit.close()
    print("counterexamples", counterexamples)
    if counterexamples:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
