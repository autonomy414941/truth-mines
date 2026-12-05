"""Write nullstellensatz-witnesses.txt for the offline 3-edge-choosability proof of G8.

H = L(G8).  A pair (I, d) with I a nonempty independent set of H and d an exponent vector on V(H) - I with
d_v <= 2 and sum d = |E(H - I)| is a witness when the coefficient of x^d in prod_{uv in E(H - I)} (x_u - x_v) is
nonzero.  It rules out every colour class S with I inside S and d_v <= 1 on N(I) & S: colour I with that colour
and finish by the Combinatorial Nullstellensatz.  The file lists, greedily, witnesses ruling out every vertex
set except the admissible classes, which are listed too.
Run: python3 nullstellensatz_witnesses.py > nullstellensatz-witnesses.txt"""
import itertools

E = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]
m = len(E)
HE = [(i, j) for i, j in itertools.combinations(range(m), 2) if set(E[i]) & set(E[j])]
nb = [0] * m
for i, j in HE:
    nb[i] |= 1 << j; nb[j] |= 1 << i
indep = [I for I in range(1, 1 << m) if all(not (nb[v] & I) for v in range(m) if I >> v & 1)]

def coefficients(I):
    """coefficients of the graph polynomial of H - I, exponents capped at 2, keyed by exponent tuples"""
    poly = {tuple([0] * m): 1}
    for u, v in HE:
        if I >> u & 1 or I >> v & 1:
            continue
        new = {}
        for d, c in poly.items():
            for w, s in ((u, 1), (v, -1)):
                if d[w] < 2:
                    e = list(d); e[w] += 1; e = tuple(e)
                    new[e] = new.get(e, 0) + s * c
        poly = {d: c for d, c in new.items() if c}
    return poly

candidates = []   # (I, capped mask on N(I), d)
for I in indep:
    NI = 0
    for v in range(m):
        if I >> v & 1:
            NI |= nb[v]
    NI &= ~I
    seen = {}
    for d in coefficients(I):
        cap = sum(1 << v for v in range(m) if NI >> v & 1 and d[v] == 2)
        if cap not in seen or sum(d) < 0:
            seen[cap] = d
    # keep only witnesses whose capped set is minimal for this I
    caps = sorted(seen, key=lambda c: bin(c).count("1"))
    minimal = [c for c in caps if not any(o != c and o & c == o for o in caps)]
    candidates += [(I, c, seen[c]) for c in minimal]

def rules_out(w, S):
    I, cap, d = w
    return I & ~S == 0 and cap & S == 0

remaining = [S for S in range(1, 1 << m) if any(rules_out(w, S) for w in candidates)]
admissible = [S for S in range(1, 1 << m) if not any(rules_out(w, S) for w in candidates)]
chosen = []
todo = set(remaining)
while todo:
    best = max(candidates, key=lambda w: sum(1 for S in todo if rules_out(w, S)))
    chosen.append(best)
    todo = {S for S in todo if not rules_out(best, S)}
print("# H = L(G8); vertex i of H is edge i of G8 in the order of README.md")
print("# admissible classes (vertex masks), then witnesses: I-mask followed by the exponents d_0 .. d_11")
print("admissible", " ".join(map(str, admissible)))
for I, cap, d in chosen:
    print("witness", I, " ".join(map(str, d)))
