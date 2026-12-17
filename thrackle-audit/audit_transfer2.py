"""Transfer soundness, part 2: genus-0 patterns from the independent C6 census
and from independent stochastic hill-climbing (maximizing face count under
my_genus), checked against every FourEdgeCNFBuilder clause + 4K2 instances.
"""
import json, random, re, sys
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te
from audit_diff import my_genus, random_pattern
from audit_transfer import assignment_values, check_clauses

LAWS = json.load(open(_os.path.join(_here,"upstream","laws_4edge.json")))

def faces_of(n, edges, orders, signs, vrots):
    return my_genus(n, edges, orders, signs, vrots)[3]

def hillclimb(rng, n, edges, model, restarts=60, steps=4000):
    m = len(edges)
    best_global = None
    for _ in range(restarts):
        orders, signs, vrots = random_pattern(rng, n, edges, model)
        cur = faces_of(n, edges, orders, signs, vrots)
        for _ in range(steps):
            move = rng.randrange(3)
            if move == 0:  # adjacent swap in an edge order
                e = rng.randrange(m)
                if len(orders[e]) < 2:
                    continue
                i = rng.randrange(len(orders[e]) - 1)
                orders[e][i], orders[e][i + 1] = orders[e][i + 1], orders[e][i]
                nf = faces_of(n, edges, orders, signs, vrots)
                if nf >= cur:
                    cur = nf
                else:
                    orders[e][i], orders[e][i + 1] = orders[e][i + 1], orders[e][i]
            elif move == 1 and model.cross_pairs:  # sign flip
                pr = rng.choice(model.cross_pairs)
                signs[pr] = -signs[pr]
                nf = faces_of(n, edges, orders, signs, vrots)
                if nf >= cur:
                    cur = nf
                else:
                    signs[pr] = -signs[pr]
            elif vrots:  # adjacent swap in a vertex rotation
                v = rng.choice(list(vrots.keys()))
                L = vrots[v]
                i = rng.randrange(len(L))
                j = (i + 1) % len(L)
                L[i], L[j] = L[j], L[i]
                nf = faces_of(n, edges, orders, signs, vrots)
                if nf >= cur:
                    cur = nf
                else:
                    L[i], L[j] = L[j], L[i]
            g = my_genus(n, edges, orders, signs, vrots)[0]
            if g == 0:
                return orders, signs, vrots
        if my_genus(n, edges, orders, signs, vrots)[0] == 0:
            return orders, signs, vrots
    return None

def run_hill(name, n, edges, rng, want=2):
    base = te.BaseThrackleModel(n, edges, use_symmetry=False)
    builder = te.FourEdgeCNFBuilder(n, edges, LAWS, use_symmetry=False)
    found = 0; bad_total = 0
    for t in range(want):
        pat = hillclimb(rng, n, edges, base)
        if pat is None:
            print(f"{name}: hillclimb found no genus-0 pattern (try {t})")
            break
        found += 1
        orders, signs, vrots = pat
        val = assignment_values(builder, orders, signs, vrots)
        bad = check_clauses(builder, val)
        bad_total += len(bad)
        if bad:
            print(f"  VIOLATED: {bad[:2]}")
    print(f"{name}: patterns={found} base={len(builder.clauses)} n_4k2={builder.n_4k2} "
          f"cyc={len(builder.cyc_var)} violated={bad_total}", flush=True)
    return bad_total

def run_c6_census():
    edges = te.cycle_edges(6)
    builder = te.FourEdgeCNFBuilder(6, edges, LAWS, use_symmetry=False)
    base = te.BaseThrackleModel(6, edges, use_symmetry=False)
    bad_total = 0; cnt = 0
    for line in open(_os.path.join(_here,"results","c6dump.txt")):
        ords = re.findall(r"\[([0-9,]+)\]", line)
        sm = int(re.search(r"signs=(\d+)", line).group(1))
        orders = {e: list(map(int, ords[e].split(","))) for e in range(6)}
        signs = {}
        for t, (i, j) in enumerate(base.cross_pairs):
            signs[(i, j)] = 1 if (sm >> t) & 1 else -1
        assert my_genus(6, edges, orders, signs, {})[0] == 0
        val = assignment_values(builder, orders, signs, {})
        bad = check_clauses(builder, val)
        bad_total += len(bad); cnt += 1
        if bad:
            print(f"  C6 census pattern VIOLATED: {bad[:2]}")
    print(f"C6-census: patterns={cnt} base={len(builder.clauses)} violated={bad_total}", flush=True)
    return bad_total

def main():
    rng = random.Random(999)
    total = run_c6_census()
    total += run_hill("C7", 7, te.cycle_edges(7), rng, want=2)
    total += run_hill("C8", 8, te.cycle_edges(8), rng, want=2)
    total += run_hill("C9", 9, te.cycle_edges(9), rng, want=1)
    star = [(0, 1), (1, 5), (0, 2), (2, 6), (0, 3), (3, 7), (0, 4), (4, 8)]
    total += run_hill("subdiv-star-K14", 9, star, rng, want=2)
    c5p = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6)]
    total += run_hill("C5+pendant2", 7, c5p, rng, want=2)
    c6p = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (3, 7)]
    total += run_hill("C6+2pendants", 8, c6p, rng, want=2)
    dst = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)]
    total += run_hill("double-star-deg4", 8, dst, rng, want=2)
    print("TOTAL violated:", total)

if __name__ == "__main__":
    main()
