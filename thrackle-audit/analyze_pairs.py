"""Analyze learned 4K2 pairs of a finished/in-progress CEGAR run.

Usage: python analyze_pairs.py DB,6,10,0 <learned.json>
Reconstructs each 4K2 instance's edge quadruple (lexicographic enumeration
of pairwise-disjoint edge 4-tuples, matching FourEdgeCNFBuilder) and reports
how the used instances distribute across the two cycles of DB(c1,c2,0):
the long cycle occupies edge indices [0,big), the small cycle [big,big+small),
hub = vertex 0. For long-cycle edges, cyclic distance from the hub edge set
is reported to test bounded-window (automaton) hypotheses.
"""
import itertools, json, sys, os
_here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _here); sys.path.insert(0, os.path.join(_here, "upstream"))
import thrackle_encoder as te

def main():
    spec = tuple([sys.argv[1].split(",")[0]] + [int(x) for x in sys.argv[1].split(",")[1:]])
    data = json.load(open(sys.argv[2]))
    pairs = data["pairs"]
    n, edges = te.build_graph_from_spec(spec)
    m = len(edges)
    insts = []
    for quad in itertools.combinations(range(m), 4):
        vs = set()
        for e in quad:
            vs.add(edges[e][0]); vs.add(edges[e][1])
        if len(vs) == 8:
            insts.append(quad)
    big = max(spec[1], spec[2]); small = min(spec[1], spec[2])
    def side(e): return "L" if e < big else "S"
    def hubdist(e):
        # distance along long cycle from hub vertex 0: edge i joins i,i+1 mod big
        if e >= big: return 0
        return min(e + 1, big - e)  # edges 0 and big-1 touch hub ->1... refine below
    from collections import Counter
    used_insts = sorted(set(i for i, c in pairs))
    comp = Counter(); maxspan = Counter(); clused = Counter(c for i, c in pairs)
    far = 0
    for i in used_insts:
        quad = insts[i]
        comp["".join(sorted(side(e) for e in quad))] += 1
        # span of long-cycle edges in quad: max cyclic gap covered
        L = sorted(e for e in quad if e < big)
        if len(L) >= 2:
            gaps = [L[j+1]-L[j] for j in range(len(L)-1)] + [big - L[-1] + L[0]]
            span = big - max(gaps)  # minimal arc covering them
            maxspan[min(span, 12)] += 1
            if span > 8: far += 1
    print(f"spec={spec} pairs={len(pairs)} used_insts={len(used_insts)}/{len(insts)} distinct_cl={len(clused)}")
    print("composition (L=long cycle edge, S=small cycle edge):", dict(comp))
    print("long-edge arc span histogram:", dict(sorted(maxspan.items())))
    print(f"instances with long-arc span>8: {far}")
    print("top template clauses:", clused.most_common(15))

if __name__ == "__main__":
    main()
