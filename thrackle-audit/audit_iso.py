"""Isomorphism classes of the 16 genus-0 C6 thrackle maps under oriented-map
isomorphism + mirror (the card's D6 x Z2 claim, tested via canonical codes).
A combinatorial map is (alpha, sigma) on darts; canonical code = lex-min BFS
relabeling over all root darts, minimized also against the mirror map
(sigma -> sigma^{-1}). Original vertices (sigma-cycles of length 2) vs
crossings (length 4) are intrinsic, so (alpha, sigma) is a complete invariant.
"""
import re, sys
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te

def build_map(n, edges, orders, signs):
    # returns (alpha, sigma) lists on dart ids, cycle-only (all vertices deg 2)
    dart_id = {}; darts = []; segs = {}
    for e in range(len(edges)):
        segs[e] = list(orders[e])
        for s in range(len(segs[e]) + 1):
            for d in (0, 1):
                dart_id[(e, s, d)] = len(darts); darts.append((e, s, d))
    D = len(darts)
    alpha = [dart_id[(e, s, 1 - d)] for (e, s, d) in darts]
    def out_at(v, e):
        u, w = edges[e]
        return dart_id[(e, 0, 0)] if v == u else dart_id[(e, len(segs[e]), 1)]
    def cross_out(e, f, toward_head):
        q = segs[e].index(f)
        return dart_id[(e, q + 1, 0)] if toward_head else dart_id[(e, q, 1)]
    sigma = [-1] * D
    inc = {}
    for e in range(len(edges)):
        u, w = edges[e]; inc.setdefault(u, []).append(e); inc.setdefault(w, []).append(e)
    for v, es in inc.items():
        a, b = out_at(v, es[0]), out_at(v, es[1])
        sigma[a] = b; sigma[b] = a
    pairs = set()
    for e in range(len(edges)):
        for f in segs[e]:
            pairs.add((min(e, f), max(e, f)))
    for (i, j) in pairs:
        iF, iB = cross_out(i, j, True), cross_out(i, j, False)
        jF, jB = cross_out(j, i, True), cross_out(j, i, False)
        cyc = [iF, jF, iB, jB] if signs[(i, j)] == 1 else [iF, jB, iB, jF]
        for t in range(4):
            sigma[cyc[t]] = cyc[(t + 1) % 4]
    return alpha, sigma

def canonical_code(alpha, sigma):
    D = len(alpha)
    sinv = [0] * D
    for i, s in enumerate(sigma):
        sinv[s] = i
    def code_from(root, sig, siginv):
        lab = [-1] * D
        order = [root]; lab[root] = 0
        head = 0
        while head < len(order):
            x = order[head]; head += 1
            for y in (alpha[x], sig[x], siginv[x]):
                if lab[y] < 0:
                    lab[y] = len(order); order.append(y)
        return tuple((lab[alpha[x]], lab[sig[x]]) for x in order)
    best = None
    for sig, siginv in ((sigma, sinv), (sinv, sigma)):  # orientation + mirror
        for root in range(D):
            c = code_from(root, sig, siginv)
            if best is None or c < best:
                best = c
    return best

def main():
    edges = te.cycle_edges(6)
    base = te.BaseThrackleModel(6, edges, use_symmetry=False)
    groups = {}
    for line in open(_os.path.join(_here,"results","c6dump.txt")):
        ords = re.findall(r"\[([0-9,]+)\]", line)
        sm = int(re.search(r"signs=(\d+)", line).group(1))
        faces = tuple(sorted(map(int, re.search(r"faces:(.*)$", line).group(1).split())))
        orders = {e: list(map(int, ords[e].split(","))) for e in range(6)}
        signs = {(i, j): (1 if (sm >> t) & 1 else -1) for t, (i, j) in enumerate(base.cross_pairs)}
        alpha, sigma = build_map(6, edges, orders, signs)
        code = canonical_code(alpha, sigma)
        groups.setdefault(code, []).append(faces)
    print(f"isomorphism classes (oriented + mirror): {len(groups)}")
    for code, fl in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f"  class size={len(fl)} face-multisets={sorted(set(fl))}")

if __name__ == "__main__":
    main()
