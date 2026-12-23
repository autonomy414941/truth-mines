import itertools, sys, time
from trigen import *
dims = tuple(int(x) for x in sys.argv[1].split('x'))
NMAX = int(sys.argv[2])
orders = [list(itertools.permutations(colpairs(dims, d))) for d in range(3)]
print("orders per direction:", [len(o) for o in orders], flush=True)
good = None
for n in range(1, NMAX + 1):
    t0 = time.time()
    cells, gen = all_tables(dims, n)
    byw = {}
    for t in gen:
        m = margins(cells, t, dims)
        if all(is_partition(x) for x in m):
            byw.setdefault(m, []).append(dict(zip(cells, t)))
    target = {m: kron(strip(m[0]), strip(m[1]), strip(m[2])) for m in byw}
    ws = list(byw)
    if good is None or len(good) > 2000:
        # bitmask approach over all orders
        masks = []
        for d in range(3):
            md = []
            for o in orders[d]:
                row = []
                for m in ws:
                    bits = 0
                    for idx, T in enumerate(byw[m]):
                        if hw(T, d, o, dims): bits |= (1 << idx)
                    row.append(bits)
                md.append(row)
            masks.append(md)
        tg = [target[m] for m in ws]
        if good is None:
            # staged: first pairs (o1,o2) must satisfy popcount(m1&m2) >= target; then o3
            newgood = []
            for o1 in range(len(orders[0])):
                r1 = masks[0][o1]
                for o2 in range(len(orders[1])):
                    r2 = masks[1][o2]
                    r12 = [x & y for x, y in zip(r1, r2)]
                    if any(bin(x).count("1") < g for x, g in zip(r12, tg)): continue
                    for o3 in range(len(orders[2])):
                        r3 = masks[2][o3]
                        if all(bin(x & y).count("1") == g for x, y, g in zip(r12, r3, tg)):
                            newgood.append((o1, o2, o3))
        else:
            newgood = [c for c in good if all(bin(masks[0][c[0]][w] & masks[1][c[1]][w] & masks[2][c[2]][w]).count("1") == tg[w] for w in range(len(ws)))]
    else:
        newgood = []
        for c in good:
            ok = True
            for m in ws:
                cnt = sum(1 for T in byw[m] if hw(T, 0, orders[0][c[0]], dims) and hw(T, 1, orders[1][c[1]], dims) and hw(T, 2, orders[2][c[2]], dims))
                if cnt != target[m]:
                    ok = False; break
            if ok: newgood.append(c)
    good = newgood
    print("n=%d: surviving order triples: %d  (%.1fs)" % (n, len(good), time.time() - t0), flush=True)
    if not good: break
import pickle
pickle.dump([[orders[d][c[d]] for d in range(3)] for c in good], open('good_%s.pkl' % sys.argv[1], 'wb'))
for g_ in good[:40]:
    print([orders[d][g_[d]] for d in range(3)])
