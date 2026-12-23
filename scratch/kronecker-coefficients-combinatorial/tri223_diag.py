import itertools, sys, time, pickle
from trigen import *
dims = (2, 2, 3)
orders = [list(itertools.permutations(colpairs(dims, d))) for d in range(3)]
# recompute survivors through n=5 quickly using the staged approach restricted by n<=5, then diagnose n=6
good = None
data = {}
for n in range(1, 7):
    cells, gen = all_tables(dims, n)
    byw = {}
    for t in gen:
        m = margins(cells, t, dims)
        if all(is_partition(x) for x in m):
            byw.setdefault(m, []).append(dict(zip(cells, t)))
    target = {m: kron(strip(m[0]), strip(m[1]), strip(m[2])) for m in byw}
    data[n] = (byw, target)
    ws = list(byw)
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
    if n == 6:
        # diagnose
        stats = {}
        best = None
        for c in good:
            diffs = []
            for w in range(len(ws)):
                cnt = bin(masks[0][c[0]][w] & masks[1][c[1]][w] & masks[2][c[2]][w]).count("1")
                if cnt != tg[w]: diffs.append((ws[w], cnt, tg[w]))
            key = len(diffs)
            stats[key] = stats.get(key, 0) + 1
            if best is None or len(diffs) < len(best[1]): best = (c, diffs)
        print("distribution of #mismatching weights at n=6:", sorted(stats.items()))
        print("best candidate:", [orders[d][best[0][d]] for d in range(3)])
        for x in best[1]: print("   weight", x[0], "rule", x[1], "g", x[2])
        pickle.dump([[orders[d][c[d]] for d in range(3)] for c in good], open('good5_2x2x3.pkl', 'wb'))
        break
    if good is None:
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
    good = newgood
    print("n=%d survivors %d" % (n, len(good)), flush=True)
