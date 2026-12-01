"""status.py DIR [DIR...]: summary of cnc.py runs on one tree from their logs (each cube counted once)."""
import sys, json, collections
ev = collections.Counter(); sec = 0.0; conf = 0; done = set(); kids = {}; depth = collections.Counter()
mass = {(): 1.0}; closed = 0.0
events = [json.loads(line) for d in sys.argv[1:] for line in open(d + "/log.jsonl")]
events.sort(key=lambda e: len(e["cube"]))
for e in events:
    t = tuple(e["cube"])
    if t in done: continue
    done.add(t); ev[e["ev"]] += 1
    sec += e.get("sec", 0); conf += max(e.get("conflicts", 0), 0)
    if e["ev"] == "unsat": depth[len(t)] += 1
    m = mass.pop(t, 0.0); ch = e.get("children", [])
    if e["ev"] in ("unsat", "dead") or (e["ev"] == "split" and not ch): closed += m
    for c in ch: kids[tuple(c)] = 1; mass[tuple(c)] = m / len(ch)
openc = [c for c in kids if c not in done]
od = collections.Counter(len(c) for c in openc)
# share of the tree closed: the root has share 1 and a split divides a cube's share equally among its children
print("share of the tree closed %.6f" % closed)
if closed > 0: print("projected solver CPU hours for the whole tree %.0f" % (sec / 3600 / closed))
print("events", dict(ev), "solver CPU hours %.1f" % (sec / 3600), "conflicts %.3g" % conf)
print("open cubes", len(openc), "by depth", dict(sorted(od.items())))
print("closed by solver, by depth", dict(sorted(depth.items())))
# per depth: cubes the solver was given, how many it closed, and the solver hours they took
lv = collections.defaultdict(lambda: [0, 0, 0.0])
for e in events:
    if "sec" in e:
        d = len(e["cube"]); lv[d][0] += 1; lv[d][1] += e["ev"] == "unsat"; lv[d][2] += e["sec"] / 3600
print("depth: tried closed hours |", " | ".join("%d: %d %d %.1f" % (d, a, b, h) for d, (a, b, h) in sorted(lv.items())))
