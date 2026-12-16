"""Exact independent replay of the finite width-three boundary cases."""
from itertools import permutations, combinations
from pathlib import Path
import json
import sys

doc = json.loads(Path(__file__).with_name("binary-three-rail-laws.json").read_text())
ID = tuple(range(3))
C = (1, 2, 0)
T = (1, 0, 2)

def edges(p, q):
    es = [(j, 3 + x[j], 1) for j in ID for x in (ID, C)]
    for j in ID:
        es.append((3+j, p[j], 2 if p[j] == q[j] else 1))
        if q[j] != p[j]:
            es.append((3+j, q[j], 1))
    return es

def cut_ok(es):
    return all(sum(w for u,v,w in es if ((mask >> u) ^ (mask >> v)) & 1) >= 4
               for mask in range(1, 63))

def replay(es, words):
    if len(words) != 3:
        raise ValueError("expected three states")
    rails = [0]*6
    total = [0]*len(es)
    for word in words:
        d = [0]*6
        out = [0]*6
        g = [set() for _ in range(6)]
        if len(word) != len(es) or any(x not in "012" for x in word):
            raise ValueError("malformed witness")
        for i, ((u,v,_), c) in enumerate(zip(es, word)):
            m = int(c)
            d[u] += m
            d[v] += m
            out[u] += m
            total[i] += m
            if m:
                g[u].add(v)
                g[v].add(u)
        reached = {0}
        while True:
            new = reached.union(*(g[v] for v in reached))
            if new == reached:
                break
            reached = new
        if len(reached) != 6 or any(x % 2 for x in d):
            raise ValueError("not a connected Eulerian state")
        for v in range(6):
            rails[v] += 2 - out[v] % 2
    if max(rails) > 4 or any(x > 2*w for x, (_,_,w) in zip(total, es)):
        raise ValueError("4/3 budget exceeded")

if "--negative" in sys.argv:
    doc["odd"]["1"]["a"][0] = "0"*12

for e in (1, 2):
    es = edges(T, tuple(T[(j+e) % 3] for j in ID))
    if not cut_ok(es):
        raise ValueError("invalid odd case")
    replay(es, doc["odd"][str(e)]["a"])

seen = set()
for p in permutations(ID):
    for i,j in combinations(ID, 2):
        q = list(p)
        q[i], q[j] = q[j], q[i]
        es = edges(p, q)
        if cut_ok(es):
            key = "".join(map(str, (*p, *q)))
            seen.add(key)
            replay(es, doc["overlap"][key]["a"])
if len(seen) != 6 or seen != set(doc["overlap"]):
    raise ValueError("overlap coverage mismatch")
print("PASS two disjoint and six shared-edge width-three boundary laws")
