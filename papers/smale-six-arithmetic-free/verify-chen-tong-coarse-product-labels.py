"""Replay the coarse seven-product screen using a pinned public graph JSON."""
import json
import sys
from collections import defaultdict

roster=(7,8,9,11,12,13,14,15,16,17,18,19,27,28,29,30,43,46,47,48,
        58,62,63,66,76,88,93,94,98,101,102,103,104,106,107,108,
        110,114,115,117)
with open(sys.argv[1], encoding="utf-8") as f:
    data=json.load(f)
edges=[tuple(e) for e in data["encoding"]["edge_order"]]
assert len(data["diagrams"])==117
assert len(roster)==len(set(roster))==40

def cn(mask):
    parts=list(range(6))
    for k,(a,b) in enumerate(edges):
        if mask>>k&1:
            source,target=parts[a],parts[b]
            parts=[source if v==target else v for v in parts]
    return parts

by_size=defaultdict(list)
for n in roster:
    d=data["diagrams"][str(n)]
    z,w=(int(d[k],16)>>6 for k in ("z","w"))
    Z,W=cn(z),cn(w)
    lower=[]
    for i,(a,b) in enumerate(edges):
        c=(z>>i&1)+(w>>i&1)
        lower.append(2 if c==2 else 0 if c==1 else
                     -1 if Z[a]==Z[b] or W[a]==W[b] else -4)
    candidates=[]
    for i,(a,b) in enumerate(edges):
        s=lower[i]+sum(v for j,v in enumerate(lower)
                       if a not in edges[j] and b not in edges[j])
        if s<0:candidates.append((a+1,b+1))
    by_size[len(candidates)].append(n)
assert dict(by_size)=={
  11:[30,43,58],12:[47],13:[9,17,114,115],
  14:[13,29,48,63,66,88,94,106,107,108],
  15:[7,8,11,12,14,15,16,18,19,27,28,46,62,76,93,98,101,102,103,104,110,117]}
print(dict(sorted(by_size.items())))
