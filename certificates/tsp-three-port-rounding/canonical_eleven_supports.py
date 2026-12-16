"""Uncolored residual-support types, with exhaustive permutations within color cells."""
from itertools import permutations,product,groupby
from pathlib import Path
import json

def canon(G):
    A=[[] for _ in range(11)]
    for a,b in G:A[a].append(b);A[b].append(a)
    C=tuple(len(a) for a in A)
    while True:
        Q=[(C[i],tuple(sorted(C[j] for j in A[i]))) for i in range(11)]
        D={v:j for j,v in enumerate(sorted(set(Q)))}
        Z=tuple(D[q] for q in Q)
        if Z==C:break
        C=Z
    H=[tuple(g) for j,g in groupby(sorted(range(11),key=lambda i:C[i]),key=lambda i:C[i])]
    out=None
    for P in product(*(permutations(g) for g in H)):
        r=[0]*11
        for j,i in enumerate(sum(P,())):r[i]=j
        key=tuple(sorted((min(r[a],r[b]),max(r[a],r[b])) for a,b in G))
        if out is None or key<out:out=key
    return out

for t in (2,):
    X={canon(x) for x in json.loads(Path(f'eleven-support-excess-{t}.json').read_text())}
    print(t,'uncolored supports',len(X),flush=True)
    Path(f'eleven-support-excess-{t}-canonical.json').write_text(json.dumps(sorted(X),separators=(',',':')))
