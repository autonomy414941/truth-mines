"""Enumerate the necessary weak depth trees for the O3+A3 detector."""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def partitions(n):
    def visit(p):
        if len(p)==n:
            yield p
        else:
            for i in range(max(p)+2):
                yield from visit(p+(i,))
    yield from visit((0,))


def rank(rows,n):
    rows=[list(map(Fraction,row)) for row in rows]
    r=0
    for j in range(n):
        k=next((k for k in range(r,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[r],rows[k]=rows[k],rows[r]
        rows[r]=[v/rows[r][j] for v in rows[r]]
        for k in range(r+1,len(rows)):
            c=rows[k][j]
            rows[k]=[v-c*w for v,w in zip(rows[k],rows[r])]
        r+=1
    return r


def main():
    # a,b: contact to O; c: mutual exterior; j,k: exterior auxiliaries.
    # Columns are ordered a,b,c,j,k throughout.
    names='abcjk'
    sums=(2,2,2,-1,-1)
    fixed=((2,0,2,-1,0),(0,2,2,0,-1))
    answer=Counter()
    for n in range(2,6):
        for labels in combinations(range(5),n):
            if min(labels)>=3 or max(labels)<3:
                continue
            for z in partitions(n):
                nz=max(z)+1
                for w0 in partitions(n):
                    nw=max(w0)+1
                    if nw<2 or nz+nw!=n+1:
                        continue
                    w=tuple(i+nz for i in w0)
                    adj=[[] for _ in range(n+1)]
                    for i,(l,r) in enumerate(zip(z,w)):
                        adj[l].append((r,i))
                        adj[r].append((l,i))
                    seen={0}
                    for _ in range(n):
                        seen|={v for u in seen for v,_ in adj[u]}
                    if len(seen)!=n+1:
                        continue
                    for dz in range(nz):
                        # Offsets from +Z on the left, -Z on the right,
                        # where Z is the primary z-defect depth and s=1.
                        off={dz:0}
                        for _ in range(n):
                            for u in list(off):
                                for v,i in adj[u]:
                                    off[v]=sums[labels[i]]-off[u]
                        if all(i in labels for i in (0,1,2)):
                            if len({off[z[labels.index(i)]] for i in (0,1,2)})!=1:
                                continue
                        for d0 in range(nz,n+1):
                            for d1 in range(nz,n+1):
                                if off[d0]>=off[d1]:
                                    continue
                                defects={dz,d0,d1}
                                if any(len(v)==1 and u not in defects for u,v in enumerate(adj)):
                                    continue
                                rows=[[int(u in (l,r)) for l,r in zip(z,w)]
                                      for u in range(n+1) if u not in defects]
                                rows+=[[row[i] for i in labels] for row in fixed]
                                k=rank(rows,n)
                                if k==n or any(
                                    rank(rows+[[int(i==j) for j in range(n)]],n)==k
                                    for i in range(n)
                                ):
                                    continue
                                assert off[d1]-off[d0]==3
                                assert off[d0]==-1
                                for i,label in enumerate(labels):
                                    left,right=off[z[i]],off[w[i]]
                                    assert (left,right)==((0,2) if label<3 else (0,-1))
                                answer[''.join(names[i] for i in labels)]+=1
    assert answer=={'aj':1,'bk':1,'abcj':5,'abck':5},answer
    print("12 weak depth trees: one anchor plus its auxiliary or a full triangle plus one auxiliary")


if __name__=='__main__':
    main()
