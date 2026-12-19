"""Intersection (contingency) tables of two hidden partitions, canonical up to symmetry."""
import itertools, sys
def tables(rows, ncols):
    # nonneg int matrices with given row sums, ncols columns, every column sum >= 1, canonical up to
    # column permutation (columns sorted lexicographically desc) and permutation of equal rows.
    res=set()
    def comps(s,k):
        if k==1: yield (s,); return
        for x in range(s,-1,-1):
            for r in comps(s-x,k-1): yield (x,)+r
    def canon(M):
        best=None
        groups={}
        for i,r in enumerate(rows): groups.setdefault(r,[]).append(i)
        glist=list(groups.values())
        for choice in itertools.product(*[list(itertools.permutations(g)) for g in glist]):
            perm=list(range(len(rows)))
            for g,q in zip(glist,choice):
                for pos,src in zip(g,q): perm[pos]=src
            M2=[M[perm[i]] for i in range(len(rows))]
            key=tuple(sorted(zip(*M2),reverse=True))
            if best is None or key>best: best=key
        return best
    for M in itertools.product(*[list(comps(r,ncols)) for r in rows]):
        if any(sum(M[i][j] for i in range(len(rows)))==0 for j in range(ncols)): continue
        res.add(canon(M))
    return res
if __name__=='__main__':
    rows=[int(c) for c in sys.argv[1]]
    T=tables(rows,len(rows)); print(len(T))
