# dimension of the admissible height space of the generic planar projection of a finite S in R^3:
# functions z on S with z(q)-z(p) = lam * w_d whenever q-p = lam*d (d primitive), one unknown w_d per direction
import itertools, sys
from cegar import prim
def rank_mod(rows, ncols, P):
    rows=[[x%P for x in r] for r in rows]; rk=0; col=0; m=len(rows)
    piv_rows=[]
    for c in range(ncols):
        pr=None
        for i in range(rk,m):
            if rows[i][c]%P: pr=i; break
        if pr is None: continue
        rows[rk],rows[pr]=rows[pr],rows[rk]
        inv=pow(rows[rk][c],P-2,P)
        rows[rk]=[x*inv%P for x in rows[rk]]
        for i in range(m):
            if i!=rk and rows[i][c]:
                f=rows[i][c]; ri=rows[i]; rr=rows[rk]
                rows[i]=[(a-f*b)%P for a,b in zip(ri,rr)]
        rk+=1
    return rk
def adm_dim(S, P=1000003):
    n=len(S); idx={p:i for i,p in enumerate(S)}
    dirs={}; rows=[]
    pairs=[]
    for a,b in itertools.combinations(S,2):
        v=tuple(y-x for x,y in zip(a,b)); d=prim(v)
        lam=next(vv//dd for vv,dd in zip(v,d) if dd)
        dirs.setdefault(d,len(dirs)); pairs.append((a,b,lam,d))
    ncols=n+len(dirs)
    for a,b,lam,d in pairs:
        r=[0]*ncols; r[idx[b]]+=1; r[idx[a]]-=1; r[n+dirs[d]]-=lam; rows.append(r)
    rk=rank_mod(rows,ncols,P)
    return ncols-rk, n, len(dirs)
if __name__=='__main__':
    S8=[(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
    S40=[(k*x,k*y,k) for k in [-16,-9,9,12,16] for (x,y) in S8]
    print('S40: dim H, n, #dirs =',adm_dim(S40), adm_dim(S40,998244353))
    # planar S8 as a set in R^3 (z=0): admissible heights of S8 itself
    print('S8 (planar):',adm_dim([(x,y,0) for x,y in S8]))
