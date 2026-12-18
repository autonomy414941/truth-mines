# Plain negaperiodic Golay pairs (a,b) of length n with multiplier symmetry; NGP(n) -> Hadamard of order 2n
import numpy as np, sys, time, itertools
import nega2 as g
from math import gcd
def elem_order(x,M):
    y=x%M; k=1
    while y!=1: y=(y*x)%M; k+=1
    return k
def cyclic_groups(M, orders):
    # one generator per cyclic subgroup, for subgroup orders in `orders`
    seen=set(); out=[]
    for x in range(1,M):
        if gcd(x,M)!=1: continue
        o=elem_order(x,M)
        if o not in orders: continue
        H=frozenset(pow(x,i,M) for i in range(o))
        if H in seen: continue
        seen.add(H); out.append((x,o))
    return out
def group_variants(x,o,M):
    vs=[]
    for e in ([0,1] if o%2==0 else [0]):
        for c in ([1,-1] if o%2==0 else [1]):
            vs.append(((x,o,e,c),[(pow(x,i,M),(i*e)%2,c**i) for i in range(o)]))
    return vs
def runpair(Ga,Gb,scale=1e4,verbose=True,maxverify=200000):
    va=g.orbit_vars(Ga,False); vb=g.orbit_vars(Gb,False)
    if va is None or vb is None: return None
    ks=g.classes([Ga,Gb])
    Ba,ca=g.basis(va,False,ks); Bb,cb=g.basis(vb,False,ks)
    t=time.time()
    # fix global sign of a: first var = +1 (a -> -a symmetry)
    A=np.abs(g.enum_vals(Ba[:-1],ca + Ba[-1]))**2 if len(va)>0 else None
    ia=np.nonzero((A<=g.M+1e-6).all(axis=1))[0]
    Bv=np.abs(g.enum_vals(Bb,cb))**2
    ib=np.nonzero((Bv<=g.M+1e-6).all(axis=1))[0]
    if verbose: print(f"  a vars {len(va)} b vars {len(vb)} classes {len(ks)} a-ok {len(ia)} b-ok {len(ib)}",flush=True)
    ka={}
    for i,row in zip(ia,np.rint(A[ia]*scale).astype(np.int64)):
        ka.setdefault(row.tobytes(),[]).append(i)
    sols=[]; cand=0
    for i,row in zip(ib,np.rint((g.M-Bv[ib])*scale).astype(np.int64)):
        for j in ka.get(row.tobytes(),[]):
            cand+=1
            if cand>maxverify: break
            a=g.decode(va[:-1],False,j)
            # add the fixed last var with sign +1
            for x,s in va[-1].items():
                if x<g.N: a[x]=s
            b=g.decode(vb,False,i)
            fa=np.fft.fft(np.concatenate([a,-a])); fb=np.fft.fft(np.concatenate([b,-b]))
            P=np.abs(fa)**2+np.abs(fb)**2
            if np.allclose(P[1::2],4*g.M,atol=1e-6):
                if all(g.npaf(a,s)+g.npaf(b,s)==0 for s in range(1,g.N)):
                    sols.append((a,b))
    if verbose: print(f"  candidates {cand} verified {len(sols)} time {time.time()-t:.1f}s",flush=True)
    return sols
if __name__=="__main__":
    n=int(sys.argv[1]); maxbits=int(sys.argv[2]); orders=[int(x) for x in sys.argv[3:]]
    g.setup(n); M=g.M
    gens=cyclic_groups(M,set(orders))
    print("n",n,"cyclic subgroups found",len(gens),flush=True)
    total=0
    for (x,o) in gens:
        for (tag,G) in group_variants(x,o,M):
            v=g.orbit_vars(G,False)
            if v is None or len(v)>maxbits: continue
            print("group",tag,"vars",len(v),flush=True)
            s=runpair(G,G)
            if s:
                total+=len(s)
                for a,b in s[:2]:
                    print("SOLUTION a=",''.join('+' if t>0 else '-' for t in a)," b=",''.join('+' if t>0 else '-' for t in b),flush=True)
    print("TOTAL",total)
