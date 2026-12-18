import nega2 as g, ngp_plain as p, sys
n=int(sys.argv[1]); maxbits=int(sys.argv[2]); orders=[int(x) for x in sys.argv[3:]]
g.setup(n); M=g.M
gens=p.cyclic_groups(M,set(orders))
V=[]
for (x,o) in gens:
    for tag,G in p.group_variants(x,o,M):
        v=g.orbit_vars(G,False)
        if v is None or len(v)>maxbits: continue
        # single-sequence PSD feasibility under its own classes
        ks=g.classes([G]); B,c=g.basis(v,False,ks)
        import numpy as np
        P=np.abs(g.enum_vals(B,c))**2
        ok=int((P<=M+1e-6).all(axis=1).sum())
        print(tag,'vars',len(v),'psd-feasible',ok,flush=True)
        if ok: V.append((tag,G))
print('feasible variants',[t for t,_ in V],flush=True)
tot=0
for i,(ta,Ga) in enumerate(V):
    for j,(tb,Gb) in enumerate(V):
        print('pair',ta,tb,flush=True)
        s=p.runpair(Ga,Gb)
        if s:
            tot+=len(s)
            a,b=s[0]
            print("SOLUTION a=",''.join('+' if t>0 else '-' for t in a)," b=",''.join('+' if t>0 else '-' for t in b),flush=True)
print('TOTAL',tot)
