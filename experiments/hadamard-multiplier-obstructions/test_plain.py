import nega2 as g, ngp_plain as p, numpy as np, sys
n=int(sys.argv[1]); g.setup(n); M=g.M
full=p.runpair([(1,0,1)],[(1,0,1)],verbose=True)
def inv(seq,G):
    ext=np.concatenate([seq,-seq])
    return all(ext[(h*j)%M]==c*ext[j]*(-1)**(j*e) for (h,e,c) in G for j in range(M))
gens=p.cyclic_groups(M,set(range(2,M)))
bad=0
for (x,o) in gens:
    for tag,G in p.group_variants(x,o,M):
        if g.orbit_vars(G,False) is None: continue
        s=p.runpair(G,G,verbose=False)
        # count full solutions invariant; full has a sign-fixed by last var; restricted fixes its own last var -> compare up to global sign of a
        cnt=sum(1 for a,b in full if inv(a,G) and inv(b,G)) 
        cnt2=sum(1 for a,b in full if inv(-a,G) and inv(b,G) and not inv(a,G))
        tot=cnt+cnt2
        flag='' if len(s)==tot else '  MISMATCH'
        if flag: bad+=1
        if s or tot or flag: print(tag,'restricted',len(s),'filtered-full',tot,flag)
print('mismatches',bad)
