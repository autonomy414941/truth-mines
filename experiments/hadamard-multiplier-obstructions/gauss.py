import nega2 as g, numpy as np
g.setup(202)
def variants(order):
    if order%2: return [(0,1)]
    return [(0,1),(1,1),(0,-1),(1,-1)]
for order in [1,2,4,5,10]:
    for skew in [True,False]:
        for (e,c) in variants(order):
            G=g.twisted(order,e,c)
            var=g.orbit_vars(G,skew)
            if var is None: continue
            # contribution of each var to value at x=i (index j -> i^j)
            const=1 if skew else 0
            contrib=[]
            for grp in var:
                s=sum(sg*(1j)**x for x,sg in grp.items() if x<202)
                contrib.append(complex(round(s.real),round(s.imag)))
            # possible residues of real and imag parts mod 16 (cheap DP over sums)
            reach={complex(const,0)}
            # restrict DP: track (re mod 40, im mod 40)
            R={(const%40,0)}
            for cc in contrib:
                R={((r+s*int(cc.real))%40,(m+s*int(cc.imag))%40) for (r,m) in R for s in (1,-1)}
            ok=[(re,im) for re in range(-15,16) for im in range(-15,16) if ((re%40,im%40) in R)]
            if skew:
                ts=sorted({im for re,im in ok if re==1})
                print(f"order {order} skew a (e,c)=({e},{c}) vars {len(var)}  attainable t (|t|<=15, mod 40 test): {[t for t in ts if abs(t) in (3,13,15)]}")
            else:
                us=sorted({(re,im) for re,im in ok if re*re+im*im in (9+169,9+225,169+225)})
                print(f"order {order} b (e,c)=({e},{c}) vars {len(var)}  attainable (u,v) with u^2+v^2 in {{178,234,394}} (mod 40 test): {len(us)}")
