import nega2 as g, ngp_plain as p, numpy as np, itertools, time, sys
g.setup(1338); M=g.M; N=g.N
gens=p.cyclic_groups(M,{37})
assert len(gens)==1
x,o=gens[0]
G=[(pow(x,i,M),0,1) for i in range(o)]
var=g.orbit_vars(G,False)
print("vars",len(var))
ks=g.classes([G]); print("classes",len(ks))
B,c0=g.basis(var,False,ks)
z=np.exp(2j*np.pi/M)
# small-factor frequencies: k with zeta^k a root of Phi_4 or Phi_12: k = 669*{1,3}, 223*{1,5,7,11}
small=[669,3*669,223,5*223,7*223,11*223]
def val_at(vgroup,k):
    return sum(s*z**((xx*k)%M) for xx,s in vgroup.items() if xx<N)
# classify vars: special (contains multiple of 223) vs residue mod 12 of elements
groups={}
for vi,grp in enumerate(var):
    xs=[xx for xx in grp if xx<N]
    if any(xx%223==0 for xx in grp): key='S'
    else:
        rs={xx%12 for xx in grp}
        key=('R',min((r%6) for r in rs))
    groups.setdefault(key,[]).append(vi)
print({k:len(v) for k,v in groups.items()})
# verify contributions at small freqs: for residue groups each var contributes +-37*zeta^r pattern; check numerically
Rkeys=sorted(k for k in groups if k!='S')
contrib={k:np.array([[val_at(var[vi],kk) for kk in small] for vi in groups[k]]) for k in groups}
for k in Rkeys:
    C=contrib[k]
    # all vars in the group should have identical small-freq contribution
    sg=np.sign(np.real(C[:,0]*np.conj(C[0,0])))
    assert np.allclose(C,sg[:,None]*C[0]), k
    print(k,"signs",sg)
    print(k, np.round(C[0],6))
S=contrib['S']
spec=[np.array(sgn)@S for sgn in itertools.product([1,-1],repeat=len(groups['S']))]
maxS=max(np.abs(v).max() for v in spec)
print("max |special part| at small freqs",maxS)
R=np.sqrt(M)
# check: any nonzero (c'_r) (c_r = 2c'_r even sums of 6 signs) makes some small-freq value exceed R for all special parts
bad=[]
base=np.array([contrib[k][0] for k in Rkeys])  # per residue group, contribution of one +1 var
for cp in itertools.product(range(-3,4),repeat=len(Rkeys)):
    if not any(cp): continue
    v=(2*np.array(cp))@base
    # feasible only if exists special part with |v+s|<=R at all small freqs
    if any((np.abs(v+s)<=R+1e-9).all() for s in spec):
        bad.append(cp)
print("nonzero residue-sum patterns surviving small-factor test:",len(bad))
