import numpy as np, sys, itertools, time
def setup(n):
    global N,M
    N=n; M=2*n
def cyc_group_1mod4(order):
    # cyclic subgroup of order `order` in {m = 1 mod 4} < Z_M^*  (requires that group to be cyclic)
    U=[m for m in range(1,M,4) if np.gcd(m,M)==1]
    def ordr(g):
        x=g%M; k=1
        while x!=1: x=(x*g)%M; k+=1
        return k
    for g in U:
        if ordr(g)==order:
            return [pow(g,i,M) for i in range(order)], g
    return None, None
def twisted(order, tw, ch=1):
    # elements (h,e,c): ext[h x] = c * (-1)^(x e) * ext[x]
    H,g=cyc_group_1mod4(order)
    if H is None: return None
    if (tw or ch==-1) and order%2: return None
    return [(pow(g,i,M), (i*tw)%2, ch**i) for i in range(order)]
def orbit_vars(G, skew):
    var=[]; assign={}
    for j in range(M):
        if j in assign: continue
        if skew and j in (0,N): continue
        group={}; stack=[(j,1)]; ok=True
        while stack:
            x,s=stack.pop()
            if x in group:
                if group[x]!=s: ok=False; break
                continue
            group[x]=s
            for (h,e,c) in G: stack.append(((h*x)%M, c*s*((-1)**(x*e))))
            stack.append(((x+N)%M,-s))
            if skew: stack.append(((-x)%M,-s))
        if not ok: return None
        for x,s in group.items(): assign[x]=(len(var),s)
        var.append(group)
    return var
def classes(Gs):
    # frequencies: odd k in Z_M; PSD symmetries: conj k->-k always; untwisted m: k->m k ; twisted m: k-> m k + N (|a(zeta^m)|=|a(-zeta)|)
    seen=set(); reps=[]
    for k in range(1,M,2):
        if k in seen: continue
        orb={k}; stack=[k]
        while stack:
            x=stack.pop()
            nb=[(-x)%M]
            for G in Gs:
                for (h,e,c) in G:
                    # |s(zeta^{h x})| = |s(zeta^{x + e N})|  => x+eN ~ h x  ; equivalently x ~ h x - e N
                    nb.append((h*x - e*N)%M); nb.append((h*x + e*N)%M)
            for y in nb:
                if y not in orb: orb.add(y); stack.append(y)
        seen|=orb; reps.append(k)
    return reps
def basis(var, skew, ks):
    z=np.exp(2j*np.pi/M); ks=np.array(ks)
    B=np.zeros((len(var),len(ks)),complex)
    for v,group in enumerate(var):
        for x,s in group.items():
            if x<N: B[v]+= s*z**((x*ks)%M)
    const=np.zeros(len(ks),complex)+ (1.0 if skew else 0.0)
    return B,const
def enum_vals(B,const):
    vals=const[None,:].copy()
    for v in range(B.shape[0]):
        vals=np.concatenate([vals+B[v],vals-B[v]],axis=0)
    return vals
def decode(var, skew, idx):
    nv=len(var); seq=np.zeros(N,int)
    if skew: seq[0]=1
    # enumeration order: last var is the top bit (concatenate [+B, -B] doubles)
    for v in range(nv):
        bit=(idx>>v)&1
        sgn= 1 if bit==0 else -1
        for x,s in var[v].items():
            if x<N: seq[x]=sgn*s
    return seq
def npaf(a,s):
    n=len(a); return int(np.dot(a[:n-s],a[s:]) - np.dot(a[n-s:],a[:s]))
def run(Ga, Gb, scale=1e5, verbose=True, maxsol=5):
    va=orbit_vars(Ga,True); vb=orbit_vars(Gb,False)
    if va is None or vb is None:
        if verbose: print("inconsistent group", va is None, vb is None)
        return None
    ks=classes([Ga,Gb])
    Ba,ca=basis(va,True,ks); Bb,cb=basis(vb,False,ks)
    t=time.time()
    A=np.abs(enum_vals(Ba,ca))**2
    ia=np.nonzero((A<=M+1e-6).all(axis=1))[0]
    Bv=np.abs(enum_vals(Bb,cb))**2
    ib=np.nonzero((Bv<=M+1e-6).all(axis=1))[0]
    if verbose: print(f"a vars {len(va)} b vars {len(vb)} classes {len(ks)} a-filtered {len(ia)} b-filtered {len(ib)}",flush=True)
    ka={}
    for i,row in zip(ia,np.rint(A[ia]*scale).astype(np.int64)):
        ka.setdefault(row.tobytes(),[]).append(i)
    sols=[]
    for i,row in zip(ib,np.rint((M-Bv[ib])*scale).astype(np.int64)):
        for j in ka.get(row.tobytes(),[]):
            a=decode(va,True,j); b=decode(vb,False,i)
            if all(npaf(a,s)+npaf(b,s)==0 for s in range(1,N)):
                sols.append((a,b))
    if verbose: print("verified solutions",len(sols),time.time()-t,flush=True)
    return sols
