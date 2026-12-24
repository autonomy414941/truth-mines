import numpy as np
def lattice(kind,M,nsh,stag=False):
    """symmetric lattice functions. returns pts (weights), list of shells: (k2, values, parity)"""
    if kind=='hex': G=np.array([[1.,0.],[-.5,3**.5/2]]); ops=[np.linalg.matrix_power(np.array([[0,-1],[1,1]]).T,j) for j in range(6)]
    else: G=np.array([[1.,0.],[0.,1.]]); ops=[np.linalg.matrix_power(np.array([[0,-1],[1,0]]),j) for j in range(4)]
    # integer vectors (a,b) -> k = a b1 + b b2 ; point group found numerically
    R=8; ab=[(a,b) for a in range(-R,R+1) for b in range(-R,R+1)]
    vec={v:v[0]*G[0]+v[1]*G[1] for v in ab}; n=6 if kind=='hex' else 4
    rot=[np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]]) for t in 2*np.pi*np.arange(n)/n]; ref=np.array([[1,0],[0,-1.]]); grp=[r for r in rot]+[r@ref for r in rot]
    Gi=np.linalg.inv(G.T); seen=set(); shells=[]
    for v in sorted(ab,key=lambda v:(round(vec[v]@vec[v],6),v)):
        if v in seen or v==(0,0): continue
        orb={tuple(np.rint(Gi@(g@vec[v])).astype(int)) for g in grp}
        if not orb<=set(ab): continue
        seen|=orb; shells.append((float(vec[v]@vec[v]),sorted(orb)))
        if len(shells)>=nsh: break
    # grid over the cell: w = 2 pi (i/M) a1 + ..., phase k.w = 2 pi (a i + b j)/M ; unique points under symmetry with multiplicity
    I,J=np.meshgrid(np.arange(M),np.arange(M),indexing='ij'); I=I.ravel(); J=J.ravel(); vals=[]
    for k2,orb in shells: vals.append(sum(np.cos(2*np.pi*(a*I+b*J)/M) for a,b in orb)/len(orb)**.5*2**.5/2**.5)
    V=np.array(vals); key=np.round(V.T,8); _,ix,cnt=np.unique(key,axis=0,return_index=True,return_counts=True)
    return cnt/cnt.sum(),[s[0] for s in shells],V[:,ix],[s[1] for s in shells],(I,J,ix,G)
