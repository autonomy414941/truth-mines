"""Tropical (x->0) test of the lower refined-BMV bound L_{n,m}.
A = U diag(x^alpha) U*, B = V diag(x^beta) V*, O = U*V (fixed). tr W ~ x^{kappa(W)} (no cancellation),
tr exp(nH+mK) ~ x^{lambda_min(n diag(alpha) + m O diag(beta) O*)}.
Counterexample candidate: min_W kappa(W) > lambda_min(M).
"""
import numpy as np, itertools, sys
INF=1e18
def words_runs(n,m):
    # cyclic words up to rotation: enumerate run structures (a_1..a_r),(b_1..b_r)
    def comps(t,r):
        if r==1: yield (t,); return
        for f in range(1,t-r+2):
            for rest in comps(t-f,r-1): yield (f,)+rest
    for r in range(1,min(n,m)+1):
        for a in comps(n,r):
            for b in comps(m,r):
                yield a,b
def trop_kappa(a,b,al,be,adj):
    d=len(al)
    # tropical matrix product; start matrix identity
    P=np.full((d,d),INF); np.fill_diagonal(P,0.0)
    G=np.where(adj,0.0,INF)  # u_i -> v_j
    for s in range(len(a)):
        # P[i0,i] then A^{a_s} at u-node i, step to v-node j, B^{b_s} at j, step to u-node i'
        Q=P+ (a[s]*al)[None,:]
        R=np.min(Q[:,:,None]+G[None,:,:],axis=1)        # i0 -> j
        R=R+(b[s]*be)[None,:]
        P=np.min(R[:,:,None]+G.T[None,:,:],axis=1)      # i0 -> i'
    return np.min(np.diag(P))
def kappa_min(n,m,al,be,adj):
    best=INF; arg=None
    for a,b in words_runs(n,m):
        k=trop_kappa(a,b,al,be,adj)
        if k<best-1e-12: best=k; arg=(a,b)
    return best,arg
def lam_min(n,m,al,be,O):
    M=n*np.diag(al)+m*O@np.diag(be)@O.conj().T
    return np.linalg.eigvalsh(M)[0]
