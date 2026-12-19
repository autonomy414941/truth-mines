"""Per-spectrum feasibility of the three-cycle PSD certificate for E_{3,3}.

For a spectrum l_1 < ... < l_p of A, search correlation matrices C^(k) (unit diagonal, PSD)
with, for each triple {i,j,k}, sum over middles D D C = 3S(l_i,l_j,l_k). Feasibility proves
E_{3,3} for that spectrum and all B in every dimension.
Usage: python3 per_spectrum_sdp.py SEED P TRIALS   (needs cvxpy with an SDP solver)
"""
import numpy as np, cvxpy as cp, itertools, sys
def S3(x,y,z): return x**3+y**3+z**3+sum(a*a*b for a,b in itertools.permutations((x,y,z),2))-9*x*y*z
def D(m,a): return abs(a-m)*np.sqrt(m+4*a)
def feasible(lam):
    p=len(lam); Cs={k:cp.Variable((p,p),symmetric=True) for k in range(p)}
    cons=[]
    for k in range(p):
        cons+= [Cs[k]>>0]+[Cs[k][i,i]==1 for i in range(p)]
    for i,j,k in itertools.combinations(range(p),3):
        T=(lam[i],lam[j],lam[k]); sc=max(T)**3
        expr=0
        for m,a,b in [(k,i,j),(j,i,k),(i,j,k)]:
            expr+=D(lam[m],lam[a])*D(lam[m],lam[b])/sc*Cs[m][a,b]
        cons.append(expr==S3(*T)/sc)
    pr=cp.Problem(cp.Minimize(0),cons); pr.solve(solver='CLARABEL')
    return pr.status
rng=np.random.default_rng(int(sys.argv[1])); p=int(sys.argv[2]); R=int(sys.argv[3])
from collections import Counter
c=Counter()
for t in range(R):
    lam=np.sort(np.exp(rng.uniform(-6,6,p)))
    if t%3==0: lam=np.sort(np.concatenate([np.exp(rng.uniform(-6,-5,p//2)),np.exp(rng.uniform(4,6,p-p//2))]))
    st=feasible(lam); c[st]+=1
    if st!='optimal': print('not feasible:',st,lam)
print(p,dict(c))
