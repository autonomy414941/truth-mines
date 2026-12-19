import numpy as np, cvxpy as cp, sys, pickle
from turn2_feat import S3
N=int(sys.argv[1]); r=float(sys.argv[2])
idx=[i for i in range(-N,N+1) if i!=0]; pos={e:k for k,e in enumerate(idx)}; n=len(idx)
u=np.array([r**e for e in idx])
K=cp.Variable((n,n),symmetric=True)
cons=[K>>0]+[K[i,i]<=1+4*u[i] for i in range(n)]
for p in range(1,N+1):
    for q in range(p+1,N+1):
        x,y,z=1.0,r**p,r**q; s=S3(x,y,z); expr=0
        for m,(a,b),(ea,eb) in [(x,(y,z),(p,q)),(y,(x,z),(-p,q-p)),(z,(x,y),(-q,p-q))]:
            expr=expr+m*(a-m)*(b-m)*K[pos[ea],pos[eb]]/s
        cons.append(expr==1.0)
obj=cp.Minimize(sum(K[i,i]/(1+4*u[i]) for i in range(n)))
pr=cp.Problem(obj,cons); pr.solve(solver='CLARABEL')
print(pr.status,pr.value)
Kv=K.value; ev,V=np.linalg.eigh(Kv); print('eigs',np.round(ev[::-1][:8],5))
pickle.dump((idx,u,Kv),open(f'mintrace_{N}_{r}.pkl','wb'))
np.set_printoptions(precision=4,suppress=True,linewidth=220)
print('diag ratio',np.diag(Kv)/(1+4*u))
