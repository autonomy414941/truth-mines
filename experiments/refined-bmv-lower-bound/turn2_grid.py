"""Homogeneous correlation kernel C(i,j) on grid exponents i,j in [-N,N] minus {0} (ratio r), middle at 0.
Triple (0,p,q), 0<p<q<=N: AA pair (p,q) [middle min], straddle (-p,q-p) [middle y], BB (-q,-(q-p)) [middle max].
sum_m D_m(o1) D_m(o2) C = 3S.
"""
import numpy as np, cvxpy as cp, itertools, sys, pickle
def S3(x,y,z):
    p1=x+y+z; p2=x*y+y*z+z*x; p3=x*y*z
    return p1**3-2*p1*p2-9*p3
def D(m,a): return abs(a-m)*np.sqrt(m+4*a)
def build(N,r):
    idx=[i for i in range(-N,N+1) if i!=0]; pos={e:k for k,e in enumerate(idx)}
    n=len(idx)
    C=cp.Variable((n,n),symmetric=True)
    eqs=[]; meta=[]
    for p in range(1,N+1):
        for q in range(p+1,N+1):
            x,y,z=1.0,r**p,r**q; sc=S3(x,y,z)
            terms=[(x,(y,z),(p,q)),(y,(x,z),(-p,q-p)),(z,(x,y),(-q,p-q))]
            expr=0
            for m,(a,b),(ea,eb) in terms:
                expr=expr+D(m,a)*D(m,b)/sc*C[pos[ea],pos[eb]]
            eqs.append(expr==1.0); meta.append((p,q))
    return C,idx,pos,eqs
if __name__=='__main__':
    N=int(sys.argv[1]); r=float(sys.argv[2]); mode=sys.argv[3]
    C,idx,pos,eqs=build(N,r); n=len(idx)
    cons=[C>>0]+[C[i,i]==1 for i in range(n)]+eqs
    t=cp.Variable()
    if mode=='maxmin':
        cons2=cons+[C-t*np.eye(n)>>0]; obj=cp.Maximize(t)
    elif mode=='bbone':
        neg=[pos[e] for e in idx if e<0]
        cons2=cons+[C[i,j]==1 for i in neg for j in neg]; obj=cp.Minimize(0)
    elif mode=='aaone':
        ps=[pos[e] for e in idx if e>0]
        cons2=cons+[C[i,j]==1 for i in ps for j in ps]; obj=cp.Minimize(0)
    elif mode=='maxsum':
        obj=cp.Maximize(cp.sum(C)); cons2=cons
    elif mode=='minsum':
        obj=cp.Minimize(cp.sum(C)); cons2=cons
    pr=cp.Problem(obj,cons2); pr.solve(solver='CLARABEL')
    print(mode,N,r,pr.status,pr.value)
    if C.value is not None:
        pickle.dump((idx,C.value,r),open(f'sol_{mode}_{N}_{r}.pkl','wb'))
        Cv=C.value; ev=np.linalg.eigvalsh(Cv); print('eig min/max',ev[:3],ev[-3:])
