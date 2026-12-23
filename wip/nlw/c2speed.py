# Second condition for one wave of speed c: q=theta_XX on the trapped surface solves a Riccati type transport equation.
# Without waves it has two constant roots (control).  How does the squared distance of the two roots change with (K*A)^2 ?
import numpy as np, sys, time, re
sys.path.insert(0,'.'); src=open('cond2_b.py').read()
sys.argv=['x',sys.argv[1],'1','0','1000',sys.argv[2],sys.argv[3]]; exec(src[:src.index("P.tol=")].rsplit("\n",1)[0]); P.tol=1e-7
part,parts=int(sys.argv[6].split('/')[0]),int(sys.argv[6].split('/')[1]); K=1000.
def state(c,A,lamfree=True):
    O=P.ops(np.array([c,0.,K,0.,K])); S=P.newton(O,A/K*np.cos(X),np.ones(N),0.); return O,A/K*np.cos(X),S
q0=[]
O,sg,S=state(3.,0.)
for s in np.concatenate([-np.logspace(-3,2,14),np.logspace(-3,2,14)]):
    q=riccati(O,sg,S[0],-S[4],np.full(N,s))
    if q is not None and q.std()<1e-6*(1+abs(q.mean())) and not any(abs(q.mean()-x)<1e-5*(1+abs(x)) for x in q0): q0.append(q.mean())
q0.sort(); rs=S[4].mean()
if part==0: print(f"alpha={al:.4f}: constant roots without waves q/rho^2 = {[round(x/rs**2,5) for x in q0]} (rho={rs:.5f}; the slope of rho=(al/2)/X corresponds to q/rho^2 = {rs*2/al:.4f})")
cs=np.concatenate([np.arange(.4,6.01,.4),[7,8,10,13,17,25,40]])[part::parts]
for c in cs:
    out=[]
    for kap in (.004,.008):
        O,sg,S=state(c,kap/K)
        if S is None: out.append(None); continue
        r=[riccati(O,sg,S[0],-S[4],np.full(N,x)) for x in q0]; out.append(None if any(x is None for x in r) else [x.mean() for x in r])
    if len(q0)==2 and all(o is not None for o in out):
        d0=(q0[1]-q0[0])**2; d=[((o[1]-o[0])**2-d0)/k**2 for o,k in zip(out,(.004,.008))]
        print(f"c={c:5.1f}  change of squared root distance / (K*A)^2: {d[0]:11.4f} {d[1]:11.4f}   -> "+("persists" if d[0]>0 else f"roots merge near K*A={np.sqrt(d0/abs(d[0])):.3f}"),flush=True)
    else: print(f"c={c:5.1f}  roots found: {[None if o is None else len(o) for o in out]}",flush=True)
