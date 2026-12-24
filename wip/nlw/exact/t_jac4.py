import sys; sys.path.insert(0,'.')
from ex import *
rng=np.random.default_rng(0); t0=time.time(); g=Geo('hex',2,3); sp=Spl(np.array([.8,.95,1.03,1.1,1.25,1.4])); print("modes",g.nm,"grid",g.ng,"splines",sp.ns)
al,ep=1/3,.1; P=Prob(g,sp,dict(al=al,ep=ep,om=2.,K=3.,unit=.1,nu=.7,amp=1.3,data={(1,1,0):.01,(2,1,1):-.02},robin=1.,wamp=(.3,2.)),free=('om','ep','K','al','amp')); X=sp.X
C=sp.fit(np.column_stack([-.12*np.log(X)]+[np.zeros(len(X))]*(g.nm-1))); C=C+2e-3*rng.normal(size=C.shape)/(1+g.k2)
r2,ab,gr,BC,CC,gc=P.assemble(C); print("cost",r2,P.cost(C),"minH",P.minH)
v=rng.normal(size=C.shape)*1e-2; h=1e-5; fd=(P.cost(C+h*v)-P.cost(C-h*v))/(2*h); print("grad check",fd,2*gr@v.ravel())
for j,f in enumerate(P.free):
    o=P.par[f]; hh=1e-5*max(1,abs(o)); bc=P.bc; rows=P.bc(C); P.bc=(lambda C: rows) if f!='amp' else bc; ns=P.nuc(); P.nuc=lambda: ns; P.scale=(lambda v: (lambda: v))(P.scale()); P.par[f]=o+hh; a=P.cost(C); P.par[f]=o-hh; b=P.cost(C); P.par[f]=o; P.bc=bc; del P.nuc; print("param",f,(a-b)/(2*hh),2*gc[j])
# J^T J check through second difference of the residual norm along v
N=sp.ns*g.nm; u=v.ravel(); q=ab[0]@(u*u)+2*sum(ab[k,:N-k]@(u[:N-k]*u[k:]) for k in range(1,ab.shape[0])); w=P.wpt()[:,None]*np.sqrt(g.W); Ea=P.resid(C+h*v)[0]*w; Eb=P.resid(C-h*v)[0]*w; j=(Ea-Eb)/(2*h); cw,vw,ow=P.wrow(C); rb=sum((co@u[ix])**2 for ix,co,_ in P.bc(C))+(cw@u[ow:ow+len(cw)])**2; print("J^T J check",np.sum(j*j)+rb,q); print("time",time.time()-t0)
