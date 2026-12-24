import sys; sys.path.insert(0,'.')
from ex import *
rng=np.random.default_rng(0); t0=time.time(); g=Trav(3,3); sp=Spl(np.linspace(.8,1.4,6)); print("modes",g.nm,"grid",g.ng,"splines",sp.ns)
al,ep=1/3,.1; P=Prob(g,sp,dict(al=al,ep=ep,om=2.,Kx=3.,Ky=2.,unit=.1,fix1=2.,sonic=3.,outer=.2,oslope=.4),free=('om','ep','Kx','Ky','al')); X=sp.X
C=sp.fit(np.column_stack([-.12*np.log(X)]+[np.zeros(len(X))]*(g.nm-1))); C=C+2e-3*rng.normal(size=C.shape)/(1+g.n**2+g.sh**2)
r2,ab,gr,BC,CC,gc=P.assemble(C); print("cost",r2,P.cost(C),"minH",P.minH)
v=rng.normal(size=C.shape)*1e-2; h=1e-5; fd=(P.cost(C+h*v)-P.cost(C-h*v))/(2*h); print("grad check",fd,2*gr@v.ravel())
for j,f in enumerate(P.free):
    o=P.par[f]; hh=1e-5*max(1,abs(o)); bc=P.bc; rows=P.bc(C); P.bc=lambda C: rows; P.scale=(lambda v: (lambda: v))(P.scale()); P.par[f]=o+hh; a=P.cost(C); P.par[f]=o-hh; b=P.cost(C); P.par[f]=o; P.bc=bc; print("param",f,(a-b)/(2*hh),2*gc[j])
