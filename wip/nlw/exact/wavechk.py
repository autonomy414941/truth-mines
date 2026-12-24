import sys; sys.path.insert(0,'.')
from ramp import *
al=.01; pat=patT(.8,4,4,.8); omt=4.; P,C,inf=setupT(4,4,al,0.,pat,omt,lambda de: brk(min(40,.93/de),20,1.2,4),nu=1.64); P0,C0,_=setupT(4,4,al,0.,pat,omt,lambda de: brk(min(40,.93/de),20,1.2,4),nu=1.64,amp=0.)
de=inf['de']; g1=inf['g1']; q0=root_q(al,0.); 
def expo(P,n,m,XM,q0,k0=0.):
    z=np.zeros(1); al,ep,om=P.par['al'],P.par['ep'],P.par['om']; E,D,_=pointwise(np.ones(1),al,ep,np.ones(1),z,q0*np.ones(1),z,(k0-1)*q0*np.ones(1),(z,z),(z,z),(z,z),(z,z,z)); nu=1j*n*om; a0=-ep*D['e']+nu*(D['e']-ep*D['et'])+nu*nu*D['et']-P.ksq(n,m)*XM*D['L']; a1=-D['m']-nu*D['mt']; a2=-D['mX']
    return np.sort_complex(np.roots([a2[0],a1[0]-a2[0],a0[0]]))/XM*de
for n,m in () if True else ((1,0),(1,2),(2,0),(3,2),(4,4)):
    k2=(n*n+(m*.8)**2)/g1; a=1-1j*n*omt; mu=inf['mut']; sq=np.sqrt(a*a+8*mu*k2); print((n,m),"near-cone roots",np.round([(a-sq)/(4*mu),(a+sq)/(4*mu)],3),"exact at X=1:",np.round(expo(P,n,m,1.,q0),3))
# residual of the linear waves alone (small amplitude) split by position
P.par.update(nu=0.); a=1e-3; Ea=P.resid(C0+a*(C-C0))[0]; Eb=P.resid(C0)[0]; R=np.sqrt(((Ea-Eb)**2)@P.g.W)*P.scale()/a; xi=(P.s.X-1)/de; k=[int(np.argmin(abs(xi-z))) for z in (-30,-20,-10,-5,-2,0,2,5,10,15,19)]; u=np.sqrt((((C-C0)[:,1:]*0+0)**2).sum()); A1=P.s.ev(C-C0,1); up=np.sqrt((A1**2*P.g.nrm).sum(1))*(1+2*al)/(al*de); print("xi",np.round(xi[k],1)); print("rms wave slope u'",np.round(up[k],3)); print("linear residual    ",np.round(R[k],3)," (compare om*u' =",np.round(omt*up[k],2),")")
