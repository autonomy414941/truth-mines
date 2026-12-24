import sys; sys.path.insert(0,'.')
from ramp import *
from scipy.integrate import solve_ivp
def ode(mu,nu,zs):
    lam=(-mu-np.sqrt(mu*mu+nu))/nu; s=solve_ivp(lambda x,y:[y[1],(y[0]+mu+2*y[0]*y[1])/nu],(8,-60),[-mu+1e-5,lam*1e-5],rtol=1e-10,atol=1e-12,dense_output=True); g=np.linspace(-60,8,20000); u=s.sol(g)[0]; x0=g[np.argmin(abs(u))]; return lambda z: s.sol(np.clip(z+x0,-60,8))[0]
pat=patT(.8,4,4,.8)
for al,mf in ((.001,1.),(.01,1.),(.01,8.)):
    P,C,inf=setupT(1,1,al,0.,pat,4,lambda de: brk(min(20,.93/de),20,.8,3),amp=0.,mu_fac=1.); 
    if mf!=1.: pass
    P.free=(); P.par['nu']=1.5; de=inf['de']; g1=inf['g1']; mu=inf['mu']; print("al",al,"de %.5f g1 %.4f mu %.4f"%(de,g1,mu))
    # exact near-cone normal form: u_tau + Lap f - 2 u u_xi - g1 u - mu + nu u_xixi = 0
    f=lambda zz: None; lam=(-mu-np.sqrt(mu*mu+1.5*g1))/1.5; s=solve_ivp(lambda x,y:[y[1],(g1*y[0]+mu+2*y[0]*y[1])/1.5],(8,-60),[-mu/g1+1e-5,lam*1e-5],rtol=1e-10,atol=1e-12,dense_output=True); gz=np.linspace(-60,8,20000); u=s.sol(gz)[0]; x0=gz[np.argmin(abs(u))]
    zz=np.linspace(-21,21,20000); uu=s.sol(np.clip(zz+x0,-60,8))[0]; F=np.concatenate([[0],np.cumsum((uu[1:]+uu[:-1])/2*np.diff(zz))]); F-=np.interp(0,zz,F); X=P.s.X; xi=(X-1)/de; V=np.zeros((len(X),P.g.nm)); V[:,0]=-inf['qs']*np.log(X)+de*de*al/(1+2*al)*np.interp(xi,zz,F); C=P.s.fit(V); P.cost(C); k=[int(np.argmin(abs(xi-z))) for z in (-15,-8,-4,-2,-1,0,1,2,4,8,15)]; print("  residual of the ODE solution at xi=-15..15",np.round(P.R[k],3)); E=P.resid(C)[0][:,0]*P.scale(); print("  signed E",np.round(E[k],3))
    P.par['nu']=0.; E0=P.resid(C)[0][:,0]*P.scale(); u=P.s.ev(C,1)[:,0]; print("  E(nu=0)",np.round(E0[k],3)); uz=np.gradient(np.interp(xi,zz,uu),xi); U=np.interp(xi,zz,uu); print("  -g1u-mu-2uu'",np.round((-g1*U-mu-2*U*uz)[k],3))
