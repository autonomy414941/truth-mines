import numpy as np
from scipy.integrate import solve_ivp
from ex import consts,root_q
def mean_theta(al,ep,de,nu,X,xj=5.):
    """mean Theta(X): smoothed crossing at X=1 near the cone (needs nu>0), exact planar supersonic flow outside; eps enters only through q0 and e=1-eps*Theta"""
    c=consts(al,ep); l=c['l']; g1=c['g1']; mu=(c['sl']/2)*(c['epc']-ep)/de; qs=c['qs']; q0=root_q(al,ep); nu=max(nu,.05*max(mu,1.)**2)
    lam=(-mu-np.sqrt(mu*mu+nu*g1))/nu; s=solve_ivp(lambda x,y:[y[1],(g1*y[0]+mu+2*y[0]*y[1])/nu],(0,-200),[-mu/g1*(1-1e-4),lam*mu/g1*1e-4*(-1)*(-1)],rtol=1e-9,atol=1e-11,dense_output=True,max_step=.5)
    gz=np.linspace(s.t[-1],0,40000); u=s.sol(gz)[0]; x0=gz[np.argmin(abs(u))]
    cu=al/l*de; uin=-mu/g1; qin=qs-cu*uin   # inside value of the normal form, rescaled to the exact q0
    z=np.linspace(-xj,60,8000); uu=s.sol(np.clip(z+x0,s.t[-1],0))[0]; r=np.where(uu<0,(q0-qs)/(qin-qs),1.); q=qs-cu*uu*r
    J=lambda q:(q*(1-q))**al*(1-2*q); sig=ep*l
    def rhs(t,y): q=y[0]; Q=(q*(1-q))**al; dJ=Q*(al*(1-2*q)**2/(q*(1-q))-2); return [Q*(al-(2+sig)*q)/dJ]
    X0=1-xj*de; xs=np.exp(np.linspace(np.log(X0),np.log(1e-3),4000)) if X0>1e-3 else None
    XX=1+de*z; 
    if X0>1e-3 and X.min()<X0:
        so=solve_ivp(rhs,(np.log(X0),np.log(1e-3)),[q[0]],rtol=1e-8,atol=1e-12,t_eval=np.log(xs)); xo=np.exp(so.t[::-1]); qo=so.y[0][::-1]; XX=np.r_[-1.,0.,xo[:-1],XX]; mo=qo/xo; m=np.r_[mo[0],mo[0],mo[:-1],q/(1+de*z)]
    else: m=q/XX
    big=np.linspace(XX[-1],max(X.max()*1.01,XX[-1]*1.001),4000)[1:]; XX=np.r_[XX,big]; m=np.r_[m,q0/big]
    F=np.r_[0,np.cumsum(-(m[1:]+m[:-1])/2*np.diff(XX))]; F-=np.interp(1.,XX,F); return np.interp(X,XX,F),np.interp(X,XX,m)*X
