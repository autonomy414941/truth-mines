import numpy as np
from scipy.integrate import solve_ivp
from ex import pointwise
def linmode(al,ep,om,ksq,n,X,T,q,de,gap=1.):
    """complex amplitude F(X) (convention Re F e^{i n s}) of a linear wave on the mean flow (T=Theta, q=Xm given on the increasing grid X), slow root at the inner end, F=1 at X=1; the sonic point is stepped over"""
    z=np.zeros(1); m=q/X; mX=np.gradient(m,X); nu=1j*n*om
    def co(x):
        xx=np.array([x]); mm=np.interp(xx,X,m); mx=np.interp(xx,X,mX); e=1-ep*np.interp(xx,X,T); D=pointwise(xx,al,ep,e,z,mm,z,mx,(z,z),(z,z),(z,z),(z,z,z))[1]
        return -D['mX'][0],-D['m'][0]-nu*D['mt'][0],-ep*D['e'][0]+nu*(D['e'][0]-ep*D['et'][0])+nu*nu*D['et'][0]-ksq*D['L'][0]
    f=lambda x,y:(lambda c:[y[1],-(c[1]*y[1]+c[2]*y[0])/c[0]])(co(x))
    XM=X[-1]; c=co(XM); r=np.roots([c[0],c[1],c[2]]); r=r[np.argmin(r.real)]; a=1+gap*de; b=1-gap*de
    s1=solve_ivp(f,(XM,a),[1+0j,r],rtol=1e-7,atol=1e-12,dense_output=True,max_step=de); Fa,Ga=s1.sol(a); c=co(1.); G1=-c[2]/(c[1]+0) ; g=.5*(Ga/Fa)+.5*G1 if np.isfinite(G1) else Ga/Fa
    Fb=Fa*np.exp(-g*2*gap*de); cb=co(b); s2=solve_ivp(f,(b,max(X[0],1e-3)),[Fb,Fb*g],rtol=1e-7,atol=1e-12,dense_output=True,max_step=2*de)
    out=np.empty(len(X),complex); i1=X>=a; i2=X<=b; out[i1]=s1.sol(X[i1])[0]; xs=np.maximum(X[i2],s2.t[-1]); y=s2.sol(xs); out[i2]=y[0]+(X[i2]-xs)*y[1]; mid=~(i1|i2)
    if mid.any(): t=(X[mid]-b)/(a-b); H0=lambda t:(1+2*t)*(1-t)**2; H1=lambda t:t*(1-t)**2; h=a-b; out[mid]=H0(t)*Fb+H1(t)*h*Fb*g+H0(1-t)*Fa-H1(1-t)*h*Ga
    F1=np.interp(1.,X,out.real)+1j*np.interp(1.,X,out.imag); return out/F1
