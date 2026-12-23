# Averaged radial self-similar flow in d=3 (p=7): core with one phase (theta=1), regular at the centre, integrated towards the light cone.
# a=<w_U^2>, b=<w_V^2>, h=theta sqrt(ab)/(p+1);  x a' = -2 al a + 2 h' - 2 q h/(1-x);  b' = 4 al h + 2 x h' - 2 q h/(1-x), q=p-1.
import numpy as np
from scipy.integrate import solve_ivp
def run(p,theta=1.0,xmin=1e-4,z0=1e-3,al=None):
    al=2/(p-1) if al is None else al; q=p-1; eps=theta/(p+1)
    def f(x,y):
        A,B=y; r=np.exp((B-A)/2); mu=eps*r; nu=eps/r
        # x A' = -2al + 2mu (H' - q/(1-x)),  B' = nu (4al + 2x H' - 2q/(1-x)),  H'=(A'+B')/2
        M=np.array([[x-mu,-mu],[-nu*x,1-nu*x]]); R=np.array([-2*al-2*mu*q/(1-x), nu*(4*al-2*q/(1-x))])
        return np.linalg.solve(M,R)
    # start near the centre: a=b=z^2 (theta=1) with first corrections a=z^2(1+a1 z), b=z^2(1+b1 z), determined by the ODE by a small backward fit
    best=None
    def start(c): return [2*np.log(z0)+c*z0,2*np.log(z0)-c*z0]
    sol=solve_ivp(f,(1-z0,xmin),start(0.0),rtol=1e-10,atol=1e-12,dense_output=True)
    return sol
for p in (7,):
    s=run(p); xs=np.array([.95,.9,.8,.7,.6,.5,.4,.3,.2,.1,.05,.02,.01,.001,1.1e-4])
    print("p",p,"status",s.status,"reached x=",s.t[-1])
    print("   x    rho=r/(T-t)   velocity v    m=h/(a x)   theta after a front ending at the sonic state   p/e after")
    for x in xs:
        if x<s.t[-1]: continue
        A,B=s.sol(x); a,b=np.exp(A-A),np.exp(B-A); h=np.sqrt(a*b)/(p+1); v=(np.sqrt(b)-np.sqrt(a))/(np.sqrt(b)+np.sqrt(a)); S=b+x*x*a
        d=-2*(a*b-h*S/x)/(S-4*x*h); a2,b2,h2=a+d,b+x*x*d,h+x*d/2; th2=(p+1)*h2/np.sqrt(a2*b2) if a2>0 and b2>0 and h2>0 else float('nan')
        c=2*th2/(p+1); print("%6.4f  %8.4f   %9.5f   %8.4f        %8.4f                               %.4f"%(x,(1-x)/(1+x),v,h/(a*x),th2,(1-c)/(1+c)))
