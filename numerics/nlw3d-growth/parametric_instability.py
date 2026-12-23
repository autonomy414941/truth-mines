# Parametric instability of the homogeneous oscillation Phi''+Phi^p=0 (amplitude 1) under perturbations of wave number k: h''+(k^2+p Phi^{p-1})h=0.
import numpy as np
from scipy.integrate import solve_ivp, quad
def period(p):
    f=lambda s: 4/np.sqrt(2*(1-np.sin(s)**(p+1))/(p+1))*np.cos(s)
    return quad(f,0,np.pi/2,limit=400)[0]
def mono(p,ks,P):
    n=len(ks)
    def rhs(t,y):
        u,v=y[0],y[1]; h=y[2:].reshape(4,n); q=ks**2+p*u**(p-1)
        return np.concatenate([[v,-u**p],h[1],-q*h[0],h[3],-q*h[2]])
    y0=np.concatenate([[1,0],np.ones(n),np.zeros(n),np.zeros(n),np.ones(n)])
    s=solve_ivp(rhs,(0,P/2),y0,rtol=1e-10,atol=1e-12) # potential has period P/2
    h=s.y[2:,-1].reshape(4,n); return h[0]+h[3]
for p in (3,5,7,9):
    P=period(p); om=2*np.pi/P; ks=np.linspace(0.02,8,1600)*om; tr=mono(p,ks,P)
    un=np.abs(tr)>2+1e-9; mu=np.where(un,np.arccosh(np.maximum(np.abs(tr)/2,1))/(P/2),0)
    # bands
    out=[];i=0
    while i<len(ks):
        if un[i]:
            j=i
            while j+1<len(ks) and un[j+1]: j+=1
            m=i+np.argmax(mu[i:j+1]); 
            # group velocity of free waves at the band: slope of the Floquet frequency well outside the band
            def freq(k):
                t=mono(p,np.array([k]),P)[0]; return np.arccos(np.clip(t/2,-1,1))/(P/2)
            w=max(ks[j]-ks[i],2*(ks[1]-ks[0])); a,b=ks[j]+2*w,ks[j]+2.4*w; vg=abs((freq(b)-freq(a))/(b-a))
            out.append((ks[i]/om,ks[j]/om,mu[m]/om,vg)); i=j+1
        else: i+=1
    print(f"p={p}: period {P:.4f}, omega {om:.4f}; unstable bands (k/omega from, to, growth/omega, group velocity nearby):")
    for b in out[:8]: print("    %.3f - %.3f   mu/omega=%.4f (e-fold per %.1f oscillations)  v_g~%.3f"%(b[0],b[1],b[2],1/(2*np.pi*b[2]) if b[2]>0 else np.inf,b[3]))
    l=1+4/(p-1); print(f"    needed front speed: between {1/l:.3f} and {1/np.sqrt(l):.3f}")
