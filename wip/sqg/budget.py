"""Exponent budget for a scale-separated filament cascade seeded in the datum, with dissipation Lambda^gamma.
log-variables. K_n=M^n label wavenumber, a_n=exp(-2 K_n^gamma) (survives heat flow from t=0), k_{n+1}=k_n^p, D_n=k_n/K_n,
G_n=a_n k_n shear, mu_n=(log k_n)^-3 growth rate/G_n, seed exponent L_n=(k_n D_n)^gamma, T_n=L_n/(mu_n G_n).
C1 k_{n+1}^g << sigma_n  C3 k_n^g T_n << 1  C4 sigma_{n-1} T_n << mu_n^2  C0 G_n increasing, sum T_n finite."""
import numpy as np
def ok(g,M,p,lk0=60.0,n0=1,steps=40):
    lk=lk0; prev=None; res=[]
    for n in range(n0,n0+steps):
        lK=n*np.log(M); la=-2*np.exp(g*lK); lG=la+lk; lmu=-3*np.log(lk); lsig=lG+0.7*lmu
        lT=g*(2*lk-lK)-lmu-lG
        c1=g*p*lk-lsig; c3=g*lk+lT; c4=(prev+lT-2*lmu) if prev is not None else -np.inf
        res.append((c1,c3,c4,lT,lG)); prev=lsig; lk*=p
        if lk>1e200: break
    r=np.array(res); tail=r[len(r)//3:]
    return bool((tail[:,0]<-1).all() and (tail[:,1]<-1).all() and (tail[:,2]<-1).all() and (np.diff(tail[:,4])>0).all())
M=4.0; print(f"label ratio M={M}. predicted window 1/(1-2g) < p < 1/g (also p > M^g), nonempty iff g<1/3")
for g in [0.05,0.1,0.2,0.25,0.3,0.32,0.33,0.34,0.36,0.4,0.5]:
    ps=np.exp(np.linspace(np.log(1.01),np.log(25),900)); good=[p for p in ps if ok(g,M,p)]
    lo=max(1/(1-2*g) if g<.5 else np.inf, M**g); hi=1/g
    print(f"g={g:4.2f}  closes for p in "+(f"[{min(good):6.3f},{max(good):6.3f}]" if good else "   (none)      ")+f"   predicted ({lo:6.3f},{hi:6.3f}) {'nonempty' if lo<hi else 'EMPTY'}")
