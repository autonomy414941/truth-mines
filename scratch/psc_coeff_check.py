# (B.50)-(B.57) of 2612.11678: T>=K=1e10 n, A=20, x=tan(A theta)>=0 or <0 (even), a in [0,1]
import numpy as np
A=20.; x=np.concatenate([[0],np.logspace(-12,14,4000)]); worst=[1e99,1e99]
for n in (2,3,6,10,100,1000):
    K=1e10*n
    for e in np.linspace(0,30,241):
        T=K*10**e; k=K/T                      # divide everything by T
        P=x+k*k*x**5; Pw=-x+k*k*x**5; Pt=A*(1+x*x)*(1+5*k*k*x**4)   # Phi/T, Phi_omega, Phi_theta/T
        c1=T*P*P+2*Pw*P-n*Pw**2/T-5*Pt-1+101                        # >=0 claimed (over T)
        astar=np.clip(8*Pt*4*n/T,0,1)                                # minimiser over a of -8a Pt + T a^2/(8n)
        c2=4*Pw*P-n*Pw**2/T+(.25-8*astar)*Pt+T*astar**2/(8*n)
        scale=1+P*np.abs(Pw)+Pt
        worst[0]=min(worst[0],(c1/(1+T*P*P+Pt)).min()); worst[1]=min(worst[1],(c2/scale).min())
print("coefficient bounds: normalised minima (must be >=0):",worst)
