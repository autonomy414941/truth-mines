import sys,numpy as np; sys.argv=['x','0.3333333333','0/2','0']
src=open('shift.py').read(); exec(src[:src.index("def rhs")])
x=2*np.pi*np.arange(64)/64; rng=np.random.default_rng(0)
print("second-order mean of j and m: direct average / closed form (should be 1)")
for _ in range(4):
    X=rng.uniform(.5,20); q=rng.uniform(.09,.2); R=q/X; Th=rng.uniform(0,5); e=2e-4*np.sqrt(R); g=e*(rng.normal()+1j*rng.normal()); gp=e/X*(rng.normal()+1j*rng.normal())
    if Th>0: g/=1+Th
    ph=(g*np.exp(1j*x)).real; pt=(-1j*Th*g*np.exp(1j*x)).real; pX=(gp*np.exp(1j*x)).real; pw=(1j*g*np.exp(1j*x)).real
    a=[v.mean() for v in jm(1+pt,R-pX,pw**2,X)]; b=jm(1.,R,0.,X); D=d2(X,R); print([round((a[i]-b[i])/quad(D[i],g,gp,Th),6) for i in (0,1)])
