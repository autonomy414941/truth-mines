"""Explicit positive rational fit for a capped analytic comparison.
The sample L is an even integer. No Wilson integral is computed.
"""
import mpmath as mp
import numpy as np
from scipy.optimize import linprog

mp.mp.dps=150
p=mp.mpf(102)/121
c=11/(3*mp.pi**2)
L=2**95
T=mp.log(L)
n=L**2
X=c*(T+p/2*mp.log(T))
R=mp.mpf(170)
r=R*(1-1/T)
B=X-c/2*mp.log(R)
K=mp.mpf(1)

def need(p,*why):
    if not p:
        raise ArithmeticError(why)

def near(u,v,tol='1e-77'):
    need(abs(u-v)<mp.mpf(tol)*(1+abs(u)+abs(v)),u,v)

def center(z):
    # J/C. Integrate in the logarithmic variable.
    return mp.quad(lambda x: mp.exp(-3*x/2)*mp.cosh((1-mp.exp(-x))*z)
                        /((1+x)*mp.cosh(z)), [0,1,5,15,mp.inf])
def aux(z):
    w=n*T**p/(2*mp.cosh(z/c))**2
    eta=w-r*r/w
    D=1+4/(center(z)*(1+mp.exp(T)*w))
    return eta,D

def assemble():
    s,d=aux(0)
    nodes=[s]
    targets=[n*mp.log(4/c)-mp.log(8*n)+mp.log(d)]
    zlist=[]
    for w in [185,220,280,360]:
        z=X-c*mp.log(w)/2
        A=w*(z/(c*T))**p
        b=K*A*mp.exp(-A)
        u,d=aux(z)
        g=mp.log(d/8)+n*mp.log(mp.tanh(z/c))-mp.log(b)+mp.log1p(-2*b)
        nodes.append(u)
        targets.append(g)
        zlist.append((z,b))
    return nodes,targets,zlist

def fit(nodes,targets):
    # Allow some very remote residues for the separate node at zero coupling.
    y=list(np.geomspace(.01,30000,1401))+[float(nodes[0])/2,float(nodes[0])*2]
    ss=np.array([float(u) for u in nodes])
    b=np.array([float(v/u) for v,u in zip(targets,nodes)])
    P=np.array([1/(1+(ss/y0)**2) for y0 in y]).T
    opt=linprog(np.ones(len(y)),A_eq=P,b_eq=b,bounds=(0,None),method='highs')
    need(opt.success)
    support=[mp.mpf(y[i]) for i,u in enumerate(opt.x) if u>0]
    need(len(support)==len(nodes))
    G=mp.matrix([[1/(1+(x/v)**2) for v in support] for x in nodes])
    a=mp.lu_solve(G,mp.matrix([v/u for v,u in zip(targets,nodes)]))
    need(min(a)>0)
    print("L=2^95 nodes",*[mp.nstr(z,10) for z in nodes])
    print("imaginary frequencies",*[mp.nstr(z,10) for z in support])
    print("positive weights",*[mp.nstr(z,10) for z in a])
    def g(x):
        return mp.fsum(f*x/(1+(x/v)**2) for f,v in zip(a,support))
    for x,u in zip(nodes,targets):
        near(g(x),u)
        near(g(-x),-u)
    return g

def verify():
    s,b,pairs=assemble()
    g=fit(s,b)
    xi,d=aux(0)
    near(g(xi)+n*mp.log(c)-mp.log(d/8),n*mp.log(4)-mp.log(n))
    for z,b0 in pairs:
        xi,d=aux(z)
        logh=n*mp.log(mp.tanh(z/c))+mp.log(d/8)-g(xi)
        logq=logh-mp.log1p(2*mp.exp(logh))
        near(logq,mp.log(b0),'1e-80')
    for x in np.linspace(0,1,41):
        for y in np.linspace(0,1,23):
            z=x*B+1j*y*mp.pi*c/4
            w=n*T**p/(2*mp.cosh(z/c))**2
            eta=w-r*r/w
            need(mp.re(w)>0 and abs(w)>r and mp.re(eta)>0 and mp.re(g(eta))>0)
            # Use a bound on the small multiplier instead of the oscillatory power.
            need(abs(mp.tanh(z/c))<=1+mp.mpf('1e-145'))
    for z in [mp.mpf(100),mp.mpf(500),mp.mpf(1200)]:
        t,D=aux(z)
        logtwice=n*mp.log(mp.tanh(z/c))+mp.log(D/4)-g(t)
        need(mp.isfinite(logtwice))
        inv=1/(1+mp.exp(logtwice))
        need(abs(inv/center(z)-1)<.002)
    print("origin normalization, four real fits, angular edges and toron tail passed")

if __name__=='__main__':
    verify()
