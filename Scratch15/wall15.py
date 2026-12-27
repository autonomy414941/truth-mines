"""Local transfer tests on s=1+(1-z)δ, u=zδ; checks are numerical only."""
from weyl15 import Weyl,m
from ram15 import Ram
from arch15 import hcoeff,val
import numpy as np

def alpha(W,z):
    x=W.b*W.q**((1-z)/2)
    M,W0=W.M(x,0,1),W.mean(x)
    return (W.W(x,0,1)/W.W(x)-1)/(1-W.q**z)/(M-W0)
def limit(W):
    t,b=W.t,W.b
    return (1+t)**2/(4 if isinstance(W,Ram) else 1+t-W.lam*b)
def limitA(W):
    t=W.t
    return limit(W)/((t if isinstance(W,Ram) else 1)*(1+t)*(1-t*t))
def marks(W,values):
    W.om=lambda x:1 # cancels in normalized section
    p=W.p;q=W.q
    def eta(w):return W.psi(q**(w/2)/W.b)
    D=max(abs(eta(z)-limit(W)**(z/2)) for z in values)
    A=max(abs(alpha(W,z)/limitA(W)-1) for z in values if 0<z<1)
    return D,A
def good():
    values=list(map(m.mpf,['-.94','-.5','.06','.5','.94','1.2','2.06','3.9']))
    for p,a in [(2,2),(3,-3),(3,3),(5,-4),(5,4),(7,5),(73,-16),(10**7,3618)]:
        row=[]
        for q in map(m.mpf,['.8','.99','.99999','.99999999']):
            W=Weyl(p,a,q)
            d,r=marks(W,values)
            row.append((float(d),float(r)))
            assert d+r<2500*(1-q),(p,a,q,d,r)
        print('good',p,a,*row)
def ram():
    values=list(map(m.mpf,['-.75','.5','1.5','2.7']))
    for p in [17,89]:
        for e in ['.1','.04','.02','.01']:
            eta=m.mpf(e)
            N=round(2/eta)
            with m.workdps(N+40):
                q=m.exp(-eta); W=Ram(p,q)
                # Cancellations are severe. Extend the cutoff in the series.
                import inspect,textwrap
                func=textwrap.dedent(inspect.getsource(Ram.psi)).replace('3000','160000')
                scope=vars(__import__('ram15')).copy()
                exec(func,scope)
                W.psi=lambda x:scope['psi'](W,x)
                D,A=marks(W,values)
                print('bad',p,e,m.nstr(D,9),m.nstr(A,9),flush=True)
                assert D+A<6*eta
def real():
    I=1.02220494386608092
    ref=1/np.sqrt(I)
    for d in [1e-3,1e-6,1e-9]:
        D=0
        for z in [-1.,0.,.01,.5,.99,1.,3.]:
            h=hcoeff(z*d,d)
            D=max(D,max(abs(val(h,phi)-ref**z) for phi in np.arange(0,6.22,.056)))
        assert D<d
        print('real',d,float(D))
if __name__=='__main__':
    import sys
    real()
    good()
    if len(sys.argv)>1:ram()
