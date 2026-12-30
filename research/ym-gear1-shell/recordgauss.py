"""Even-order record test on a finite Gaussian scalar. Requires python-flint."""
from flint import arb,arb_series,ctx
from collections import Counter
from itertools import product
def need(x):
    if not x:raise ArithmeticError
def signs():
    # Fourier eigenvalues on the eight torus in four dimensions.
    row=[(0,0),(2,-1),(2,0),(2,1),(4,0),(2,1),(2,0),(2,-1)]
    w=Counter()
    for ix in product(range(8),repeat=4):
        a,b=map(sum,zip(*(row[j] for j in ix)))
        w[a,b]+=2*(ix[0]%2)-1
    need(w[0,0]==-1 and w[2,-1]==-4 and sum(w.values())==0)
    return w
def scalar(w,p):
    ctx.prec=128+4*p
    ctx.cap=p
    alpha=11/(3*arb.pi()**2)
    r=arb.pi()*alpha/2
    y=2-arb(2).sqrt()
    centre=-alpha*y.log()/2
    t=r*(arb.pi()/(2*(p-1))).tan()
    need(centre>t and 2*t<1)
    def sample(b):
        g=(-2/alpha*arb_series([b,1])).exp()
        val=arb(0)
        for (i,j),n in w.items():
            if not n or i==0: continue
            term=(g+(i+j*arb(2).sqrt())).log()
            val+=n*term[p-1]
        # The spatial and temporal zero mode is affine in b.
        return val/(4*p)
    value=sample(centre+t)-sample(centre-t)
    need(value>0)
    print(p,value.root(p).str(13))
    return value.root(p)
if __name__=='__main__':
    w=signs()
    for p in (12,24,48,96,192,384):
        x=scalar(w,p)
