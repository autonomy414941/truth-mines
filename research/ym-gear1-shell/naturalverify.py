"""Direct two-jet audit on lattice links with physical forces.
Uses naturalfilter.py only for input coefficients and predicted output.
"""
from functools import lru_cache
import naturalfilter as n
def plus(*w):return tuple(map(sum,zip(*w)))
def minus(x):return tuple(-t for t in x)
def cat(x,y):
    # Imaginary part (tu,tv,t^2 w), multiplication through second order.
    a,b,c=x;d,e,f=y
    return (a+d,b+e,c+f+a*e-b*d)
def turn(x,y):return cat(cat(x,y),minus(x))
dirs=tuple((i,s) for i in n.I for s in (1,-1))
def calc(t,u):
    def potential(x,l,i): # six times the line integral of the radial potential
        return sum(x[k]*(3*n.f(l,n.o,k,i)//2+
                         sum((2*x[h]+(h==i))*n.g(l,h,k,i) for h in n.I)) for k in n.I)
    @lru_cache(None)
    def link(x,i,s):
        if s<0:return minus(link(n.step(x,i,-1),i,1))
        return (potential(x,t,i),potential(x,u,i),0)
    def path(x,P):
        v=(0,0,0)
        for i,s in P:
            v=cat(v,link(x,i,s));x=n.step(x,i,s)
        return v,x
    @lru_cache(None)
    def plaquette(x,i,s,j,k):
        return path(x,((i,s),(j,k),(i,-s),(j,-k)))[0]
    @lru_cache(None)
    def force(x,i):
        v=plus(*(plaquette(x,i,1,j,s)for j,s in dirs if i!=j))
        n.need(v[:2]==(0,0))
        return v
    @lru_cache(None)
    def rhs(a,b,P):
        def obs(x):
            v,y=path(x,P)
            return turn(v,plaquette(y,a,1,b,1))
        w=obs(n.o)
        v,r=path(n.o,P)
        for i,m in enumerate((t,u)):n.need(w[i]==3*n.field(m,a,b,r))
        lap=plus(*[w]*8,*(minus(turn(link(n.o,i,s),obs(n.step(n.o,i,s))))for i,s in dirs))
        def d(i,j):return plus(turn(link(r,i,1),force(n.step(r,i),j)),minus(force(r,j)))
        z=plus(lap,turn(v,plus(d(b,a),minus(d(a,b)))))
        n.need(z[:2]==(0,0))
        return z[2]
    return rhs
if __name__=='__main__':
    ops={(i,j):calc(i,j) for i,j in [(i,8) for i in range(8)]+[(i,j)for i,j,_ in n.D]}
    for P in [(),((3,-1),),((1,1),(2,-1),(3,1),(1,-1)),((0,1),(3,1),(0,-1),(3,-1)),
              ((3,-1),(0,1),(2,-1),(2,-1),(1,1),(0,1),(1,1),(3,1))]:
        r=n.o
        for i,s in P:r=n.step(r,i,s)
        for a,b in n.planes:
            for k in range(8):
                n.need(ops[k,8](a,b,P)==72*sum(c*n.field(l,a,b,r) for l,c in enumerate(n.R[k])))
            n.need(n.combine(lambda t,u:ops[t,u](a,b,P))==
                   216*((a==0 and b==3)-(a==1 and b==2)))
        print('direct link and Wilson force check, path length',len(P),'passed')
