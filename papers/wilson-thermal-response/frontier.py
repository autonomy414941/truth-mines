"""Exact mixed-cut regression tests on finite binary transfer kernels."""
from fractions import Fraction as R
from itertools import product, permutations
from math import prod
from collections import defaultdict

def test(a,edges,obs):
    n=len(edges); vertices=list(product((-1,1),repeat=n))
    state=list(product(vertices,vertices))
    raw={(x,y):R(a(x)*a(y))*prod(r if i==j else 1 for i,j,r in zip(x,y,edges)) for x,y in state}
    Z=sum(raw.values())
    mu={xy:h/Z for xy,h in raw.items()}
    def predict(fn,key):
        d=defaultdict(R); z=defaultdict(R)
        for (x,y),w in mu.items():
            tag=key(x,y); d[tag]+=w*fn(x,y); z[tag]+=w
        m={k:d[k]/z[k] for k in z}
        return lambda x,y:m[key(x,y)]
    def exp(fn):return sum(w*fn(*xy) for xy,w in mu.items())
    q=exp(lambda x,y:obs(x)*obs(y))
    left=lambda x,y:obs(x)
    right=lambda x,y:obs(y)
    P=predict(left,lambda x,y:y)
    gap=exp(lambda x,y:obs(x)**2-P(x,y)**2)
    loo=R(0)
    for order in permutations(range(n)):
        w1=R(0); w2=R(0)
        base1={a:R(1) for a in state};base2=base1.copy()
        for j,e in enumerate(order):
            def C(x,y):return tuple(x[i] for i in order[:j])+tuple(y[i] for i in order[j+1:])
            A=lambda x,y:(C(x,y),x[e])
            B=lambda x,y:(C(x,y),y[e])
            u=predict(left,A); v=predict(right,B)
            u0=predict(left,B); v0=predict(right,A)
            m1=predict(left,C); m2=predict(right,C)
            w1+=exp(lambda x,y:(u(x,y)**2-u0(x,y)**2))
            w2+=exp(lambda x,y:(v(x,y)**2-v0(x,y)**2))
            cells=defaultdict(lambda:defaultdict(R))
            for (x,y),w in mu.items():cells[C(x,y)][x[e],y[e]]+=w
            direct=defaultdict(R)
            for (x,y),w in mu.items():
                t=C(x,y); i=x[e]; k=y[e]; eta=cells[t]; z=sum(eta.values())
                px=eta[i,1]+eta[i,-1];py=eta[1,k]+eta[-1,k]
                base1[x,y]*=eta[i,k]/py
                base2[x,y]*=eta[i,k]/px
                assert eta[i,k]*z*edges[e]**2>=px*py
                assert eta[i,k]*z<=edges[e]**2*px*py
                direct[t,i,k]+=w*(obs(x)*obs(y)-u(x,y)*v(x,y))
            assert all(z==0 for z in direct.values())
            # The only doubly centered direction on a 2 by 2 table is ik/eta(i,k).
            # The observable ik is the score of the coupling in a binary tilt.
            def mixed(x,y):
                eta=cells[C(x,y)]
                return 4*x[e]*y[e]/(eta[x[e],y[e]]*sum(1/z for z in eta.values()))
            ha,hb=predict(mixed,A),predict(mixed,B)
            assert all(ha(x,y)==0 and hb(x,y)==0 for x,y in state)
            assert exp(lambda x,y:mixed(x,y)*obs(x)*obs(y))==exp(
                  lambda x,y:mixed(x,y)*(u(x,y)-m1(x,y))*(v(x,y)-m2(x,y)))
            du=exp(lambda x,y:(u(x,y)-m1(x,y))**2)
            dv=exp(lambda x,y:(v(x,y)-m2(x,y))**2)
            kappa=1/edges[e]**2
            assert kappa*(2-kappa)*du<=exp(lambda x,y:(u(x,y)-u0(x,y))**2)<=du
            assert kappa*(2-kappa)*dv<=exp(lambda x,y:(v(x,y)-v0(x,y))**2)<=dv
            r=exp(lambda x,y:mixed(x,y)*obs(x)*obs(y))
            assert r*r*kappa<=du*dv
        assert w1==w2==gap
        for x,y in state:
            assert base1[x,y]==mu[x,y]/sum(mu[t,y] for t in vertices)
            assert base2[x,y]==mu[x,y]/sum(mu[x,t] for t in vertices)
        loo+=1
    return n,loo,gap,q

if __name__=="__main__":
    for n in (2,3,4):
        edges=[R(2+i) for i in range(n)]
        def amp(x):
            return 2+(x[0]==x[1])+2*(x[-1]!=x[0])+int(sum(x)>1)
        def obs(x):
            return sum(x)+2*x[0]*x[1]-3*prod(x)+x[-1]
        print(test(amp,edges,obs))
    # An exact nontrivial eigenmode. Neither the row marginals nor the
    # conditional distributions are products.
    n,total,gap,q=test(lambda x: 2 if x[0]==x[1] else 1,[R(3),R(3)],lambda x:sum(x))
    assert q==R(64,37) and gap==R(840,481)
    assert gap==R(104,37)*(1-R(8,13)**2)
    print(n,total,gap,q)
