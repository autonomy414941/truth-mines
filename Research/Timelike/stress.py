"""Check normal-ray comparison, sharpness and necessary hypotheses."""
from math import pi, exp
from random import Random
from statistics import mean

def model(k, s):
    return s*(1+s*k*(1.5+s*k*(1+s*k/4)))
def shell(v,k,w):
    if k==0:return min(v,w)
    b = (1+4*k*v)**.25
    a = max(1.,b-k*w)
    return (b-a)*(b+a)*(b*b+a*a)/(4*k)

def power_integral(x, y, h):
    return h*(x+y)*(x*x+y*y)/4

def test():
    g=Random(102765)
    worst=0
    for i in range(8000):
        k=g.uniform(.025,1.75)
        w=g.uniform(.01,1.2)
        pairs=[]
        for _ in range(2+i%6):
            a,b=1.,k*g.uniform(-.65,1.)
            v=0.
            cells=[]
            for t in range(10+g.randrange(30)):
                s=g.uniform(.03,.55)
                if a+s*b<=0:
                    s=-a/b
                x=max(0.,a+s*b)
                z=power_integral(a,x,s)
                cells.append((z/s,s))
                v+=z
                a=x
                if a<1e-7:break
                b-=g.random()*k/4
            picked=0.
            rem=w
            # Arbitrary measurable subsets. Here we optimize the constant
            # percent sampled per cell, allowing disconnected choices.
            for d,h in sorted(cells,reverse=True):
                picked+=d*min(h,rem)
                rem=max(0.,rem-h)
            bound=shell(v,k,w)
            assert picked <= bound + 1e-8*(1+v), (picked,bound)
            worst=max(worst,picked/bound)
            pairs.append((picked,v))
        q,v=map(mean,zip(*pairs))
        assert q<=shell(v,k,w)+1e-8*(1+v)
        assert q<=w*(1+4*k*v)**.75+1e-8
    print("piecewise concave rays and mixtures pass, worst ratio",worst)
    # A closed compact hyperbolic quotient of the Milne spacetime.
    for t in (.5,1.,1.1,7.,100.,10**4):
        assert abs(shell(model(1,t),1,1)-(model(1,t)-model(1,max(t-1,0))))<1e-8*(1+model(1,t))
    # Flat spatial torus counterexample without control of time spent.
    assert model(0,50)>shell(50,0,1)
    # Positive cosmological constant. f = exp(s), H0=3.
    v=(exp(3*10)-1)/3
    q=(exp(3*10)-exp(3*9))/3
    assert q>100*shell(v,1,1)
    # Unbounded footprint without the future-of-a-fixed-set condition.
    # Flat initial unit-thickness slabs of radius R.
    for R in [10,100,1000]:
        v=4*pi*R**3/3
        print("flat escape ratio",R, v**.25)
    print("Milne equality, flat slab, de Sitter and width controls pass")
    # Right-angled Kasner, one contracting and two expanding directions.
    for x in range(1,8000):
        t=x/9
        v=t+t*t/2
        w=1
        q=(1+t)**2/2-(1+max(0,t-w))**2/2
        assert q<=shell(v,1/3,w)+1e-10
    print("anisotropic Ricci-flat Kasner passes")
if __name__=='__main__':test()
