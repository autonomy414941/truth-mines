"""Diagnostics for the hypotheses in power-audit15.md. Exact rational
arithmetic, dyadic subsequences. No assertion of elliptic origins."""
from fractions import Fraction as F
from stationary15 import q

def residual(h, weights):
    return sum(w*q(2**h, j) for j,w in weights)

def slow(start=1, end=256):
    # upper scales lumped at the truncation
    return [(j,F(1,j*(j+1))) for j in range(start,end)] + [(end,F(1,end))]

def fractional(end=256):
    return [(2*j,F(1,2**j)) for j in range(1,end)]+[(2*end,F(1,2**(end-1)))]

def test():
    b=3
    print("h   slow(4R)/slow(R)    sqrt(4R)/sqrt(R) residual ratios")
    for h in [10,20,40,80,120]:
        m=residual(h,slow())
        a=residual(h,fractional())
        rs=residual(h+2,slow())/m
        rf=residual(h+2,fractional())/a
        assert F(45,100) < rf < F(55,100) and rs>F(4,5)
        print(h, float(rs), float(rf))
        # Small-width second-compensation bound, then contradiction
        # with the projected lower rate for the same loss.
        for j in range(1,101):
            s=F(j,100)
            d=F(1,h)
            lam=d*d
            k=2**h
            y=m*(1+s)
            K=k+b*s
            for x in [F(1,20),1,k,K]:
                loss=min(lam*x*y,s*s*m)
                assert loss**2<=4*s*s*x*y*m*d
            assert min(lam*K*y,s*s*m)==s*s*m
            Z=K*y-s*s*m
            rate=b*y+m*K-2*s*m
            needed=Z*m/y+b*y-m/20
            if s>=F(1,4):
                assert rate<needed
    print("500 scaled profiles; 2000 small/large bounds; forced derivative violations verified")
if __name__=="__main__":
    test()
