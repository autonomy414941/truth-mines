"""Rational regression checks for fixed-volume thermal moments and the heat current."""
from fractions import Fraction as F
from itertools import product

def jet(z):
    h,k,x,y,u,v,a,c,A,C,l = z
    j = k*x - h*y + h*k*(a-c)
    dj = k*u - h*v + (k*x+h*y)*(a-c) + h*k*(A-C)
    g2 = u + 2*x*a + h*(A+a*a)
    f2 = v + 2*y*c + k*(C+c*c)
    d = (k*g2-h*f2)/2
    assert d==(dj+(a+c)*j)/2
    w = -(A+C) - (a+c)**2/2
    div = ((A+C)*h*k+(a+c)*(x*k+h*y)-(a-c)*j-l*dj +
          (a+c)*((a+c)*h*k-l*j))/2
    assert (x+h*a)*(y+k*c)==x*y+h*k*(w+(A+C+a*a+c*c)/2)+l*d+div
    return (l*d!=0,h*k*w!=0,div!=0)

def spectra(spec):
    s=(F(1),)+spec
    S=[sum(v**t for v in s) for t in range(31)]
    h=[F(0)]+[S[t]**2/S[2*t]-1 for t in range(1,16)]
    for t in range(1,15):
        assert 0<=h[t+1]<=h[t]
        assert S[t]-1<=h[t]
        E=sum(v**t*(1-v*v)/S[t] for v in s)
        assert E==1-S[t+2]/S[t]<=2*(1-S[t+1]/S[t])
        if t<=7:
            assert S[t]**2*S[4*t]>=S[2*t]**3
            assert 2*(S[2*t]**2-S[4*t]) <= (S[t]**2-S[2*t])**2
        if S[t]**30 <= (F(17,16)**15 * S[30]**t) and 4*t<=30:
            assert S[t]<=F(17,16)
            for v in spec:
                assert F(15,16)*v**t/S[t] <= v**t/S[t] - v**30/S[30]
    return sum(1 for t in range(1,8) if S[t]**30 <= F(17,16)**15*S[30]**t)

def bottleneck(L):
    """Exponential energy slope at a pinched crossing from a strictly positive 2x2 transfer.
    Vary the second diagonal entry as x exp(L b) at b=0, keeping the other entries fixed."""
    h=F(1,2**L)
    x=1-4*h
    # Transfer [[1,h],[h,x]] at a reference point. At fixed x vary the first and
    # second diagonal weights with different log derivatives, scaled by L.
    # Ratio q=(a-d)/(a+d), d=sqrt((1-x)^2+4h^2). Its log derivative is
    # 2*(a' d^2 - a*d*d')/((a^2-d^2)d).
    a=1+x; d2=(1-x)**2+4*h*h
    ap=L*x
    ddp=-(1-x)*ap
    assert a*a>d2
    lower=2*(ap*d2-a*ddp)/((a*a-d2)*(5*h))
    assert 4*h<=5*h and (4*h)**2<d2<(5*h)**2
    assert lower>L/2
    assert lower/(10*h) > 100*L if L>=12 else lower>0

def main():
    count=0; changed=[0,0,0]
    for i in range(1,2049):
        z=[F((i*(j+5)+j**3+2*i*i)%43-21,(i+3*j)%9+1) for j in range(11)]
        changed=[x+y for x,y in zip(changed,jet(z))]
        count+=1
    assert min(changed)>1500
    tests=0; windows=0
    for s in product((F(0),F(1,20),F(1,5),F(2,3),F(3,4),F(27,28)),repeat=3):
        windows+=spectra(s); tests+=1
    for L in (4,8,12,16,32,64,128):bottleneck(L)
    print(count,'local current identities',changed)
    print(tests,'positive spectra',windows,'small windows, seven avoided crossings')
if __name__=='__main__':main()
