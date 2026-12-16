"""Certificate for scalar restricted Hessians with equilateral primaries."""
import sympy as s

def require(test):
    if not test:
        raise RuntimeError("exact certificate check failed")


r, b, d, c = s.symbols("r b d c")
p = r**3-(b+1)*r**2+(b*b+b+1)*r/3-d
h = (r*(r-b)-c)**2-r**5*(r-b)**2
x1,x2=s.symbols("x1 x2")
xs=(x1,x2,1-x1-x2)
U=sum(x*x for x in xs)
rs=tuple((1+U)/2-x for x in xs)
require(s.expand(s.prod(r-t for t in rs)-p.subs({b:(3*U-1)/2,d:s.prod(rs)}))==0)
A = s.Poly(s.rem(h,p,r),r)
require(A.nth(2).coeff(c) == -2)
C = s.solve(A.nth(2),c)[0]
Q = s.factor(A.nth(1).subs(c,C))
T = s.factor(A.nth(0).subs(c,C))
octave = (b**8+4*b**7-26*b**6-308*b**5+1459*b**4
          -1028*b**3-3662*b*b+6232*b-2591)
require(s.expand(s.resultant(Q,T,d)*944784-(b-1)**8*(b+2)**4*octave) == 0)
require(s.factor(Q.subs(b,1)) == -d*d)
require(s.factor(p.subs({b:1,d:0})) == r*(r-1)**2)
Qd,Td = s.Poly(Q,d),s.Poly(T,d)
short = s.Poly(s.expand(Qd.LC()*T-Td.LC()*Q),d)
require(short.degree()==1)
require(s.degree(s.gcd(short.nth(1),octave),b)==0)
D = s.cancel(-short.nth(0)/short.nth(1))
require(s.degree(s.numer(D),b)==6 and s.degree(s.denom(D),b)==3)


class I:
    def __init__(self,x,y=None):
        self.x=s.Rational(x)
        self.y=s.Rational(y if y is not None else x)
        require(self.x<=self.y)

    @staticmethod
    def cast(x):
        return x if isinstance(x,I) else I(x)

    def __add__(self,z):
        z=I.cast(z)
        return I(self.x+z.x,self.y+z.y)

    __radd__=__add__

    def __neg__(self):
        return I(-self.y,-self.x)

    def __sub__(self,z):
        return self+-I.cast(z)

    def __mul__(self,z):
        z=I.cast(z)
        times=[a*b for a in (self.x,self.y) for b in (z.x,z.y)]
        return I(min(times),max(times))

    __rmul__=__mul__

    def __truediv__(self,z):
        z=I.cast(z)
        require(z.x*z.y>0)
        return self*I(1/z.y,1/z.x)


def horner(pol,var,x):
    out=I(0)
    for coefficient in s.Poly(pol,var).all_coeffs():
        out=out*x+coefficient
    return out


def rat_at(expr,x):
    num,den=s.fraction(s.cancel(expr))
    return horner(num,b,x)/horner(den,b,x)


intervals=s.Poly(octave,b).intervals(eps=s.Rational(1,10**15))
require(len(intervals)==4 and all(order==1 for _,order in intervals))
require(intervals[0][0][1]<0 and all(bounds[0]>0 for bounds,_ in intervals[1:]))
bounds=(("0.1184","0.1185"),("0.1421","0.1423"))
for n,((lo,hi),_) in enumerate(intervals[1:]):
    x=I(lo,hi)
    value=rat_at(D,x)
    if n==2:
        discriminant=rat_at(s.discriminant(p,r).subs(d,D),x)
        require(discriminant.y<0)
        print("positive octic root 3: the squared-distance cubic has nonreal roots")
        continue
    low,high=map(s.Rational,bounds[n])
    require((rat_at(p.subs({r:low,d:D}),x)).y<0)
    require((rat_at(p.subs({r:high,d:D}),x)).x>0)
    root=I(low,high)
    require(root.y<x.x)
    force=rat_at(C.subs(d,D),x)
    require((force-root*(root-x)).y<0)
    print("positive octic root",n+1,": the required unsquared sign is impossible")
print("No scalar equilibrium has three distinct squared distances.")
