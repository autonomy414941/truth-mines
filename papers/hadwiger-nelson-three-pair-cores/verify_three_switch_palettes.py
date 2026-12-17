"""Rational interval verification for three switches per sixty degrees."""
from fractions import Fraction
from math import factorial, isqrt

SCALE = 10**24
N = 120
PLACEMENTS = (
    ("-.5945", "-.1491", "-2.4826"),
    (".3870", ".0122", "-.0665"),
    ("-.0315", "-.5101", "1.0932"),
    (".9597", ".0987", "-1.5615"),
    (".4572", ".7441", "-2.2929"),
    (".3855", ".0293", ".0090"),
    ("-.0313", "-.3905", "-1.4380"),
    ("-.8245", ".6272", "-2.6061"),
    ("-.1630", ".1971", "2.1554"),
    ("-.3221", ".2623", "1.6359"),
    ("-.8807", "-.0058", "-.0018"),
    ("-.4420", "-.1438", ".7210"),
)

def ceildiv(x, y):
    return -((-x)//y)

class I:
    """Inclusive bounds in units of 1/SCALE."""
    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        return I(self.lo+b.lo, self.hi+b.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        v = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(v)//SCALE, ceildiv(max(v), SCALE))

    def __truediv__(self, b):
        assert b.lo > 0
        return self * I(SCALE*SCALE//b.hi, ceildiv(SCALE*SCALE, b.lo))

    def sqrt(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)+1)

def number(x):
    q = Fraction(x) * SCALE
    return I(q.numerator//q.denominator, ceildiv(q.numerator,q.denominator))

def atan_bracket(d):
    a = sum(Fraction((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(32))
    return number(a).lo, number(a+Fraction(1,65*d**65)).hi

def rays():
    a,b=atan_bracket(5)
    c,d=atan_bracket(239)
    pi=I(16*a-4*d,16*b-4*c)
    assert 7**96*SCALE < factorial(96)
    ans=[]
    for j in range(6*N):
        x=pi*number(Fraction(j,3*N))
        assert x.lo>=0 and x.hi<7*SCALE
        xx=-x*x
        st,ct=x,number(1)
        sine,cosine=st,ct
        for k in range(1,48):
            st=st*xx/number((2*k)*(2*k+1))
            ct=ct*xx/number((2*k-1)*(2*k))
            sine=sine+st
            cosine=cosine+ct
        ans.append((I(cosine.lo-1,cosine.hi+1),I(sine.lo-1,sine.hi+1)))
    return ans

def spindle():
    s,u,w=map(lambda j:number(j).sqrt(),(3,11,33))
    r=number
    return ((r(0),r(0)),(s,r(0)),(r("5/6")*s,w/r(6)),
            (s/r(2),r("1/2")),(s/r(2),r("-1/2")),
            ((r(5)*s+u)/r(12),(w-r(5))/r(12)),
            ((r(5)*s-u)/r(12),(w+r(5))/r(12)))

def signs(points, ray_table, placement):
    dx,dy,t=map(number,placement)
    tt=t*t
    den=number(1)+tt
    c,s=(number(1)-tt)/den,number(2)*t/den
    pair_signs=[]
    for x,y in points:
        x,y=x-number("4/5"),y-number("1/5")
        x,y=c*x-s*y+dx,s*x+c*y+dy
        q=x*x+y*y
        assert 0<q.lo<=q.hi<4*SCALE
        f=((number(4)-q)/q).sqrt()
        one=[]
        for u,v in (((x-f*y)/number(2),(y+f*x)/number(2)),
                    ((x+f*y)/number(2),(y-f*x)/number(2))):
            a=[]
            for rx,ry in ray_table:
                cross=rx*v-ry*u
                a.append(1 if cross.lo>0 else -1 if cross.hi<0 else 0)
            one.append(a)
        pair_signs.append(one)
    return pair_signs

def main():
    table=rays()
    models=[signs(spindle(),table,z) for z in PLACEMENTS]
    count=0
    for a in range(N+1):
        for b in range(a,N+1):
            if not a>=b-a>=N-b:
                continue
            count+=1
            arcs=[]
            for j in range(6):
                base=j*N
                intervals=((1,a-1),(b+1,N-1)) if j%2==0 else ((a+1,b-1),)
                arcs.extend((base+lo,base+hi) for lo,hi in intervals if lo<hi)
            assert any(all(any(p[lo]>0 and p[hi]<0 for p in pair for lo,hi in arcs)
                           for pair in model) for model in models), (a,b)
    assert count==1261
    print(f"Covered {count} sorted meshes with {len(models)} rational placements")

if __name__ == "__main__":
    main()
