"""Exact arithmetic for the collinear closure of the scalar-site obstruction."""
from pathlib import Path
from runpy import run_path

import sympy as s

lib=run_path(str(Path(__file__).with_name("verify-restricted-cubic-site.py")))
I,check=(lib[j] for j in ("I","check"))
t,r,m,L=s.symbols("t r m L")
num=lambda expr:s.cancel(expr).as_numer_denom()[0]

# Central pole: compatibility of the complex comparisons and the primary rows.
q=t*(t-1)**2/(t*t-t+1)**2
P=num(q*q-14*q+1)
M=(1+t**3)/t
sol=s.solve([L-m-M/(1+t)**2+t/(t*t-1)**2,
             L*t-m/t**2-1/(t+1)**2-t/(t*t+t)**2],[L,m])
F=num(((m/L)**4-t**12*q**3).subs(sol))
check(s.gcd(P,F)==1)

# Symmetric antipodal pole: all possible ratios from the leading signs.
kr=(17*r**4-2*r*r+1)/(r*r*(r**5-2*r**3-8*r*r+r-8))
outer=[("443/155","423/148","2.4287","2.4307"),
       ("487/121","648/161","4.4314","4.4514")]
inner=[("2149/1563","11/8",None,None),
       ("304/163","235/126",None,None),
       ("669/232","793/275","2.4682","2.4702"),
       ("3043/545","2976/533","7.6615","7.6635")]
for A,B,C,boxes in [(1/(2*r),kr**2/(r+1),kr**2/(r-1),outer),
                     (kr**2/2,1/(r+1),1/(r-1),inner)]:
    p=s.Poly(num((A-B-C)**2-4*B*C),r)
    check(p.count_roots(1,s.oo)==len(boxes))
    for lo,hi,ylo,yhi in boxes:
        lo,hi=s.Rational(lo),s.Rational(hi)
        check(p.count_roots(lo,hi)==1)
        rr=I(str(lo),str(hi));d=rr.sq()
        k=(17*d.sq()-2*d+1)/(d*(rr*d.sq()-2*rr*d-8*d+rr-8))
        if ylo is None:
            check(k.b<0)
            continue
        check(k.a>0)
        lam=k/4+1/(rr+1).sq()-1/(rr-1).sq()
        def f(y):
            return lam-2*k/((1+y.sq())*(1+y.sq()).sqrt())-2/((d+y.sq())*(d+y.sq()).sqrt())
        check(f(I(ylo)).b<0<f(I(yhi)).a)
        Y=I(ylo,yhi).sq()
        diff=k*(1-Y)/((1+Y).sq()*(1+Y).sqrt())+(d-Y)/((d+Y).sq()*(d+Y).sqrt())
        check(diff.b<0)
        print("nonscalar enclosure",rr,diff)
print("central resultant coprimality and all six collinear pole boxes checked")
