# Exact reflection-axis exceptional ratios over Q(sqrt(3)).
from math import isqrt
from fractions import Fraction as F
Q=1<<64
class I:
 def __init__(s,a,b=None,raw=False):
  if raw:s.a,s.b=a,b;return
  a,b=F(a),F(a if b is None else b)
  s.a=a.numerator*Q//a.denominator;s.b=-(-b.numerator*Q//b.denominator)
 def __add__(s,t):
  t=cv(t);return raw(s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return raw(-s.b,-s.a)
 def __sub__(s,t):return s+-cv(t)
 def __rsub__(s,t):return cv(t)+-s
 def __mul__(s,t):
  t=cv(t);p=[x*y for x in (s.a,s.b) for y in (t.a,t.b)]
  return raw(min(p)//Q,-(-max(p)//Q))
 __rmul__=__mul__
 def inv(s):
  if s.zero():raise ZeroDivisionError
  return raw(Q*Q//s.b,-(-Q*Q//s.a))
 def __truediv__(s,t):return s*cv(t).inv()
 def __rtruediv__(s,t):return cv(t)*s.inv()
 def sq(s):
  a=s.a*s.a;b=s.b*s.b
  return raw((0 if s.zero() else min(a,b))//Q,-(-max(a,b)//Q))
 def sqrt(s):
  if s.a<0:raise RuntimeError('negative interval radicand')
  return raw(isqrt(s.a*Q),isqrt(s.b*Q)+1)
 def zero(s):return s.a<=0<=s.b
 def mid(s):return (s.a+s.b)//2
def cv(t):return t if isinstance(t,I) else I(t)
def raw(a,b):return I(a,b,True)

from sys import argv
def need(b):
 if not b:raise RuntimeError("proof invariant failed")
def dot2(d):return sum(v.sq() for v in d)

import sympy as S
t=S.symbols('t')
rt=S.sqrt(3); k=rt/2
y=(t-1/t)/4
r=(t+1/t)/4
d=y-k
def eval_poly(poly,a):
 out=I(0)
 for z in poly.all_coeffs():
  z=S.expand(z);out=out*a+I(F(z.coeff(rt,0)))+I(F(z.coeff(rt,1)))*I(3).sqrt()
 return out
def parts(e):
 return tuple(S.Poly(z,t,extension=rt) for z in S.fraction(S.cancel(e,extension=rt)))
def ev(parts,a):
 return eval_poly(parts[0],a)/eval_poly(parts[1],a)
rows=[]
expected={
 (-1,'horizontal'):[(F('0.27168639609'),F('0.27168639610'))],
 (-1,'vertical'):[(F('1.46889555399'),F('1.46889555400'))],
 (-1,'scalar'):[(F('3.57529647465'),F('3.57529647466')),(F('11.12399298830'),F('11.12399298831')),
                (F('0.99999999999'),F('1.00000000001'))],
 (1,'horizontal'):[],(1,'vertical'):[],(1,'scalar'):[]}
def contained(v,lo,hi):
 return lo<F(v.a,Q) and F(v.b,Q)<hi

for side in (-1,1):
 s=side*d
 c= -2*y*(1-r**-3)/(d*(1-s**-3))
 xx=2*(1-r**-3)+S.Rational(3,2)/r**5+c*(1-s**-3)
 yy=2*(1-r**-3)+6*y*y/r**5+c*(1+2*s**-3)
 for kind,f in [('horizontal',xx),('vertical',yy),('scalar',xx-yy)]:
  P,_=parts(f)
  ad=P.as_expr().expand(); conj=ad.subs(rt,-rt)
  norm=S.Poly(S.expand(ad*conj),t,domain=S.QQ).sqf_part()
  print("polynomial",side,kind,norm.degree())
  n=0
  for ((lo,hi),_) in norm.intervals(eps=S.Rational(1,10**13)):
   if hi<=0:continue
   a=I(F(lo),F(hi))
   ivd=ev(parts(d),a)
   if (side*ivd).b<0:continue
   need((side*ivd).a>0)
   if not eval_poly(P,a).zero():continue
   need(not eval_poly(S.Poly(conj,t,extension=rt),a).zero())
   val=ev(parts(c),a)
   if val.b<0:continue
   need(val.a>0)
   yy0=ev(parts(y),a)
   lo1,hi1=expected[side,kind][n]
   need(contained(val,lo1,hi1))
   print("case",kind,"c bracket",lo1,hi1)
   if kind=='horizontal':
    need(contained(yy0,F('0.49369872754'),F('0.49369872755')))
   elif kind=='vertical':
    need(contained(yy0,F('0.14028515835'),F('0.14028515837')))
   elif kind=='scalar' and n<2:
    br=[(F('-0.39532084706'),F('-0.39532084705')),(F('-0.20381536270'),F('-0.20381536269'))][n]
    need(contained(yy0,*br))
   rows.append((side,kind,val))
   u=I(F(1,2))
   D=yy0-I(3).sqrt()/2
   Y=yy0
   ss=side*D
   R=(Y.sq()+u.sq()).sqrt()
   R3=R*R.sq(); R5=R3*R.sq(); R7=R5*R.sq(); R9=R7*R.sq()
   S3=ss*ss.sq(); S5=S3*ss.sq()
   param=D*(1-1/S3)
   if kind=='horizontal':
    hyy=ev(parts(yy),a)
    p_xxy=2*(3*Y/R5-15*u.sq()*Y/R7)+val*3*D/S5
    p_x4=2*(9/R5-90*u.sq()/R7+105*u.sq().sq()/R9)+9*val/S5
    fourth=p_x4-3*p_xxy.sq()/hyy
    crossing=1-1/S3-p_xxy*param/hyy
    need(contained(fourth,F(-686),F(-685)) and contained(crossing,F(11),F(12)) and not hyy.zero())
    print('pitchfork verified: quartic in (-686,-685), crossing in (11,12)')
   if kind=='vertical':
    p_y3=2*(9*Y/R5-15*Y.sq()*Y/R7)-6*val*side/(S3*ss)
    need(contained(p_y3,F(90),F(91)) and contained(param,F(1),F(2)) and not ev(parts(xx),a).zero())
    print('fold verified: cubic in (90,91), crossing in (1,2)')

   n+=1
  need(n==len(expected[side,kind]))
  print("positive solutions",n)
