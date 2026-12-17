import sympy as s
import sys
ref = '--reflected' in sys.argv
A=s.QQ.algebraic_field(s.sqrt(2),s.I)
R=A.from_sympy(s.sqrt(2)); I=A.from_sympy(s.I)
o=A.one; z=A.zero
C=lambda a:A.convert(a)
def conj(q):return A.from_sympy(s.expand(s.conjugate(A.to_sympy(q))))
class J:
 def __init__(self,a=0):
  self.a=a if isinstance(a,dict) else {(0,0):C(a)}
 def __add__(self,b):
  b=b if isinstance(b,J) else J(b)
  return J({p:self.a.get(p,z)+b.a.get(p,z) for p in self.a.keys()|b.a.keys()})
 __radd__=__add__
 def __neg__(self):return J({p:-a for p,a in self.a.items()})
 def __sub__(self,b):return self+-J(b) if not isinstance(b,J) else self+-b
 def __rsub__(self,b):return -self+b
 def __mul__(self,b):
  b=b if isinstance(b,J) else J(b)
  r={}
  for (i,j),a in self.a.items():
   for (k,l),v in b.a.items():
    if i+j+k+l<=2:r[i+k,j+l]=r.get((i+k,j+l),z)+a*v
  return J(r)
 __rmul__=__mul__
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  v=J(1)
  for i in range(n):v=v*self
  return v
 def inv(self):
  a=self.a.get((0,0),z); d=(self-J(a))*J(o/a)
  return J(o/a)*(1-d+d*d)
 def __truediv__(self,b):return self*(b if isinstance(b,J) else J(b)).inv()
 def cc(self):return J({p:conj(a) for p,a in self.a.items()})
 def re(self):return (self+self.cc())/2
 def im(self):return (self-self.cc())/J(2*I)
 def coef(self,i,j):return self.a.get((i,j),z)
 def n2(self):return self*self.cc()
def F(d,k):
 return -2*k*d**4+(1+14*k-23*k*k)*d**3+(-7-13*k+71*k*k-63*k**3)*d*d+(12-35*k+42*k*k-27*k**3)*d-2*k
def G(d,k,t):return t**3-t*t+d*k*t-d*k*k
if ref:
    R=-R
d0=1-R; k0=3+2*R
ts=[-1-R,(1+R/2)*(1+I),(1+R/2)*(1-I)]
def lift(f,x):
 v=f(J(x)); assert v.coef(0,0)==z
 b=f(J({(0,0):x,(0,1):o})).coef(0,1)
 p=-v.coef(1,0)/b
 a=f(J({(0,0):x,(1,0):p})).coef(2,0)
 q=-a/b
 return J({(0,0):x,(1,0):p,(2,0):q})
D=J({(0,0):d0,(1,0):o})
K=lift(lambda k:F(D,k),k0)
T=[lift(lambda t:G(D,K,t),t) for t in ts]
def xy(t):
 p=t.coef(1,0);q=t.coef(2,0)
 return J({(0,0):t.coef(0,0),(1,0):p,(0,1):p*I,(2,0):q,(1,1):2*q*I,(0,2):-q})
T=list(map(xy,T))
w=[t**-2 for t in T]
B=[(w[(i+1)%3]*w[(i+2)%3].cc()).im() for i in range(3)]
U=[b*t for b,t in zip(B,T)]
E=sum(h*U[a]*U[b]/(T[b]**2-T[a]**2) for a,b,h in [(0,1,1),(0,2,-1),(1,2,1)]).re()
G1=[(U[0]+sg*U[2]).n2()-U[1].n2() for sg in [1,-1]]
assert E.coef(0,1)==z
assert E.coef(0,2)==z
assert B[0].coef(0,0)==z
assert all(g.coef(0,0)==z for g in G1)
assert E.coef(1,1)==-1170+828*R
from fractions import Fraction
from pathlib import Path
from subprocess import run
import json
lo,hi=-.4142135624030951,-.41421356234309514
assert (1-Fraction(lo))**2>2>(1-Fraction(hi))**2
H=[[lo,hi],[-3e-11,3e-11]]
if ref:
    lo,hi=2.414211062373,2.414216062374
    radius=Fraction(1,400000)
    assert (Fraction(lo)-1+radius)**2<2<(Fraction(hi)-1-radius)**2
    assert Fraction(.000002500001)>radius
    H=[[lo,hi],[-.000002500001,.000002500001]]
qa=[[4,1,-2],[3,0,1],[3,1,14],[3,2,-23],[2,2,71],[2,3,-63],
    [1,0,12],[1,1,-35],[1,2,42],[1,3,-27],[2,0,-7],[2,1,-13],[0,1,-2]]
d,k=s.symbols("d k")
assert s.expand(F(d,k)-sum(c*d**i*k**j for i,j,c in qa))==0
wide=None
if ref:
    lo,hi=2.414183,2.414245
    radius=Fraction(1,32768)
    assert (Fraction(lo)-1+radius)**2<2<(Fraction(hi)-1-radius)**2
    wide=[[lo,hi],[0,float(radius)]]
else:
    lo,hi,y=-.414213762374,-.414213362372,2.00001e-7
    radius=Fraction(1,5000000)
    assert (1-Fraction(hi)+radius)**2<2<(1-Fraction(lo)-radius)**2
    assert Fraction(y)>radius
    assert (1170+Fraction(96,100))**2 < 2*828**2
    # The third derivatives in coordinate directions and diagonal directions
    # are at most 6 times the respective Taylor-coefficient limits.
    axial, diag = 6*150000, 6*550000
    mixed = Fraction(axial+diag,3)
    extent = Fraction(201,10**9)
    assert (1-Fraction(lo)-extent)**2<2<(1-Fraction(hi)+extent)**2
    assert Fraction(y)<extent
    assert Fraction(96,100)-2*mixed*extent > Fraction(39,100)
    assert (mixed+axial)*extent < Fraction(47,100)
    assert Fraction(39,100)>Fraction(2,3)*Fraction(47,100)
    wide=[[lo,hi],[0,y]]
run(["node",str(Path(__file__).with_name("verify-coorbital-mixed-zero-mass-corner.js"))],
    input=json.dumps([qa,H,ref,wide]),text=True,check=True)
