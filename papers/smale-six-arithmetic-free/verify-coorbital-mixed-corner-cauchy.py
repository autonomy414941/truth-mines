import sympy as s
A=s.QQ.algebraic_field(s.sqrt(2),s.I)
R=A.from_sympy(s.sqrt(2)); I=A.from_sympy(s.I)
o=A.one; z=A.zero
C=lambda a:A.convert(a)
N=8
alpha_bar=R-I
def conj(q):
 v=z
 for c in q.to_list():v=v*alpha_bar+C(c)
 return v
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
    if i+j+k+l<=N:r[i+k,j+l]=r.get((i+k,j+l),z)+a*v
  return J(r)
 __rmul__=__mul__
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  v=J(1)
  for i in range(n):v=v*self
  return v
 def inv(self):
  a=self.a.get((0,0),z); d=(self-J(a))*J(o/a)
  return J(o/a)*sum((-d)**i for i in range(N+1))
 def __truediv__(self,b):return self*(b if isinstance(b,J) else J(b)).inv()
 def cc(self):return J({p:conj(a) for p,a in self.a.items()})
 def re(self):return (self+self.cc())/2
 def im(self):return (self-self.cc())/J(2*I)
 def coef(self,i,j):return self.a.get((i,j),z)
 def n2(self):return self*self.cc()
def F(d,k):
 return -2*k*d**4+(1+14*k-23*k*k)*d**3+(-7-13*k+71*k*k-63*k**3)*d*d+(12-35*k+42*k*k-27*k**3)*d-2*k
def G(d,k,t):return t**3-t*t+d*k*t-d*k*k
d0=1-R; k0=3+2*R
ts=[-1-R,(1+R/2)*(1+I),(1+R/2)*(1-I)]
def lift(f,x):
 v=f(J(x)); assert v.coef(0,0)==z
 b=f(J({(0,0):x,(0,1):o})).coef(0,1)
 a={(0,0):x}
 for i in range(1,N+1):
  a[i,0]=-f(J(a)).coef(i,0)/b
 return J(a)
D=J({(0,0):d0,(1,0):o})
K=lift(lambda k:F(D,k),k0)
T=[lift(lambda t:G(D,K,t),t) for t in ts]
def xy(t):
 from math import comb
 return J({(i-j,j):t.coef(i,0)*comb(i,j)*I**j for i in range(N+1) for j in range(i+1)})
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
from fractions import Fraction as Qq
from math import inf,nextafter
from pathlib import Path
from subprocess import run
import json
L=Qq("1.41421356237309504880168872420969807856967187537694")
V=L+Qq(1,10**50)
assert L*L<2<V*V
assert A.ext.as_expr()==s.sqrt(2)+s.I
assert conj(R)==R and conj(I)==-I
def pair_bounds(a,b):
 return a+min(b*L,b*V),a+max(b*L,b*V)
def field_pair(q):
 p=[Qq(x.numerator,x.denominator) for x in q.to_list()]
 a,b,c,d=([Qq(0)]*(4-len(p))+p)
 return (d+b,c-a),(c+5*a,2*b)
def field_bounds_real(q):
 re,im=field_pair(q)
 if any(im):raise ValueError("expected real series coefficient")
 return pair_bounds(*re)
def bounded(q):
 a,b=field_bounds_real(q)
 return max(abs(a),abs(b))
def complex_box(q):
 return [[nextafter(float(a),-inf),nextafter(float(b),inf)] for a,b in
         [pair_bounds(*pair) for pair in field_pair(q)]]
assert all(E.coef(i,j)==z for i in range(N+1) for j in range(N+1-i) if j%2==0)
assert all(g.coef(0,0)==z for g in G1)
assert min(-field_bounds_real(g.coef(0,1))[1] for g in G1)>Qq(105,100)
assert max(bounded(g.coef(1,0)) for g in G1)<Qq(1,2)
assert field_bounds_real(E.coef(1,1))[0]>Qq(96,100)
r=Qq(1,250000); rho=Qq(1,20000); q=r/rho
tail=q**(N+1)*((N+2)-(N+1)*q)/(1-q)**2
def omitted(f,m):
 return sum(bounded(f.coef(i,n-i))*r**(n-m) for n in range(m+1,N+1) for i in range(n+1))
assert max(omitted(g,1) for g in G1)+Qq(74,1000)*tail/r < Qq(1,100)
assert omitted(E,2)+Qq(6,1000)*tail/r**2 < Qq(57,100)
H=[[-.414313562374,-.414113562373],[-.000100000001,.000100000001]]
K=[[-.414217562374,-.414209562372],[-.000004000001,.000004000001]]
for box,radius in [(H,2*rho),(K,r)]:
 assert Qq(box[0][0])<1-V-radius<1-L+radius<Qq(box[0][1])
 assert Qq(box[1][0])<-radius<radius<Qq(box[1][1])
qa=[[4,1,-2],[3,0,1],[3,1,14],[3,2,-23],[2,2,71],[2,3,-63],
    [1,0,12],[1,1,-35],[1,2,42],[1,3,-27],[2,0,-7],[2,1,-13],[0,1,-2]]
a,b=s.symbols("a b")
assert s.expand(F(a,b)-sum(c*a**i*b**j for i,j,c in qa))==0
run(["node",str(Path(__file__).with_name("verify-coorbital-mixed-corner-cauchy.js"))],
    input=json.dumps([qa,H,K,[complex_box(d0),complex_box(k0),list(map(complex_box,ts))]]),
    text=True,check=True)
print("Cauchy corner radius 1/250000 certified")
