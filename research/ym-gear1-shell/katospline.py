"""Rational bounds for Square-root L. No linear solvers or floating inequalities."""
from math import comb, factorial
from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def kl(n,N=36,scale=10**12):
 # on coordinate t=(k+u)/N, polynomial degree n-1
 def pieces(x,k):
  p=[]
  for j in range(k//N+1):
   a=k-j*N
   p.append([(-1)**j*comb(x,j)*a**(x-1-h)*(a+1)**h for h in range(x)])
  return [sum(col) for col in zip(*p)]
 def raise1(x,k):
  d=x-1
  v=[0]+pieces(d,k)+[0]
  return [N*(i*v[i]+(d-i)*v[i+1]) for i in range(x)]
 # two endpieces each cost (n-1)^2/(4 (n-2) (n-1)!)
 y=[(n-1)**2*scale//(2*(n-2)*factorial(n-1))+1]*2
 for j in range(N,(n-1)*N):
  for den,u,v in zip(pieces(n,j),raise1(n,j),raise1(n,j-N)):
   if den<=0:raise ArithmeticError
   # upper p^2/q from convexity, integrate each Bernstein basis
   for k,w in enumerate([u+v,u-v]):
    y[k]+=w*w*scale//(4*den*factorial(n)*N**n)+1
 return tuple(F(a,scale) for a in y)
def kato(m):
 loss=1/(1-m*m/2)**2-1
 return (1+m/2+m*m/8+loss)*F(2,3)
def need(x):
 if not x:raise ArithmeticError
def threshold(m,s,n):
 m,s=F(m),F(s)
 # Machin bounds will give pi < 3.141593.
 k,t=kl(n)
 g=16*F('3.141593')*F('.074184')/F('3.316624')
 need(F('3.316624')**2<11)
 a=g*k+n*m/4
 b=g*t+n*m/4
 c=kato(m)*(1+m/2)
 # exact 2x2 operator test
 pad=(1-c*a)*(1-c*b)-c*c*a*b*s*s
 need(1-c*a>0 and pad>0 and m<=F(1,3) and n>=3 and 0<=s<=1)
 print('n',n,'chord',m,'s',s,'det >',int(pad*10**8),'/1e8')
def checks():
 # Machin formula for pi, and binary entropy equality remainder.
 def atan(r,n):return sum((-1)**j*F(1,(2*j+1)*r**(2*j+1))for j in range(n))
 need(16*atan(5,7)-4*atan(239,2)<F('3.141593'))
 for i in range(22):
  for j in range(19):
   a,b=F(i,5),F(j,3)
   l=(a**3+b**3)/2-3*(a+b)*(a-b)**2/16
   # tangent bound at (a+b)/2
   mu=(a+b)/2
   need(l==3*mu*(a*a+b*b)/4-mu**3/2 and l*l<=((a*a+b*b)/2)**3)
 print("pi and entropy checks pass")
if __name__=="__main__":
 checks()
 for row in [('.1001','0',6),('.0953','.1',6),('.0905','.15',7),
      ('.0849','.2',7),('.0784','.25',8),('.0724','.3',8),
      ('.068','.334',8),('.066','.35',9),('.0602','.4',9),
      ('.0494','.5',10),('.0403','.6',12),('.0265','.8',16),('.01747','1',20)]:
  threshold(*row)
