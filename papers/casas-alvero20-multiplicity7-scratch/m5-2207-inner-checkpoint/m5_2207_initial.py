# Compute leading t-forms over F19, where t^7=19K.
from math import comb
from collections import defaultdict
import sympy as S
marks={7:0,8:1,9:2,10:3,11:4,14:5,18:6}
symbols=S.symbols('a b c d e u r K x')
N=9
base=(0,)*N
def scal(j=0):
 a=list(base)
 if j:a[j-1]=1
 return tuple(a)
def ins(P,n,v,i,y=0):
 if not v or n>=19:return
 if v%19==0:
  s=list(i);s[7]-=1;return ins(P,n+7,v//19,tuple(s),y)
 q=v+P[n].get(i,0)
 P[n][i]=q%19
 if q//19:
  s=list(i);s[7]-=1;ins(P,n+7,q//19,tuple(s),y)
C=[defaultdict(dict) for j in range(21)]
C[20][0][base]=1
for k in range(19,-1,-1):
 if 1<=k<7:continue
 for j in range(k+1,21):
  h=j-k
  for n,terms in sorted(C[j].items()):
   for a,b in terms.items():
    aa=list(a)
    if k in marks:
     aa[marks[k]]+=h;ins(C[k],n+h,-comb(j,k)*b,tuple(aa))
    else:ins(C[k],n,-comb(j,k)*b*(-1)**h,tuple(aa))
def fmt(p):
 return S.Add(*(v*S.Mul(*(x**n for x,n in zip(symbols,mon) if n)) for mon,v in p.items() if v))
Q=defaultdict(dict)
for j in range(7,21):
 for n,q in sorted(C[j].items()):
  for a,v in q.items():
   aa=list(a);aa[8]+=j-7;ins(Q,n+j-7,v,tuple(aa))
H=defaultdict(dict)
for j,sign in [(0,1)]:
 for n,terms in C[j].items():
  for a,v in terms.items():ins(H,n,sign*v,a)
for k,T in [('H1',H),('E',Q)]:
 nn=[(n,fmt(q)) for n,q in sorted(T.items()) if fmt(q)!=0]
 print(k,*nn[:3],sep='\n')
