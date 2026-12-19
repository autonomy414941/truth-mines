from itertools import product,combinations
from collections import Counter
import sys
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
mode=sys.argv[1];m=5 if mode=='long' else 10;r=m//5;h=3
I0=(4,-1,-2,7,1);R=HasseDDRing(m,7,I0,precision=20)
mask=447;ks=[8,9,10,11,12,13,15,16]
Z=(0,)*4;O=(1,0,0,0);alpha=(0,1,0,0)
def c(x):return (x%19,0,0,0)
def scale(x,j):return R.fadd(Z,x,j)
def powr(x,n):
 y=O
 while n:
  if n&1:y=R.fmul(y,x)
  x=R.fmul(x,x);n//=2
 return y
N=19**4
U=next(R.fadd(alpha,c(x)) for x in range(19) if powr(R.fadd(alpha,c(x)),(N-1)//2)==c(-1))
I=powr(U,(N-1)//4);assert R.fmul(I,I)==c(-1)
def sq(n):return scale(I,next(j for j in range(19) if -j*j%19==n%19))
def sqrt(x):
 if not any(x):return Z
 assert powr(x,(N-1)//2)==O
 q=(N-1)//16;m0=4;C=powr(U,q);T=powr(x,q);A=powr(x,(q+1)//2)
 while T!=O:
  n=next(n for n in range(1,m0) if powr(T,2**n)==O)
  y=powr(C,2**(m0-n-1));A=R.fmul(A,y);C=R.fmul(y,y);T=R.fmul(T,C);m0=n
 assert R.fmul(A,A)==x;return A
branches=[(Z,Z,(O,c(7),c(11)),False),
 (O,Z,(O,scale(R.fadd(c(-1),sq(-11)),10),scale(R.fadd(c(-1),sq(-11),-1),10)),False),
 (O,O,(O,scale(R.fadd(c(10),sq(72)),10),scale(R.fadd(c(10),sq(72),-1),10)),False)]
for j in (1,-1):
 b=scale(R.fadd(c(-5),sq(145),j),16);branches.append((b,O,(b,O,R.fadd(c(10),b,-1)),False))
branches.append((Z,O,(O,c(9)),True))
out=Counter()
for b,u,P,repeat in branches[2:5]:
 for e,f,g,y in product((Z,*P),repeat=4):
  if mode=='long':
   if f==y:continue
   k=R.fmul(c(12),R.finv(R.fadd(f,y,-1)))
  else:
   if f!=y or f!=u or e!=b or (b!=O and g!=b):continue
   S=R.fadd(scale(powr(R.fadd(g,f,-1),2),7),powr(R.fadd(e,f,-1),2),-5)
   if S==Z:continue
   k=sqrt(R.fmul(c(-1),R.finv(S)))
  def inner(v):return None if v==Z else (R.fmul(k,v),h)
  A=(O,r);rep=[A,inner(b),inner(u),A,inner(e),inner(f),inner(g),inner(y)]
  def visit(n,L,D):
   if n==len(rep):
     if b==O or L[0]!=L[3]:yield L
     return
   a=rep[n]
   if a is None:yield from visit(n+1,L+[None],D);return
   j=D.get(a,0);bound=2 if (a==A and b!=O) or (repeat and a==inner(O)) else 1
   for k0 in range(min(bound,j+1)):
    if mode=='short' and n==7 and (a,k0)!=L[5]:continue
    yield from visit(n+1,L+[(a,k0)],{**D,a:max(k0+1,j)})
  for L in visit(0,[],{}):
   U0=list(dict.fromkeys(a for a in L if a is not None));v=[x for (x,w),j in U0];ww=[w for (x,w),j in U0]
   W={k:U0.index(a) if a is not None else None for k,a in zip(ks,L)}
   R.pairs=[(i,j) for i,j in combinations(range(len(v)),2) if (ww[i]==ww[j]==h or (ww[i]==ww[j]==r and v[i]==v[j]))]
   R.hasse_mark=W[8];off=[m+3*r]+[11*r]*len(ww)+[8*r+2*h if ww[i]==h else 10*r for i,j in R.pairs]+[10*r]
   X=[R.monomial(x,0) for x in v];E=R.evaluation(mask,W,X,ww,8)
   if any(any(any(R.digit(z,k)) for k in range(p+1)) for z,p in zip(E,off)):
    out['initial']+=1;continue
   try:
    ans=rk(R,mask,W,ww,v,off,5,8)
    if ans=='not-singular':ans=R.reject(mask,W,ww,v,off,5,8)
   except (AssertionError,StopIteration):ans='engine'
   good=isinstance(ans,tuple) and (isinstance(ans[0],int) and isinstance(ans[1],tuple) or ans==(1,2) or ans[0]=='half-next' and ans[1]==2)
   out['excl' if good else 'open']+=1
   if not good:print('open',mode,b,u,e,f,g,y,L,ans,flush=True)
 print('branch',mode,b,u,repeat,dict(out),flush=True)

