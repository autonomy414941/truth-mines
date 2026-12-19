"""Exact symbolic coefficient verifier for the two repeated-inner short layouts."""
from collections import defaultdict
from math import comb
import sys
mode=sys.argv[1];N=3 if mode=='alias' else 5;J=27
Z=(0,)*N;E=10;K=7;P=19
MOD=[19**((J-1-i)//10+1) for i in range(10)]
def norm(a):
 out={}
 for (i,t),v in a.items():
  q,i=divmod(i,E);v=(v*(P*K)**q)%MOD[i]
  if v:out[i,t]=v
 return out
def mono(v=1,i=0,t=Z):return norm({(i,t):v})
def add(a,b,c=1):
 w=defaultdict(int,a)
 for k,v in b.items():w[k]+=c*v
 return norm(w)
def mul(a,b):
 w=defaultdict(int)
 for (i,k),x in a.items():
  for (j,l),y in b.items():
   q,r=divmod(i+j,E);w[r,tuple(a+b for a,b in zip(k,l))]+=x*y*(P*K)**q
 return norm(w)
def sc(a,i):return mul(a,mono(i=i))
def var(i,v=0):return add(mono(v),mono(t=tuple(int(j==i) for j in range(N))))
def eval(q,x):
 u={}
 for a in reversed(q):u=add(mul(u,x),a)
 return u
def dd(q,x,y):
 u=v={}
 for a in reversed(q):v=add(mul(v,x),u);u=add(mul(u,y),a)
 return v
A,D,C=var(0),var(1),var(2,3)
a=add(add(mono(1,2),sc(C,3)),sc(add(mono(11),A),4))
d=add(add(mono(1,2),sc(C,3)),sc(add(mono(3),D),4))
c=sc(C,3);W={8:a,10:c,11:d,13:c,16:c}
if mode!='alias':
 G,Y=var(3,8),var(4,5);g=sc(G,3);y=add(c,sc(Y,6));W|={15:g,16:y}
mask=447;abc={20:mono(1),19:{}}
for k in range(18,1,-1):
 if k>=8 and not mask>>(k-8)&1:abc[k]={};continue
 r=add(mono(1),W.get(k,{}));u={};p=mono(1)
 for j in range(k+1,21):
  p=mul(p,r);u=add(u,mul(p,abc[j]),-comb(j,k))
 abc[k]=u
H=mono(19)
for j in range(2,19):H=add(H,abc[j],j-1)
Q=[]
for i in range(8,21):
 u={}
 for j in range(i,21):u=add(u,abc[j],comb(j,i))
 Q.append(u)
H8Q=eval([(lambda x,j:add({},x,comb(9+j,8)-1))(x,j) for j,x in enumerate(Q[1:])],a)
ec=eval(Q,c);out=[H,add(eval(Q,d),ec,-1),H8Q,dd(Q,a,d)]
O=[16,24,22,22]
if mode!='alias':out.extend([dd(Q,c,g),dd(Q,c,y)]);O.extend([22,25])
out.append(ec);O.append(24)
def digit(v,i,t):
 q,r=divmod(i,10);return (v.get((r,t),0)//19**q)*pow(7,-q,19)%19
U=[tuple(int(i==j) for i in range(N)) for j in range(N)]
M=[];b=[]
for j,(w,o) in enumerate(zip(out,O)):
 for a,t in w:
  assert all(not digit(w,i,t) for i in range(a,o,10)),(j,a,t,o)
 assert digit(w,o,Z)==0
 b.append(digit(w,o+1,Z));M.append([digit(w,o,t) for t in U])
 print(j,len(w),M[-1],b[-1],flush=True)
# Rank and incompatible right side, over the prime field.
T=[r+[-y%19] for r,y in zip(M,b)];d=0
for i in range(N):
 j=next(j for j in range(d,len(T)) if T[j][i]);T[j],T[d]=T[d],T[j]
 s=pow(T[d][i],-1,19);T[d]=[x*s%19 for x in T[d]]
 for j in range(len(T)):
  if j!=d:
   z=T[j][i];T[j]=[(a-z*b)%19 for a,b in zip(T[j],T[d])]
 d+=1
assert any(r[-1] for r in T[d:])
print('rank',d,'augmented',d+1,flush=True)

