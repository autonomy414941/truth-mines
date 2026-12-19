"""Exact finite-field rank checks for the shared-label O3--A6--O3."""
from itertools import combinations
from sympy import GF
from sympy.polys.fields import field
from collections import Counter
P=1009
K,r=field('r',GF(P))
S=K.ring
def parts(seq,n=4):
  if not seq:
    if n==0: yield ()
    return
  if n<=0:return
  a,*b=seq
  for k in range(len(b)+1):
    for c in combinations(b,k):
      rest=tuple(x for x in b if x not in c)
      for q in parts(rest,n-1):yield ((a,)+c,)+q
def check(groups,i,baseline):
  m=baseline[:]; T=[sum(m[x] for x in g)%P for g in groups]
  cuts=set(range(4))-{0,i}
  need=1
  for j in cuts:need=need*T[j]%P
  need=need*pow(T[i],-1,P)%P
  j=groups[0][0];m[j]=(m[j]-T[0]+need)%P;T[0]=need
  if min(m)==0 or min(T)==0:return None
  x,y,h,v,j,e=map(K,m)
  n=[K.zero]*6
  for p,g in enumerate(groups):
    for idx in g:n[idx]= (1 if p in [0,i] else -1)*K(m[idx])/T[p]
  B=sum(m)
  k=1+B/(e*(r-1))
  s=-(x+v+j+(y+e)*r)/h
  l=-(x+y+h+(v+e)*k)/j
  la=e*r*k/(2*n[5])
  DY=la*n[1]-y*r/2
  DH=la*n[2]-h*s/2
  DV=la*n[3]-v*k/2
  DJ=la*n[4]-j*l/2
  F=[]
  MM=[]
  for zz,DD,mm in [((1,r,s),(-DY-DH,DY,DH),(x,y,h)),((1,k,l),(-DV-DJ,DV,DJ),(x,v,j))]:
    a,b,c=zz;d0,d1,d2=DD;m0,m1,m2=mm
    F.append(-d1*(c-b)-d0*(c-a)-m2*(c-a)*(c-b))
    q=[DD[q]**3*(zz[j]-zz[l])/(mm[j]*mm[l])**2 for q,j,l in [(0,1,2),(1,2,0),(2,0,1)]]
    F.extend([q[0]-q[1],q[0]-q[2]])
  nums=[(a*(r-1)**k).numer for a,k in zip(F,[1,3,3,2,4,4])]
  assert all((a*(r-1)**k).denom.degree()<=0 for a,k in zip(F,[1,3,3,2,4,4]))
  assert nums[0].degree()==3
  X,Y,V,E=({0},{1},{3},{5})
  boundary=False
  for iz in [False,True]:
   for iw in [False,True]:
    Xg=X|({2} if iz else set())|({4} if iw else set())
    Yg=Y|(set() if iz else {2})
    Vg=V|(set() if iw else {4})
    if {frozenset(groups[j]) for j in [0,i]} != {frozenset(Xg),frozenset(E)} and {frozenset(groups[j]) for j in [0,i]} != {frozenset(Yg),frozenset(Vg)}:
     continue
    if set(map(frozenset,groups)) != set(map(frozenset,[Xg,Yg,Vg,E])):
     continue
    col=(r+sum(m[j] for j in Vg)/e).numer.monic()
    nums=[q.exquo(col) for q in nums]
    boundary=True
    break
   if boundary:break
  G=nums[0]
  for u in nums[1:]:G=G.gcd(u)
  assert G.degree()==0,(groups,i,G)
  return boundary
out=Counter(); rem=[]
for k in [4,5,6]:
 for sub in combinations(range(5),k-1):
  for groups in parts(sub+(5,)):
   for i in [1,2,3]:
    a=check(groups,i,[2,3,5,7,11,13])
    assert a is not None
    out[a]+=1
assert out=={True:4,False:371}
print("F_1009: 375 quotient-rank witnesses (4 universal boundary factors removed)")
