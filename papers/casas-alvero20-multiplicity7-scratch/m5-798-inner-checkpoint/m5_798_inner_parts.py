from itertools import product,combinations
from pivot_lift_hasse_dd import HasseDDRing
from weighted_pivot import initial_forms
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[8,9,10,11,15,16];HH,QQ=initial_forms(798,dict(zip(ks,range(6))),[1]*7,8,11,7)
for raw,repeat,zero in [([1,0,1,1,1,1],1,False),([1,1,1,0,1,0],1,False),([18,16,18,1,18,1],None,True),([1,0,0,0,0,0],None,True)]:
 def F3(D):return sum(v*__import__('math').prod(x**i for x,i in zip(raw,e)) for (w,p,e),v in D.items() if (w,p)==(11,1) and not e[-1])%19
 T3=(F3(QQ)-14*F3(HH))%19
 print('chart',raw,'T3',T3,flush=True)
 if T3==0:continue
 K=-11*pow(T3,-1,19)%19
 deco=[i for i,v in enumerate(raw) if v==repeat or v==0 and zero]
 for act in product((0,1),repeat=len(deco)):
  B=dict(zip(deco,act))
  if repeat is not None and act[0]:continue
  if B.get(3,0)!=B.get(5,0):continue # r=e assumed in this check
  rr=[];W={}
  for i,q in enumerate(raw):
   mark=(q,B.get(i,0))
   if mark==(0,0):W[ks[i]]=None;continue
   if mark not in rr:rr.append(mark)
   W[ks[i]]=rr.index(mark)
  R=HasseDDRing(3,K,(0,1),precision=7)
  R.hasse_mark=None;R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][0]==rr[j][0]]
  idx=next(i for i,v in enumerate(rr) if v[0]==1)
  V=[R.monomial((x,),0) for x,m in rr]
  off=[6 if W[10]==W[15] else 5,6]+[8]*(len(rr)-1)+[7]*len(R.pairs)
  def F(V):
   H,*Q=R.evaluation(798,W,V,[1]*len(rr),7)
   anchor=Q[idx]
   return [H,R.add(anchor,H,-14)]+[R.add(x,anchor,-1) for j,x in enumerate(Q[:len(rr)]) if j!=idx]+Q[len(rr):]
  if any(any(R.digit(x,j)) for x,o in zip(F(V),off) for j in range(o+1)):
   print(raw,act,'leading reject',flush=True);continue
  for n in range(1,10):
   C0=[R.digit(x,o+n) for x,o in zip(F(V),off)];L=[]
   for j in range(len(V)):
    T=V[:];T[j]=R.add(T[j],R.monomial((1,),n));L.append([R.fadd(R.digit(x,o+n),w,-1) for x,o,w in zip(F(T),off,C0)])
   P,C,A=solve(R,list(map(list,zip(*L))),C0)
   if len(P)!=len(V):print(raw,act,'rank',n,len(P),len(V),C is None,flush=True);break
   if C is None:print(raw,act,'reject',n,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else:print(raw,act,'open',flush=True)
