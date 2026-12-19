from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
def rk(self,mask,W,weights,roots,offsets,steps,pivot=8):
 def rank(rows,rt,N,nvar):
  z=0;free=[];pivs=[]
  for j in range(len(rows[0])):
   i=next((i for i in range(z,len(rows)) if any(rows[i][j])),None)
   if i is None:free.append(j);continue
   rows[z],rows[i]=rows[i],rows[z]
   s=rt.finv(rows[z][j]);rows[z]=[rt.fmul(s,x) for x in rows[z]]
   for i in range(len(rows)):
    if i!=z:
     s=rows[i][j];rows[i]=[rt.fadd(x,rt.fmul(s,y),-1) for x,y in zip(rows[i],rows[z])]
   z+=1;pivs.append(j)
  return free,pivs
 U=[self.monomial(r,0) for r in roots]; n=len(U); L=self.evaluation(mask,W,U,weights,pivot); N=[v+1 for v in offsets]; b=[self.digit(x,v) for x,v in zip(L,N)]
 cols=[]
 for j in range(n):
  V=U[:];V[j]=self.add(V[j],self.monomial(self.one[:self.d],1))
  T=self.evaluation(mask,W,V,weights,pivot)
  cols.append([self.fadd(self.digit(x,v),y,-1) for x,v,y in zip(T,N,b)])
 M=[[col[i] for col in cols] for i in range(len(L))]
 rows=[row[:] for row in M]; free,pivs=rank(rows,self,N,n)
 if not free:return 'not-singular'
 if len(free)!=1:return ('larger-kernel',len(free))
 d=free[0]; kern=[self.zero[:self.d]]*n;kern[d]=self.one[:self.d]
 for i,j in enumerate(pivs):kern[j]=tuple(-x%19 for x in rows[i][d])
 R=HasseDDRing(16,self.K,self.pol);R.pairs=self.pairs;R.hasse_mark=self.hasse_mark
 X=[R.monomial(r,0) for r in roots]; ww=[2*w for w in weights]; nn=[2*v+2 for v in offsets]
 Y=[R.add(u,R.monomial(z,1)) for u,z in zip(X,kern)]
 T=R.evaluation(mask,W,Y,ww,pivot)
 assert all(not any(R.digit(q,v-1)) for q,v in zip(T,nn))
 q=[R.fadd(R.digit(t,v),u,-1) for t,v,u in zip(T,nn,b)]
 fq,pq=rank([r+[u] for r,u in zip(M,q)],self,N,n)
 fz,pz=rank([r+[u,v] for r,u,v in zip(M,q,b)],self,N,n)
 return (len(pq)-len(pivs),len(pz)-len(pivs))
HasseDDRing.reject=rk
s=open('mult8_m3_b_lifts.py').read().replace("if not ans or isinstance(ans,str):left.append((tt,ans))","left.append((tt,ans))").replace("left[:20]","Counter(a for t,a in left), [x for x in left if x[1] not in [(1,2)]][:8]")
exec(s)
