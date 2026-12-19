from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
def rk(self,mask,W,weights,roots,offsets,steps,pivot=8):
 U=[self.monomial(r,0) for r in roots]; L=self.evaluation(mask,W,U,weights,pivot); N=[v+1 for v in offsets]; b=[self.digit(x,v) for x,v in zip(L,N)]
 cols=[]
 for j in range(len(U)):
  V=U[:];V[j]=self.add(V[j],self.monomial(self.one[:self.d],1))
  T=self.evaluation(mask,W,V,weights,pivot)
  cols.append([self.fadd(self.digit(x,v),y,-1) for x,v,y in zip(T,N,b)])
 rows=[[col[i] for col in cols]+[tuple(-x%19 for x in bb)] for i,bb in enumerate(b)]; z=0; free=[]
 for j in range(len(U)+1):
  i=next((i for i in range(z,len(rows)) if any(rows[i][j])),None)
  if i is None:free.append(j);continue
  rows[z],rows[i]=rows[i],rows[z]
  s=self.finv(rows[z][j]);rows[z]=[self.fmul(s,x) for x in rows[z]]
  for i in range(len(rows)):
   if i!=z:
    s=rows[i][j];rows[i]=[self.fadd(x,self.fmul(s,y),-1) for x,y in zip(rows[i],rows[z])]
  z+=1
 return (tuple(free),bool(len(U) not in free))
HasseDDRing.reject=rk
s=open('mult8_m3_b_lifts.py').read().replace("if not ans or isinstance(ans,str):left.append((tt,ans))","left.append((tt,ans))").replace("left[:20]","Counter((len(set(t)-{0}),a) for t,a in left), [x for x in left if not x[1][1]][:6]")
exec(s)
