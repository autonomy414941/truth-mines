from pivot_lift_hasse_dd import HasseDDRing
class UnitRing(HasseDDRing):
 def __init__(self,e,K,unram,precision=8):
  super().__init__(e,1,unram,precision);self.unit=tuple(K);self._ip={(0):self.one[:self.d]}
 @staticmethod
 def poly(a,b,m,pol):
  c=[0]*(len(a)+len(b)-1);d=len(pol)-1
  for i,x in enumerate(a):
   for j,y in enumerate(b):c[i+j]+=x*y
  for j in range(len(c)-1,d-1,-1):
   for k in range(d):c[j-d+k]-=c[j]*pol[k]
  return tuple(c[i]%m if i<len(c) else 0 for i in range(d))
 def mul(self,a,b):
  d,e,M=self.d,self.e,self.M
  layers=[[0]*d for _ in range(e)]
  for i in range(e):
   U=a[i*d:(i+1)*d]
   if not any(U):continue
   for j in range(e):
    V=b[j*d:(j+1)*d]
    if not any(V):continue
    W=self.poly(U,V,M,self.pol)
    if i+j>=e:W=tuple(19*x for x in self.poly(W,self.unit,M,self.pol))
    h=layers[(i+j)%e]
    for k,w in enumerate(W):h[k]+=w
  return tuple(w%M for h in layers for w in h)
 def monomial(self,residue,v):
  q,r=divmod(v,self.e)
  if q:
   for j in range(q):residue=self.poly(residue,self.unit,self.M,self.pol)
   residue=tuple(19**q*x%self.M for x in residue)
  return (0,)*(r*self.d)+tuple(residue)+(0,)*((self.e-r-1)*self.d)
 def digit(self,a,v):
  q,r=divmod(v,self.e)
  if -q not in self._ip:
   if -1 not in self._ip:self._ip[-1]=self.finv(self.unit)
   for j in range(2,q+1):
    if -j not in self._ip:self._ip[-j]=self.fmul(self._ip[-j+1],self._ip[-1])
  return self.fmul(tuple(x//19**q%19 for x in a[r*self.d:(r+1)*self.d]),self._ip[-q])
