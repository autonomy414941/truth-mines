from pivot_lift import Ring,P
class UnitRing(Ring):
 def __init__(self,e,K,unram,precision=8):
    self.ku=tuple(K)
    super().__init__(e,1,unram,precision)
    assert len(K)==self.d and any(i%P for i in K)
    self.kinv=self.finv(tuple(i%P for i in K))
 def kmul(self,a,b,M):
    d=self.d; p=self.pol; q=[0]*(2*d-1)
    for i,x in enumerate(a):
      for j,y in enumerate(b):q[i+j]=(q[i+j]+x*y)%M
    for i in range(2*d-2,d-1,-1):
      for j in range(d):q[i-d+j]=(q[i-d+j]-q[i]*p[j])%M
    return tuple(q[:d])
 def mul(self,a,b):
    e,d,M=self.e,self.d,self.M
    r=[[0]*d for _ in range(e)]
    for i in range(e):
     x=a[d*i:d*(i+1)]
     if not any(x):continue
     for j in range(e):
      y=b[d*j:d*(j+1)]
      if not any(y):continue
      w=self.kmul(x,y,M)
      if i+j>=e:w=self.kmul(w,tuple(P*k for k in self.ku),M)
      nr=(i+j)%e
      r[nr]=[(s+t)%M for s,t in zip(r[nr],w)]
    return tuple(x for v in r for x in v)
 def monomial(self,residue,v):
    d=self.d;q,r=divmod(v,self.e)
    a=tuple(residue)
    for _ in range(q):a=self.kmul(a,tuple(P*k for k in self.ku),self.M)
    return (0,)*(r*d)+a+(0,)*((self.e-r-1)*d)
 def digit(self,a,v):
    q,r=divmod(v,self.e);d=self.d
    x=tuple((a[r*d+i]//P**q)%P for i in range(d))
    for _ in range(q):x=self.kmul(x,self.kinv,P)
    return x
if __name__=='__main__':
 R=UnitRing(5,(3,1),(1,0,1));u=(1,2)
 for q in range(16):assert R.digit(R.monomial(u,q),q)==u
 r=Ring(5,6,(1,0,1));f=UnitRing(5,(6,0),(1,0,1))
 assert r.mul(r.monomial(u,6),r.monomial(u,7))==f.mul(f.monomial(u,6),f.monomial(u,7))
 print('PASS')
