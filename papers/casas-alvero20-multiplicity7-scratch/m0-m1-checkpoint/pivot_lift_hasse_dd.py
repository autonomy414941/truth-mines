from pivot_lift import Ring,BIN
class HasseDDRing(Ring):
 def evaluation(self,mask,witness_map,scaled_roots,root_weights,pivot=10):
  base=super().evaluation(mask,witness_map,scaled_roots,root_weights,pivot)
  rt=[self.mul(u,self.monomial(self.one[:self.d],w)) for u,w in zip(scaled_roots,root_weights)]
  a=[self.zero]*21;a[20]=self.one
  for k in range(18,1,-1):
   if k>=pivot and not(mask>>(k-pivot)&1):continue
   j0=witness_map.get(k);r=self.one if j0 is None else self.add(self.one,rt[j0])
   pw=self.one
   for j in range(k+1,21):
    pw=self.mul(pw,r)
    a[k]=self.add(a[k],self.mul(a[j],pw),-BIN[j][k])
  Q=[]
  for i in range(21-pivot):
   s=self.zero
   for j in range(pivot+i,21):s=self.add(s,a[j],BIN[j][i+pivot])
   Q.append(s)
  for i,j in self.pairs:
   x,y=rt[i],rt[j];dv=z=self.zero
   for q in reversed(Q):
    dv=self.add(self.mul(dv,x),z)
    z=self.add(self.mul(z,y),q)
   base.append(dv)
  if getattr(self,'hasse_mark',None) is not None:
   x=rt[self.hasse_mark];h=self.zero
   for i in range(len(Q)-1,0,-1):
    h=self.add(self.mul(h,x),Q[i],BIN[pivot+i][pivot]-1)
   base.append(h)
  return base
