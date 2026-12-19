from m5_native_ring import FastExt,Field
from pivot_lift import BIN
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,15,16]
frames=[]
for l in open('m5-799-ainner-c-e-roots.log'):
 t,*v=l.split();v=tuple(map(int,v))
 if t=='PROFILE':
  N,sf,qzero,*y=v;P=tuple(y[:N+1]);y=y[N+1:];B,D=[tuple(y[i:i+N]) for i in range(0,len(y),N)];frames.append((P,sf,qzero,B,D,[]))
 elif t=='ROOT':frames[-1][-1].append((v[0],tuple(v[1:])))
for j,(P,sf,qzero,B,D,roots) in enumerate(frames):
 N=len(P)-1;f=Field(1,1,P);a=(1,)+(0,)*(N-1);z=(0,)*N
 sc=lambda k:(k%19,)+z[1:]
 assert not qzero
 for m,U in roots:
  if U==D:continue
  amp=f.fmul(sc(10),f.finv(f.fadd(D,U,-1)))
  raw=[(amp,2),(f.fmul(B,amp),2),(a,1),(f.fmul(D,amp),2),(sc(13),1),(f.fmul(U,amp),2),(sc(13),1)]
  rr=list(dict.fromkeys(x for x in raw if any(x[0])));W={k:(rr.index(v) if any(v[0]) else None) for k,v in zip(ks,raw)}
  R=FastExt(7,sc(10),P,precision=4);R.hasse_mark=W[7];R.pairs=[]
  def coeff2(V):
   rt=[R.mul(u,R.monomial(a,w)) for u,(x,w) in zip(V,rr)];A=[R.zero]*21;A[20]=R.one
   for k in range(18,1,-1):
    if k>=7 and k not in W:continue
    i=W.get(k);r=R.one if i is None else R.add(R.one,rt[i]);pw=R.one
    for l in range(k+1,21):pw=R.mul(pw,r);A[k]=R.add(A[k],R.mul(A[l],pw),-BIN[l][k])
   y=R.zero
   for i in range(9,21):y=R.add(y,A[i],BIN[i][9])
   return y
  def F(V):
   Y=R.evaluation(799,W,V,[w for x,w in rr],7)
   return [Y[1+W[9]],Y[1+W[11]],coeff2(V)]
  V=[R.monomial(x,0) for x,w in rr];off=[12,12,10]
  assert not any(any(R.digit(q,n)) for q,o in zip(F(V),off) for n in range(o+1)),(j,U)
  B0=[R.digit(q,o+1) for q,o in zip(F(V),off)];L=[]
  for k in [9,11]:
   T=V[:];T[W[k]]=R.add(T[W[k]],R.monomial(a,1));L.append([R.fadd(R.digit(q,o+1),w,-1) for q,o,w in zip(F(T),off,B0)])
  Ps,C0,A=solve(R,list(map(list,zip(*L))),B0)
  assert len(Ps)==2
  print(j,U,'reject' if C0 is None else 'open',flush=True)
