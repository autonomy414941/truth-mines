from m5_native_ring import FastExt
from itertools import product,combinations
from math import comb
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,12,16];o=(1,)
def norm(x):return x%19
def parts(n,m,k=0):
 if n==0:yield ();return
 for i in range(min(m,k+1)):
  for pr in parts(n-1,m,max(k,i+1)):yield (i,)+pr
def lift(handle,raw,Q,K,den,offH,offInner,wOut,wIn):
 values=list(dict.fromkeys(x for x,w in raw if x));ids=[[i for i,(x,w) in enumerate(raw) if x==v and w==wOut] for v in values]
 def m(v):return next(j for j in range(len(Q)) if sum(comb(i,j)*Q[i]*pow(v,i-j,19) for i in range(j,len(Q)))%19)
 split=[list(parts(len(p),m(v))) if len(p)>1 else [tuple(0 for _ in p)] for v,p in zip(values,ids)]
 for ps in product(*split):
  tag=[(x,w,0) for x,w in raw]
  for loc,p in zip(ids,ps):
   for i,j in zip(loc,p):tag[i]=(raw[i][0],wOut,j)
  rr=list(dict.fromkeys(t for t in tag if t[0]));W={k:(rr.index(t) if t[0] else None) for k,t in zip(ks,tag)}
  R=FastExt(den,(K,),(0,1),precision=5);R.hasse_mark=W[7]
  R.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i][1]==rr[j][1]==wOut and rr[i][0]==rr[j][0]]
  offO=12*wOut
  if raw[0][1]!=wOut:
   offInner=den+4*wOut+2*wIn
   offs=[offH]+[offO if w==wOut else offInner for _,w,_ in rr]+[offO-wOut]*len(R.pairs)+[den+5*wOut]
  else:
   offs=[offH]+[offO]*len(rr)+[offO-wOut]*(len(R.pairs)+1)
  def F(V):
   out=R.evaluation(575,W,V,[w for x,w,j in rr],7)
   if raw[0][1]==wOut:return out
   a=R.mul(V[W[7]],R.monomial(o,wIn));D=out[-1]
   for i,(x,w,lab) in enumerate(rr):
    if w==wOut:continue
    z0=R.mul(V[i],R.monomial(o,w));c0=R.add(R.add(R.zero,a,8),z0,-1)
    out[1+i]=R.add(out[1+i],R.mul(c0,D),pow(7,-1,R.M))
   return out
  V=[R.monomial((x,),0) for x,w,j in rr]
  for n in range(1,9):
   if any(any(R.digit(q,z)) for q,u in zip(F(V),offs) for z in range(u+n)):
    print(handle,'leading',n,raw,ps,flush=True);break
   B=[R.digit(q,u+n) for q,u in zip(F(V),offs)];J=[]
   for j in range(len(V)):
    U=V[:];U[j]=R.add(U[j],R.monomial(o,n))
    J.append([R.fadd(R.digit(q,u+n),w,-1) for q,u,w in zip(F(U),offs,B)])
   I,C,A=solve(R,list(map(list,zip(*J))),B)
   if len(I)!=len(V):print(handle,'rank',n,len(I),len(V),C is None,raw,ps,flush=True);break
   if C is None:print(handle,'reject',n,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else:print(handle,'open',raw,ps,flush=True)
for c,e,d0,f0,r0 in product((1,2,17,18),(2,17),(0,1,4),(0,1,4),(0,1,4)):
 if f0==r0:continue
 a=14*pow((r0-f0)%19,-1,19)%19
 raw=[(a,2),(1,1),(c,1),(m:=d0*a%19,2),(e,1),(f0*a%19,2),(r0*a%19,2)]
 Q=[0,0,9,0,8,0,-1]+[0]*5+[3]
 lift('bce',raw,Q,3,6,8,14,1,2)
# Two profiles with e outside angle zero and a distant nonzero d.
for chart,Lo in [('abd',[1,4,0,4,0,0,0]),('bcd',[0,1,1,2,0,0,0])]:
 a,b,c,d,e,f,r=Lo
 innerRoots=(0,1) if chart=='abd' else (0,1,4)
 Q=([0,5,0,7,0,0,-1]+[0]*5+[8]) if chart=='abd' else ([0,0,8,8,0,0,-1]+[0]*5+[4])
 K=Q[-1]
 for e0,f0,r0 in product(innerRoots,repeat=3):
  if f0==r0:
   if e0==f0:continue
   # At sigma=1/4, s=t^3 and t^12=19K^2. Outer t^2 has sixth power 19K.
   # H1 equality: -2 s^2*(e-f)^2 + (t^2)^3*d^3 =0.
   rhs=d**3*pow(2*(e0-f0)**2%19,-1,19)%19
   sq=[a for a in range(1,19) if a*a%19==rhs]
   if not sq:print(chart,'NEEDS-FIELD',e0,f0,r0,rhs,flush=True)
   opts=[(u,12,2,3,18, 12+2*(6-(1 if chart=='abd' else 2))+3*(1 if chart=='abd' else 2),K) for u in sq]
  else:
   u=(-d**3*pow((6*(r0-f0))%19,-1,19))%19
   opts=[(u,6,1,3,9,6+(6-(1 if chart=='abd' else 2))+3*(1 if chart=='abd' else 2),K)]
  for u,den,wo,wi,h,inn,KK in opts:
   # choose t^den=19K. When wo=2, (t^2)^6=t^12=19K.
   raw=[(a,wo) if chart=='abd' else (u,wi),(b,wo),(c,wo),(d,wo),(e0*u%19,wi),(f0*u%19,wi),(r0*u%19,wi)]
   lift(chart,raw,Q,KK,den,h,inn,wo,wi)
