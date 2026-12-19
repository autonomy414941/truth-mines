from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[8,9,10,11,15,16]
seen=set()
for path in ('m5-798-inner-special-atlas.log','m5-798-inner-special-atlas-ext.log'):
 for L in open(path):
  if not L.startswith('CASE '):continue
  N,qzero,*y=map(int,L.split()[1:]);G=tuple(y[:N+1]);y=y[N+1:];b,c,d,e,u,K=[tuple(y[i:i+N]) for i in range(0,len(y),N)]
  if (G,b,c,d,e,u,K) in seen:continue
  seen.add((G,b,c,d,e,u,K))
  R=Field(1,1,G);z=(0,)*N;a=(1,)+(0,)*(N-1);ad=R.fadd;mu=R.fmul
  def sc(k,x=a):return ad(z,x,k)
  def pw(x,j):
   t=a
   while j:
    if j%2:t=mu(t,x)
    x=mu(x,x);j//=2
   return t
  q4=sc(-2,e);q3=ad(sc(8,pw(d,2)),mu(d,e),3)
  q2=ad(ad(ad(sc(-5,pw(c,3)),mu(pw(c,2),e),-4),mu(c,pw(d,2)),-4),mu(mu(c,d),e),8)
  q1=ad(ad(ad(sc(3,pw(b,4)),mu(pw(b,3),e),7),mu(ad(pw(d,2),mu(d,e),-2),pw(b,2))),mu(b,q2),10)
  def df(x):return ad(ad(ad(ad(ad(sc(12,mu(K,pw(x,11))),pw(x,4),-15),mu(q4,pw(x,3)),4),mu(q3,pw(x,2)),3),mu(q2,x),2),q1)
  from weighted_pivot import initial_forms
  HH,QQ=initial_forms(798,dict(zip(ks,range(len(ks)))),[1]*7,8,11,7)
  V0=[b,c,d,e,u,e]
  def eval3(U):
   out=z
   for (w,p,es),coef in U.items():
    if w!=11 or p!=1 or es[-1]:continue
    y=a
    for x,i in zip(V0,es):y=mu(y,pw(x,i))
    out=ad(out,y,coef)
   return out
  T3=ad(eval3(QQ),eval3(HH),-14)
  if not any(T3):print(N,'constant reject');continue
  K=sc(-11,R.finv(T3))
  def df(x):return ad(ad(ad(ad(sc(-15,pw(x,4)),mu(q4,pw(x,3)),4),mu(q3,pw(x,2)),3),mu(q2,x),2),q1)
  vl=[b,c,d,e,u,e];ix=list(dict.fromkeys(q for q in vl if any(q)));W={k:(ix.index(q) if any(q) else None) for k,q in zip(ks,vl)}
  ambiguous=any(vl.count(q)>1 and not any(df(q)) for q in ix)
  if qzero or ambiguous:
   print(N,'exception',qzero,ambiguous,vl,K,flush=True);continue
  ring=FastExt(3,K,G,precision=4);ring.hasse_mark=None;ring.pairs=[]
  def F(V):
   H,*EE=ring.evaluation(798,W,V,[1]*len(ix),7)
   i=ix.index(a);E=EE[i]
   return [H,ring.add(E,H,-14)]+[ring.add(F,E,-1) for j,F in enumerate(EE) if j!=i]
  V=[ring.monomial(q,0) for q in ix];off=[(6 if u==d else 5),6]+[8]*(len(ix)-1)
  if any(any(ring.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)):
   print(N,'leading reject',flush=True);continue
  for n in range(1,8):
   B=[ring.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
   for j in range(len(V)):
    T=V[:];T[j]=ring.add(T[j],ring.monomial(a,n));L.append([ring.fadd(ring.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
   P,C,A=solve(ring,list(map(list,zip(*L))),B)
   if len(P)!=len(ix):print(N,'rank',n,len(P),len(ix),C is None,vl,K,flush=True);break
   if C is None:print(N,'reject',n,flush=True);break
   V=[ring.add(q,ring.monomial(w,n)) for q,w in zip(V,C)]
  else:print(N,'open',flush=True)
