from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
M=1455;g=10;g5=0
ks=[7,8,9,10,12,14,15,17];N=len(ks)
H,E=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(N+1),8,13,7)
sig=[E.get((13,1,tuple(int(i==j)+4*int(i==N) for i in range(N+1))),0) for j in range(N)]
PP={9:[],10:[],11:[]}
for (w,p,e),c in H.items():
 if w in PP:
  assert p==1 and sum(e)==w-8 and not e[-1]
  PP[w].append((c,[i for i,n in enumerate(e) for _ in range(n)]))
C=Counter();seen=set()
def run(mode,h,P,V):
 a=(1,)+(0,)*(h-1);z=(0,)*h;R=HasseDDRing(1,1,P);add=R.fadd;mul=R.fmul;inv=R.finv
 def sc(c,x=a):return add(z,x,c)
 def pw(x,n):
  u=a
  while n:
   if n&1:u=mul(u,x)
   x=mul(x,x);n//=2
  return u
 b,c,d,r,t,s=V
 q3=sc(-11*g,d);q2=add(sc(15*g,mul(c,d)),pw(c,2),2*g)
 q1=add(add(sc(-9,mul(q2,b)),mul(d,pw(b,2)),g),pw(b,3),6*g)
 K=add(add(add(sc(6*g),q1,7),q2,16),q3,5)
 q0=add(add(add(add(sc(-g),K,-1),q1,-1),q2,-1),q3,-1)
 Q=[q0,q1,q2,q3,sc(g)]+[z]*7+[K]
 def ep(P,x):
  u=z
  for v in reversed(P):u=add(mul(u,x),v)
  return u
 for x in [a,b,c,d,r,t,s]:
  if any(x):assert not any(ep(Q,x))
 def Fd(x):return ep([sc(i,y) for i,y in enumerate(Q)][1:],x)
 p1b=add(add(sc(-9,q2),mul(b,d),2*g),pw(b,2),18*g)
 p2c=add(sc(15*g,d),c,4*g);p2d=sc(15*g,c)
 p1c=sc(-9,mul(b,p2c));p1d=add(sc(-9,mul(b,p2d)),pw(b,2),g)
 p3d=sc(-11*g)
 grad=[[z,z,z],[p1b,z,z],[p1c,p2c,z],[p1d,p2d,p3d]]
 loc=[a,b,c,d];ids=list(dict.fromkeys(x for x in loc if any(x)));n=len(ids)
 B=[z,a,b,c,d,r,t,s];D={x:Fd(x) for x in B if any(x)}
 def col(x,j):return sumfield([mul(v,add(pw(x,k),a,-1)) for k,v in enumerate(grad[j],1)])
 def sumfield(x):
  y=z
  for v in x:y=add(y,v)
  return y
 J=[]
 H0=[add(add(sc(18*g),q2,16),q3,10),z,z,z]
 H0[0]=add(H0[0],K,-11)
 for j in range(1,4):H0[j]=sumfield([sc(c,v) for c,v in zip((7,16,5),grad[j])])
 J.append(H0)
 for x in ids[1:]:
  row=[col(x,j) for j in range(4)]
  row[0]=add(row[0],D[a],-1)
  j=loc.index(x);row[j]=add(row[j],D[x]);J.append(row)
 mat=[]
 for i,row in enumerate(J):
  v=[z]*n
  for x,y in zip(loc,row):
   if any(x):j=ids.index(x);v[j]=add(v[j],y)
  mat.append(v+[sc(int(i==j)) for j in range(n)])
 for i in range(n):
  j=next((j for j in range(i,n) if any(mat[j][i])),None)
  if j is None:
   print('rank',mode,h,V,flush=True);C[mode,'rank']+=1;return
  mat[i],mat[j]=mat[j],mat[i];inv0=inv(mat[i][i]);mat[i]=[mul(inv0,u) for u in mat[i]]
  for j in range(n):
   if j!=i:
    c0=mat[j][i];mat[j]=[add(u,mul(c0,v),-1) for u,v in zip(mat[j],mat[i])]
 def deltas(S):
  q31=add(sc(-66*g5,pw(d,2)),mul(S,d),-11)
  q21=add(add(sc(-220*g5,pw(c,3)),mul(S,pw(c,2)),-55),mul(q31,c),-10)
  q11=add(add(add(sc(-495*g5,pw(b,4)),mul(S,pw(b,3)),-165),mul(q31,pw(b,2)),-45),mul(q21,b),-9)
  def Y0(x):return sumfield([mul(K,pw(x,13)),mul(S,pw(x,4)),sc(g5,pw(x,5)),mul(q11,x),mul(q21,pw(x,2)),mul(q31,pw(x,3))])
  H0=sumfield([sc(12*g5),sc(-1,K),sc(6,S),sc(7,q11),sc(16,q21),sc(5,q31)])
  S0=[H0]+[add(Y0(x),Y0(a),-1) for x in ids[1:]]
  A={x:sc(-1,sumfield([mul(v,w) for v,w in zip(row[n:],S0)])) for x,row in zip(ids,mat)}
  A[z]=z
  def vel(x):
   if not any(x):return z
   h=add(add(Y0(a),Y0(x),-1),mul(D[a],A[a]))
   for j,v in enumerate(loc):
    h=add(h,mul(col(x,j),A[v]),-1)
   v=mul(h,inv(D.get(x,Fd(x))))
   if x in A:assert v==A[x]
   return v
  return vel
 def hp(w,p):
  y=z
  for c0,j in PP[w]:
   x=a
   for i in j:x=mul(x,p[i])
   y=add(y,x,c0)
  return y
 def low(x):return [a,b,c,d,r,x,t,s]
 group={}
 for c0,(j,) in PP[9]:
  v=low(z)[j];group[v]=group.get(v,0)+c0
 grouped=not any(c0%19 for x,c0 in group.items() if any(x))
 def h2(x):
  v=low(x);h=hp(10,v)
  if grouped:return h
  S=sumfield([sc(f,y) for f,y in zip(sig,v)])
  v1=deltas(S)
  for c0,(j,) in PP[9]:h=add(h,v1(v[j]),c0)
  return h
 def trim(v):
  while v and not any(v[-1]):v.pop()
  return v
 def rem(v,u):
  v=v[:];w=inv(u[-1])
  while len(v)>=len(u):
   j=len(v)-len(u);x=mul(v[-1],w)
   for i,y in enumerate(u):v[i+j]=add(v[i+j],mul(x,y),-1)
   trim(v)
  return v
 ff=[h2(x) for x in (z,a,sc(2))]
 c2=sc(10,add(add(ff[2],ff[1],-2),ff[0]));c1=add(add(ff[1],ff[0],-1),c2,-1)
 den=trim([ff[0],c1,c2]);out=[z]+Q
 while den:out,den=den,rem(out,den)
 if len(out)==1:C[mode,'H2']+=1;return
 if len(out)==2:U=[sc(-1,mul(out[0],inv(out[1])))]
 elif False:U=list(dict.fromkeys([c,add(sc(2,d),c,-1)]));U=[u for u in U if not any(u) or not any(ep(Q,u))]
 else:
  print('higher',mode,h,V,out,flush=True);C[mode,'higher']+=1;return
 for u in U:
  v=low(u)
  if not grouped:
   print('exotic-open',mode,h,V,u,flush=True);C[mode,'exotic-open']+=1;continue
  assert not any(h2(u))
  v1=deltas(sumfield([sc(f,y) for f,y in zip(sig,v)]))
  h3=hp(11,v)
  for c0,(i,j) in PP[10]:h3=add(h3,add(mul(v1(v[i]),v[j]),mul(v[i],v1(v[j]))),c0)
  if any(h3):C[mode,'H3']+=1;continue
  print('grouped-open',mode,h,V,u,flush=True);C[mode,'grouped-open']+=1
for mode in ('three','two'):
 for line in open('m4-'+mode+'-1455.log'):
  if not line.startswith('TRIPLE '):continue
  if line.split()[2:4]!=['0','0']:continue
  h,*x=map(int,(line.split()[1:2]+line.split()[4:]));P=tuple(x[:h+1]);y=x[h+1:];V=tuple(tuple(y[i:i+h]) for i in range(0,len(y),h))
  if (mode,P,V) in seen:continue
  seen.add((mode,P,V));run(mode,h,P,V)
print(dict(C),flush=True)
