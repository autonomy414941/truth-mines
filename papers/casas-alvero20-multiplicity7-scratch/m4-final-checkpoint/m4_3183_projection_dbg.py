from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
M=3183;g=7;g5=0
ks=[7,8,9,10,12,13,17,18];N=len(ks)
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
 b,c,d,r,s=V
 q3=sc(-11*g,d);q2=add(sc(15*g,mul(c,d)),pw(c,2),2*g)
 q1=add(add(sc(-9,mul(q2,b)),mul(d,pw(b,2)),g),pw(b,3),6*g)
 K=add(add(add(sc(6*g),q1,7),q2,16),q3,5)
 q0=add(add(add(add(sc(-g),K,-1),q1,-1),q2,-1),q3,-1)
 Q=[q0,q1,q2,q3,sc(g)]+[z]*7+[K]
 def ep(P,x):
  u=z
  for v in reversed(P):u=add(mul(u,x),v)
  return u
 for x in [a,b,c,d,r,s]:
  if any(x):assert not any(ep(Q,x))
 def Fd(x):return ep([sc(i,y) for i,y in enumerate(Q)][1:],x)
 p1b=add(add(sc(-9,q2),mul(b,d),2*g),pw(b,2),18*g)
 p2c=add(sc(15*g,d),c,4*g);p2d=sc(15*g,c)
 p1c=sc(-9,mul(b,p2c));p1d=add(sc(-9,mul(b,p2d)),pw(b,2),g)
 p3d=sc(-11*g)
 grad=[[z,z,z],[p1b,z,z],[p1c,p2c,z],[p1d,p2d,p3d]]
 loc=[a,b,c,d];ids=list(dict.fromkeys(x for x in loc if any(x)));n=len(ids)
 B=[z,a,b,c,d,r,s];D={x:Fd(x) for x in B if any(x)}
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
 def low(x,y):return [a,b,c,d,x,r,y,s]
 group={}
 for c0,(j,) in PP[9]:
  v=low(z,z)[j];group[v]=group.get(v,0)+c0
 grouped=not any(c0%19 for x,c0 in group.items() if any(x))
 def h2(x,y):
  v=low(x,y);h=hp(10,v)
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
 def ap(A,B,c0=1):
  return trim([add(A[i] if i<len(A) else z,B[i] if i<len(B) else z,c0) for i in range(max(len(A),len(B)))])
 def mp(A,B):
  if not A or not B:return []
  C=[z]*(len(A)+len(B)-1)
  for i,x in enumerate(A):
   for j,y in enumerate(B):C[i+j]=add(C[i+j],mul(x,y))
  return trim(C)
 def sp(c,A):return trim([mul(c,x) for x in A])
 def pg(A,B):
  while B:A,B=B,rem(A,B)
  return A
 def bco(v):
  n0=h2(z,v);n1=h2(a,v);n2=h2(sc(2),v)
  q=sc(10,add(add(n2,n1,-2),n0))
  return [n0,add(add(n1,n0,-1),q,-1),q]
 p0,p1,p2=bco(z),bco(a),bco(sc(2))
 c0=p0
 c2=[sc(10,add(add(w,v,-2),u)) for u,v,w in zip(p0,p1,p2)]
 c1=[add(add(v,u,-1),w,-1) for u,v,w in zip(p0,p1,c2)]
 assert not any(c2[1]) and not any(c2[2]) and not any(c1[2])
 c0,c1,c2=trim(c0),trim(c1),c2[0]
 Z=trim([z]+Q)
 if any(c2):
  A=[];B=[];v=inv(c2)
  for q in reversed(Z):
   A,B=ap(B,sp(v,mp(c1,A)),-1),ap([q],sp(v,mp(c0,A)),-1)
  R=ap(ap(sp(c2,mp(B,B)),mp(c1,mp(A,B)),-1),mp(c0,mp(A,A)))
 elif c1:
  R=[]
  for k,q in enumerate(Z):
   N=[q]
   for l in range(len(Z)-1):N=mp(N,c1 if l>=k else sp(sc(-1),c0))
   R=ap(R,N)
 else:R=c0
 W=pg(Z,R)
 if len(W)==1:C[mode,'H2']+=1;return
 if len(W)==2:
  u=sc(-1,mul(W[0],inv(W[1])))
  h0=h2(u,z);h1=h2(u,a);h2v=h2(u,sc(2))
  q=sc(10,add(add(h2v,h1,-2),h0))
  T=pg(Z,trim([h0,add(add(h1,h0,-1),q,-1),q]))
  if len(T)==1:C[mode,'H2']+=1;return
  if len(T)==2:
   v=sc(-1,mul(T[0],inv(T[1])))
   if not grouped:print('exotic-open',mode,h,V,u,v,flush=True);C[mode,'exotic-open']+=1
   else:C[mode,'grouped-handled']+=1
   return
 if grouped:C[mode,'grouped-handled']+=1;return
 print('higher',mode,h,V,W,c0,c1,c2,Z,flush=True);C[mode,'higher']+=1
for mode in ('threeouter','twoouter'):
 for line in open('m4-3183-'+mode+'.log'):
  if not line.startswith('PAIR '):continue
  h,*x=map(int,line.split()[1:]);P=tuple(x[:h+1]);y=x[h+1:];V=tuple(tuple(y[i:i+h]) for i in range(0,len(y),h))
  if (mode,P,V) in seen:continue
  seen.add((mode,P,V));run(mode,h,P,V)
print(dict(C),flush=True)
