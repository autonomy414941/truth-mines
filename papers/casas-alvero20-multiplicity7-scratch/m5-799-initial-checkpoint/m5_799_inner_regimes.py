from mult7_fast_field import HasseDDRing as Field
from weighted_pivot import initial_forms
ks=[7,8,9,10,11,15,16];H,_=initial_forms(799,dict(zip(ks,range(len(ks)))),[1]*8,8,12,7)
for S in open('m5-weighted-inner-profiles.log'):
 if not S.startswith('PROFILE '):continue
 N,*x=map(int,S.split()[1:]);P=tuple(x[:N+1]);x=x[N+1:];W=[tuple(x[i:i+N]) for i in range(0,5*N,N)];q=[tuple(x[i:i+N]) for i in range(5*N,11*N,N)]
 R=Field(1,1,P);z=(0,)*N;o=(1,)+z[1:];add=R.fadd;mul=R.fmul
 def pw(x,i):
  v=o
  for _ in range(i):v=mul(v,x)
  return v
 def eval(V,w):
  y=z
  for (n,p,e),k in H.items():
   if n!=w or p!=1 or e[-1]:continue
   v=o
   for x,j in zip(V,e):v=mul(v,pw(x,j))
   y=add(y,v,k)
  return y
 e=W[-1];d=W[-2];u=add(add(z,e,2),d,-1)
 def Q(u):
  y=z
  for c in q[::-1]:y=add(mul(y,u),c)
  return y
 print(N,W,'q0',q[0],'H3 grouped',eval(W+[d,e],11),'reflection available',u!=d and (not any(u) or not any(Q(u))), 'reflected',u,flush=True)
