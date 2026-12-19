from pivot_lift_hasse_dd import HasseDDRing
def reduce(A,n):
 rows=[[(x%19) for x in r] for r in A];pivs=[];z=0
 for j in range(n):
  i=next((i for i in range(z,len(rows)) if rows[i][j]),None)
  if i is None:continue
  rows[z],rows[i]=rows[i],rows[z]
  f=pow(rows[z][j],-1,19);rows[z]=[f*x%19 for x in rows[z]]
  for i in range(len(rows)):
   if i==z:continue
   f=rows[i][j];rows[i]=[(x-f*y)%19 for x,y in zip(rows[i],rows[z])]
  pivs.append(j);z+=1
 return pivs,rows
for S in ([1,4,0,5,0,5],[1,4,1,5,1,5]):
 for N in (3,4,5,6):
  s=399;ks=[k for k in range(8,19) if s>>(k-8)&1]
  U=sorted(set(S)-{0});n=len(U); W={k:(U.index(j) if j else None) for k,j in zip(ks,S)}
  R=HasseDDRing(7*N,10);R.hasse_mark=0;R.pairs=[]
  def vals(V,k):return [R.digit(u,N*d+k)[0] for u,d in zip(R.evaluation(s,W,V,[N]*n,8),[9]+[11]*n+[10])]
  def add(V,c,j):return [R.add(v,R.monomial((u,),j)) for v,u in zip(V,c)]
  V0=[R.monomial(((0 if i<4 else 1 if i==4 else 13),),0) for i in U]
  b=vals(V0,N);M=[]
  for j in range(n):M.append(vals(add(V0,[int(i==j) for i in range(n)],1),1))
  M=list(map(list,zip(*M)));p,A=reduce(M,n);free=list(set(range(n))-set(p));assert len(free)==1
  ker=[0]*n;ker[free[0]]=1
  for i,j in enumerate(p):ker[j]=-A[i][free[0]]%19
  V=add(V0,ker,1)
  for j in range(2,N):
   B=vals(V,j);p,A=reduce([r+[-x] for r,x in zip(M,B)],n)
   if any(r[-1] for r in A[len(p):]):print('earlier',S,N,j,flush=True);break
   fix=[0]*n
   for i,k in enumerate(p):fix[k]=A[i][-1]
   V=add(V,fix,j)
  else:
   C=[(x-y)%19 for x,y in zip(vals(V,N),b)]
   pc,A=reduce([r+[c,bb] for r,c,bb in zip(M,C,b)],n+2)
   print(S,N,p,pc,flush=True)
   if n in pc:break
