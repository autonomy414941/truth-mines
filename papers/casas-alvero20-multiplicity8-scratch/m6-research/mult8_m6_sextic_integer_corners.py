import sympy as S
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0].replace('from pivot_lift_hasse_dd import HasseDDRing',''))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
for label,e,K,U,ww,slots,offs in [
 ('half',2,1,[8,1,5],[1,1,1],[0,1,None,1,None,1,2,1],[4,8,8,8,7]),
 ('outer',5,6,[3,17,1,9],[2,2,1,2],[0,1,None,1,None,1,2,3],[7,17,17,11,17,15])]:
 R=HasseDDRing(e,K,precision=15);R.pairs=[];R.hasse_mark=0
 W=dict(zip(ks,slots));n=len(U)
 V=[R.monomial((x,),0) for x in U]
 def ev(v,k):return [R.digit(x,o+k)[0] for x,o in zip(R.evaluation(s,W,v,ww,8),offs)]
 def add(v,b,k):return [R.add(x,R.monomial((y,),k)) for x,y in zip(v,b)]
 b=ev(V,1);M=list(map(list,zip(*[[(x-y)%19 for x,y in zip(ev(add(V,[int(j==i) for j in range(n)],1),1),b)] for i in range(n)])))
 p,E=reduce([r+[-bb] for r,bb in zip(M,b)],n)
 assert all(r[-1]==0 for r in E[len(p):])
 f=next(iter(set(range(n))-set(p)));u=[0]*n;k=[0]*n;k[f]=1
 for j,i in enumerate(p):u[i]=E[j][-1];k[i]=-E[j][f]%19
 def pr(v):
  q,R=reduce([r+[x] for r,x in zip(M,v)],n)
  return [r[-1] for r in R[len(q):]]
 B0,B1,B2=[pr(ev(add(V,[(x+i*y)%19 for x,y in zip(u,k)],1),2)) for i in (0,1,-1)]
 t=S.symbols('t');C=[]
 for a,b,c in zip(B0,B1,B2):C.append(S.Poly(a+10*(b-c)*t+10*(b+c-2*a)*t*t,t,modulus=19))
 r=C[0]
 for h in C[1:]:r=S.gcd(r,h)
 print(label,'first parameter',r.as_expr(),[h.as_expr() for h in C],flush=True)
 for v in range(19):
  if r.eval(v)!=0:continue
  X=add(V,[x+v*y for x,y in zip(u,k)],1)
  for j in range(2,9):
   b=ev(X,j);N=[row[:] for row in M]
   if j>2:
    x=ev(add(X,k,j-1),j);N=[row+[(xx-yy)%19] for row,xx,yy in zip(M,x,b)]
   p,T=reduce([row+[-bb] for row,bb in zip(N,b)],len(N[0]))
   if any(row[-1] for row in T[len(p):]):print(label,v,'reject',j,flush=True);break
   y=[0]*len(N[0])
   for i,p0 in enumerate(p):y[p0]=T[i][-1]
   X=add(X,y[:n],j)
   if j>2:X=add(X,[xx*y[-1] for xx in k],j-1)
  else:print(label,v,'still open',flush=True)
