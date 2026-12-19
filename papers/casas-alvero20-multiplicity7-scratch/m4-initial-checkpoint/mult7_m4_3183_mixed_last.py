import re,ast
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
M=3183;ks=[7,8,9,10,12,13,17,18];C=Counter()
for l in open('mult7-m4-mixed-lowinner.log'):
 if not l.startswith('3183 boundary '):continue
 t,c,p,U,A=re.match(r'3183 boundary 1/4 (\d+) (\d+) (\([^)]*\)) (\(.*\)) (\([^)]*\))',l).groups()
 typ=int(t);c=int(c);p=ast.literal_eval(p);U=ast.literal_eval(U);A=ast.literal_eval(A)
 if (typ,c,U,A)!=(1,18,((15,0,0),(15,0,0),(4,0,0)),(2,0,0)):continue
 f=(0,1) if typ==1 else (16,9,9,1);d=len(f)-1;Z=(0,)*d;O=(1,*Z[1:]);A=A[:d]
 assert p==(0,0,1,0)
 R=HasseDDRing(8,12,f,precision=12)
 def sc(k,x=O):return R.fadd(Z,x,k)
 low=[A,Z,sc(c,A),Z] if typ==1 else [A,A,Z,A]
 L=[(2,x) for x in low]+[(2,R.fmul(A,U[0][:d])),(2,R.fmul(A,U[1][:d])),(1,O),(2,R.fmul(A,U[2][:d]))]
 U0=list(dict.fromkeys((j,x) for j,x in L if any(x)));n=len(U0)
 W={k:(None if not any(x) else U0.index((j,x))) for k,(j,x) in zip(ks,L)}
 R.hasse_mark=W[7];R.pairs=[];jo=W[17];ja=W[7]
 rw=[j for j,x in U0];V=[R.monomial(x,0) if j>1 else R.zero for j,x in U0]
 def ev(V):
  X=V[:];X[jo]=R.add(R.one,R.mul(V[jo],R.monomial(O,1)))
  H,*E,N=R.evaluation(M,W,X,rw,7)
  return [H,N,E[jo]]+[R.add(E[j],E[ja],-1) for j in range(n) if j not in (jo,ja)]
 off=[10,14,13]+[16]*(n-2)
 F=ev(V)
 x=R.digit(F[2],13);B=V[:];B[jo]=R.one
 k=R.fadd(R.digit(ev(B)[2],13),x,-1);assert any(k)
 V[jo]=R.monomial(sc(-1,R.fmul(x,R.finv(k))),0)
 ini=[[(j,R.digit(y,j)) for j in range(o+1) if any(R.digit(y,j))] for y,o in zip(ev(V),off)]
 if any(ini):print('initial',typ,c,U,A,ini,flush=True);C['initial']+=1;continue
 for h in range(1,31):
  b=[R.digit(y,o+h) for y,o in zip(ev(V),off)];L=[]
  for j in range(n):
   T=V[:];T[j]=R.add(T[j],R.monomial(O,h));L.append([R.fadd(R.digit(y,o+h),u,-1) for y,o,u in zip(ev(T),off,b)])
  piv,x,P=solve(R,list(map(list,zip(*L))),b)
  if len(piv)<n:print('rank',typ,c,U,A,h,len(piv),n,flush=True);C['rank']+=1;break
  if x is None:print('reject',typ,c,U,A,h,flush=True);C[h]+=1;break
  V=[R.add(x,R.monomial(y,h)) for x,y in zip(V,x)]
  assert all(not any(R.digit(y,k)) for y,o in zip(ev(V),off) for k in range(o+h+1))
  print('lift',h,x,flush=True)
 else:print('deep',typ,c,U,A,flush=True);C['deep']+=1
print(dict(C),flush=True)
