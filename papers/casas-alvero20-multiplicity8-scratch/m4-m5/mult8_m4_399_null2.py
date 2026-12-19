from itertools import combinations
import sympy as SS
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0])
x,y=SS.symbols('x y')
for L in ([1,4,2,5,2,5],[1,4,2,5,3,5],[1,4,3,5,2,5]):
 s=399;ks=[k for k in range(8,19) if s>>(k-8)&1]
 U=sorted(set(L)-{0});n=len(U); W={k:U.index(j) for k,j in zip(ks,L)}
 R=HasseDDRing(14,10);R.hasse_mark=0
 R.pairs=[(U.index(i),U.index(j)) for i,j in combinations(U,2) if j<4]
 def vals(V,k):return [R.digit(u,2*d+k)[0] for u,d in zip(R.evaluation(s,W,V,[2]*n,8),[9]+[11]*n+[10]*(1+len(R.pairs)))]
 def add(V,c,j):return [R.add(v,R.monomial((u,),j)) for v,u in zip(V,c)]
 V0=[R.monomial(((0 if i<4 else 1 if i==4 else 13),),0) for i in U]
 b=vals(V0,2);M=[]
 for j in range(n):M.append(vals(add(V0,[int(i==j) for i in range(n)],1),1))
 M=list(map(list,zip(*M)));p,A=reduce(M,n);free=sorted(set(range(n))-set(p));assert len(free)==2
 K=[]
 for f in free:
  ker=[0]*n;ker[f]=1
  for i,j in enumerate(p):ker[j]=-A[i][f]%19
  K.append(ker)
 q1=[(v-w)%19 for v,w in zip(vals(add(V0,K[0],1),2),b)]
 q2=[(v-w)%19 for v,w in zip(vals(add(V0,K[1],1),2),b)]
 q3=[(a-v-w-e)%19 for a,v,w,e in zip(vals(add(V0,[sum(v)%19 for v in zip(*K)],1),2),q1,q2,b)]
 P,A=reduce([r+[a,c,d,bb] for r,a,c,d,bb in zip(M,q1,q2,q3,b)],n)
 T=[SS.Poly(v[-4]*x*x+v[-3]*y*y+v[-2]*x*y+v[-1],x,y,modulus=19).as_expr() for v in A[len(p):]]
 T=[v for v in T if v!=0]
 print(L,free,K,T,list(SS.groebner(T,x,y,modulus=19)),flush=True)
