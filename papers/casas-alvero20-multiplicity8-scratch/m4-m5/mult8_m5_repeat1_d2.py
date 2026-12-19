from itertools import combinations,product
import sympy as S
exec(open('mult8_m5_rational_lift.py').read().split('A0=')[0])
t=S.symbols('t');z=2;q=[0,0,0,z,6,1]
l=-7*sum(j*q[j] for j in range(1,6))%19;q[0]=(-l-sum(q))%19
E=S.Poly(l*t**11+sum(w*t**i for i,w in enumerate(q)),t,modulus=19)
print('Q at zero',q[0],'root 1 multiplicity',next(j for j in range(11) if S.diff(E.as_expr(),t,j).subs(t,1)%19),flush=True)
assert q[0]
R=HasseDDRing(6,l*g5%19,(13,16,1));R.hasse_mark=0
for e,y in product((1,2),repeat=2):
 labels=[0,None,None,1,e,y];U=list(dict.fromkeys(x for x in labels if x is not None))
 W={k:(U.index(x) if x is not None else None) for k,x in zip(ks,labels)}
 R.pairs=[(1,2)] if len(U)==3 else []
 rr=[(0,1)]+[(1,0)]*(len(U)-1); off=[7]+[11]*len(U)+[10]*(1+len(R.pairs))
 out=rk(R,s,W,[1]*len(U),rr,off,6,8)
 if out=='not-singular':out=R.reject(s,W,[1]*len(U),rr,off,6,8)
 print(labels,out,flush=True)
