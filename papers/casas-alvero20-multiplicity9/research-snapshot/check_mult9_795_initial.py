from weighted_pivot import initial_forms
import sympy as S
v,x,a,b=S.symbols("v x a b")
Q=(13+11*v)*(x**10-2*x+1)+2*(x*x+13*x-14)
V=S.Poly(v*Q.subs(x,v),v,modulus=19)
for F,_ in V.factor_list()[1]:
 f=F.as_expr()

 R=S.groebner([f,a*Q.subs(x,a),b*Q.subs(x,b),-9*a*a-a*v-2*b*b+4*b*v-6*v*v+9*v+5],a,b,v,modulus=19)
 print(f,list(R),flush=True)
from math import comb
s=795
g=[0]*20
for k in range(18,1,-1):
 if k<9 or s>>(k-9)&1:g[k]=(-comb(20,k)//19-sum(comb(j,k)*g[j] for j in range(k+1,19)))%19
g2=(comb(20,11)//19+sum(comb(j,11)*g[j] for j in range(11,19)))%19
K=g2*pow(16,-1,19)%19
print('K=',K)
z,vv,aa,c,bb,d,t=S.symbols('z vv aa c bb d t')
U=(z,vv,aa,c,bb,d,t)
H,T=initial_forms(s,{9:0,10:1,12:2,13:3,17:4,18:5},[1]*7,8,11,9)
def form(R,N):
 return sum(j*pow(K,-nu,19)*S.prod(z**i for z,i in zip(U,e)) for (w,nu,e),j in R.items() if w==N)
ys=(z,vv,c,d)
ds=S.symbols('Z V C D')
F0=[form(H,9)]+[form(T,10).subs(t,y) for y in ys]
F1=[form(H,10)]+[form(T,11).subs(t,y) for y in ys]
V0={z:1,vv:12,c:1,d:11,aa:a,bb:b}
eq=[S.Poly(f.subs(V0)+sum(w*S.diff(e,y).subs(V0) for y,w in zip(ys,ds)),*ds,a,b,modulus=19).as_expr() for e,f in zip(F0,F1)]
assert all(S.Poly(j.subs(V0),a,b,modulus=19).is_zero for j in F0)
qr=Q.subs(v,12)
J=S.groebner(eq+[a*qr.subs(x,a),b*qr.subs(x,b)],*ds,a,b,modulus=19)
print('exception',list(J),flush=True)
from pivot_lift import Ring
M=S.Matrix([[int(S.diff(e,y).subs(V0))%19 for y in ys] for e in F0])
from itertools import combinations
assert any(M[list(I),:].det()%19 for I in combinations(range(5),4))
assert int(qr.subs(x,0))%19
assert Ring(8,4).reject(795,{9:0,10:1,12:1,13:0,17:None,18:2},[1]*3,[(1,),(12,),(11,)],[9,10,10,10],6,9)==(2,(14,))
print("PASS 795")
