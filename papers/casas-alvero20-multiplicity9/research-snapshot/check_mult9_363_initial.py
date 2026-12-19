import sympy as S
from math import comb
from weighted_pivot import initial_forms
s=363
kvals=[9,10,12,14,15,17]
U=S.symbols('z v a b c d t')
z,v,a,b,c,d,t=U
H,T=initial_forms(s,{k:i for i,k in enumerate(kvals)},[1]*7,8,11,9)
g=[0]*20
for k in range(18,1,-1):
 if k<9 or s>>(k-9)&1:g[k]=(-comb(20,k)//19-sum(comb(j,k)*g[j] for j in range(k+1,19)))%19
g2=(comb(20,11)//19+sum(comb(j,11)*g[j] for j in range(11,19)))%19
Q=(13+11*v)*(t**10-2*t+1)+2*(t*t+13*t-14)
def forms(R,N,K):
 return sum(j*pow(K,-nu,19)*S.prod(z**i for z,i in zip(U,e)) for (w,nu,e),j in R.items() if w==N)
for V in (0,1,10,12):
 K=g2*(13+11*V)*pow(2,-1,19)%19
 f=forms(T,10,K)
 assert not (f.free_symbols & {a,b,c,d})
 P=[f.subs(t,y) for y in (z,v)]
 J=S.Matrix([[S.diff(e,y).subs({z:1,v:V}) for y in (z,v)] for e in P])
 print(V,K,J.det()%19,J[0,0]%19,flush=True)
for F,_ in S.Poly(v*Q.subs(t,v),v,modulus=19).factor_list()[1]:
 if F.degree()<2:continue
 h=-b*b+2*b*v-2*v*v+2*v-1
 J=S.groebner([F.as_expr(),b*Q.subs(t,b),h],b,v,modulus=19)
 print('equal-high',F.as_expr(),list(J),flush=True)
C=S.symbols('Z V A B C D')
for V in (0,1,12):
 K=g2*(13+11*V)*pow(2,-1,19)%19
 Y=U[:-1]; p0=forms(T,10,K); p1=forms(T,11,K)
 R=Q.subs(v,V); V0={z:1,v:V}
 eq=[forms(H,9,K).subs(V0)]
 F0=[forms(H,9,K)]+[p0.subs(t,y) for y in Y]
 F1=[forms(H,10,K)]+[p1.subs(t,y) for y in Y]
 for i,(f,g) in enumerate(zip(F0,F1)):
    E=(g+sum(S.diff(f,y)*k for y,k in zip(Y,C))).subs(V0)
    eq.append(E if i==0 else Y[i-1].subs(V0)*E)
 for y,k in zip(Y,C):
    e=R.subs(t,y).subs(V0)
    eq += [y.subs(V0)*e,k*e]
 J=S.groebner(eq,*C,a,b,c,d,modulus=19)
 print('first digit',V,list(J),flush=True)
from pivot_lift import Ring
print('v12 surviving layout',Ring(8,3).reject(363,{9:0,10:1,12:0,14:0,15:1,17:None},[1,1],[(1,),(12,)],[9,10,10],8,9))
print('Vprime at 10', S.diff(v*Q.subs(t,v),v).subs(v,10)%19)
f=forms(T,10,7)
print('E',S.Poly(f,*U,modulus=19).as_expr())
print('E10 at z=1 v=10',S.Poly(f.subs({z:1,v:10}),t,modulus=19).as_expr())
print('Q10',S.Poly(Q.subs(v,10),t,modulus=19).as_expr())
