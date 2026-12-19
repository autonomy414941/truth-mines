import sympy as S
from math import comb
a,b,x=S.symbols('a b x');F=S.GF(19)
q=[0]*6+[-1]
for j in range(5,1,-1):q[j]=-sum(comb(7+k,7+j)*q[k] for k in range(j+1,7))
q[1]=-sum(comb(7+k,8)*q[k]*b**(k-1) for k in range(2,7))
K=-pow(12,-1,19)*sum(k*q[k] for k in range(1,7))
q[0]=-K-sum(q)
Q=lambda z:K*z**12+sum(q[k]*z**k for k in range(7))
H=lambda z:sum(comb(7+k,7)*q[k]*z**k for k in range(7))
E=S.Poly(Q(a),a,domain=F.poly_ring(b));HH=S.Poly(H(a),a,domain=F.poly_ring(b))
R=S.Poly(E.resultant(HH),b,modulus=19)
B=S.Poly(b*Q(b),b,modulus=19)
g=S.gcd(R,B)
print('degrees',R.degree(),B.degree(),g.degree(),S.factor_list(g))
for z in range(19):
 if int(g.eval(z))%19:continue
 X=S.gcd(S.Poly(Q(a).subs(b,z),a,modulus=19),S.Poly(H(a).subs(b,z),a,modulus=19))
 print('rational b',z,'a',S.factor_list(X),'K',int(K.subs(b,z))%19,'q1',int(q[1].subs(b,z))%19)
