import sympy as S
from math import comb
a=S.Symbol('a');P=lambda x:S.Poly(x,a,modulus=19)
q=[0]*6+[-1]
for i in range(5,0,-1):q[i]=-sum(comb(7+j,7+i)*q[j] for j in range(i+1,7))
L=6*(a-1)**6 # K=1/L
# Q(1)=0 determines q0=-K-sum(q1..q6).
E=(a**12-1)+L*sum(q[j]*(a**j-1) for j in range(1,7))
H=-1+L*sum(q[j]*(comb(7+j,7)*a**j-1) for j in range(1,7))
g=S.gcd(P(E),P(H))
print('f=1 low coefficients:',[x%19 for x in q[1:]])
print('simple f resultant gcd:',S.factor_list(g))
print('f=0: H1 K',pow(6,-1,19),'H7/E K',(-(comb(13,7)-1))%19)
