import sympy as S
from math import comb
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0].replace('from pivot_lift_hasse_dd import HasseDDRing',''))
# local reduce above only handles integer residues
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1];W=dict(zip(ks,[0,1,2,1,1,2,3,0]))
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(j,i)*coef[j] for j in range(i+1,21) if j<20)-comb(20,i)*0)%19
g6=(comb(20,14)//19+sum(comb(j,14)*coef[j] for j in range(14,19)))%19
A=[1,4,1,4,4,1];q=[0]*6+[1]
for i in reversed(range(6)):q[i]=-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,7))%19
K=-sum(q)*g6%19;R=HasseDDRing(5,K);R.pairs=[(0,2)];R.hasse_mark=0
V=[R.monomial((x,),0) for x in (1,4,1,17)];offs=[6]+[11]*4+[10,10]
def eval(v,n):return [R.digit(x,k+n)[0] for x,k in zip(R.evaluation(s,W,v,[1]*4,8),offs)]
def add(v,b,n):return [R.add(x,R.monomial((y,),n)) for x,y in zip(v,b)]
b=eval(V,1);M=list(map(list,zip(*[[(x-y)%19 for x,y in zip(eval(add(V,[int(j==i) for j in range(4)],1),1),b)] for i in range(4)])))
p,E=reduce([r+[-bb] for r,bb in zip(M,b)],4)
assert all(r[-1]==0 for r in E[len(p):])
f=next(iter(set(range(4))-set(p)));u=[0]*4;k=[0]*4;k[f]=1
for j,i in enumerate(p):u[i]=E[j][-1];k[i]=-E[j][f]%19
def pr(v):
 p,R=reduce([r+[x] for r,x in zip(M,v)],4)
 return [r[-1] for r in R[len(p):]]
B0,B1,B2=[pr(eval(add(V,[(x+i*y)%19 for x,y in zip(u,k)],1),2)) for i in (0,1,-1)]
t=S.symbols('t');C=[]
for a,b,c in zip(B0,B1,B2):C.append(S.Poly(a+10*(b-c)*t+10*(b+c-2*a)*t*t,t,modulus=19))
g=C[0]
for h in C[1:]:g=S.gcd(g,h)
print(p,f,g.as_expr(),[h.as_expr() for h in C])
