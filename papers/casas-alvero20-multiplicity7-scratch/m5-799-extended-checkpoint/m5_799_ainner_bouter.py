from itertools import combinations
import sympy as S
x,y,z=S.symbols('x y z')
for i,j in combinations(range(3),2):
 v=[0]*3;v[i]=y;v[j]=z;c,d,e=v
 q4=-2*e;q3=8*d*d+3*d*e;q2=-5*c**3-4*c*c*e-4*c*d*d+8*c*d*e;q1=3+7*e+d*d-2*d*e+10*q2
 K=-16-q4-q3-q2
 P=K*x**10+16*x**3+q4*x*x+q3*x+q2
 G=S.groebner([q1,P.subs(x,y),P.subs(x,z)],y,z,modulus=19)
 print(i,j,list(G),flush=True)
