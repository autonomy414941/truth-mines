import sympy as S
from math import comb
from pathlib import Path
t,x,y,e,c=S.symbols('t x y e c')
def expr(label,F,E,C,D,which,var,exclude):
 # var: free q3 unless D is fixed; a fixed normalization anchor equals 1.
 q=[0,0,0,var,0,0,1];q[5]=-14*F
 q[4]=-13*q[5]*E-91*E*E
 if D is not None:q[3]=-12*q[4]*D-78*q[5]*D*D-364*D**3
 q[2]=-sum(comb(8+j,10)*q[j]*C**(j-2) for j in range(3,7))
 if which is None:q[1]=y
 else:q[1]=-sum(q[j]*sum(which**i for i in range(j)) for j in range(2,7))
 q[0]=-sum(q)
 P=sum(v*t**j for j,v in enumerate(q))
 H=[0]*3
 for i,k in enumerate([8,9,11]):H[i]=sum(comb(8+j,k)*q[j]*t**(j-k+8) for j in range(k-8,7))
 L=[P,*H,q[0],q[1],q[3],1,1,*exclude]
 L=L+[1]*(16-len(L))
 L=[S.Poly(S.sympify(v).subs({x:e,y:c}),t,e,c,modulus=19).as_expr() for v in L]
 Path(f'mult8-m6-sextic-{label}.in').write_text('\n'.join(str(v).replace('**','^') for v in L)+'\n')
for j,C in enumerate([0,1,x]):expr(f'F1ExC{j}',1,x,C,None,x,y,[x,x-1])
for E in (0,1):
 expr(f'F1E{E}Cx',1,E,x,None,x,y,[x,x-1])
 for C in (0,1):expr(f'F1E{E}C{C}',1,E,C,None,None,x,[])
expr('F0E1Cx',0,1,x,None,x,y,[x,x-1])
for C in (0,1):expr(f'F0E1C{C}',0,1,C,None,None,x,[])
expr('F0E0D1Cx',0,0,x,1,x,None,[x,x-1])
for C in (0,1):expr(f'F0E0D1C{C}',0,0,C,1,None,None,[])
expr('F0E0D0C1',0,0,1,0,None,None,[])
