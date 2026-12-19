import sympy as S
from itertools import combinations
from collections import Counter
import ast
u=S.Symbol('inv');C=Counter()
for l in open('m6-575-inner-factorized.log'):
 if l.startswith('completed ') or ' live' not in l:continue
 a,b=l.split(' live',1);w=ast.literal_eval(a);n=max(w)
 if n!=4:continue
 if n==1:print(w,'LIVE-fixed',flush=True);C[n,'live']+=1;continue
 i=b.index(']');xs=S.sympify(b[1:i+1]);A=S.sympify(b[i+1:].strip());assert len(xs)==n-1
 Cprod=S.prod(x*(x-1) for x in xs)*S.prod(x-y for x,y in combinations(xs,2))
 G=S.groebner(A+[u*Cprod-1],u,*xs,modulus=19,order='grevlex')
 if list(G)==[1]:C[n,'reject']+=1;continue
 print(w,'LIVE',list(G.fglm('lex') if G.is_zero_dimensional else G),flush=True);C[n,'live']+=1
print(C)
