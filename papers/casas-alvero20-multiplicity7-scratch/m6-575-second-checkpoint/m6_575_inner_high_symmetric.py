from math import comb
from itertools import combinations
from collections import Counter
import sympy as S
X,z=S.symbols('X z');ys=S.symbols('y0:4');F=S.GF(19)
def words(n,c=0):
 if not n:yield ();return
 for i in range(c+2):
  for tail in words(n-1,max(c,i)):yield (i,)+tail
def sat(g,xs):
 t=S.Symbol('inv');W=S.prod(x*(x-1) for x in xs)*S.prod(x-y for x,y in combinations(xs,2))
 return S.groebner(list(g)+[t*W-1],t,*xs,modulus=19,order='grevlex')
N=Counter()
for w in words(6):
 r=max(w)
 if r<5:continue
 if w[0]==0:
  print(w,'zero multiplicity impossible',flush=True);N[r,'empty']+=1;continue
 print(w,'start',flush=True)
 fixed=w[5] or w[4] or w[0]
 elig=[i for i in range(1,r+1) if i not in {fixed,w[4],w[5]} and w.count(i)==1]
 assert len(elig)>=r-4
 omit=elig[:r-4];keep=[i for i in range(1,r+1) if i not in omit]
 lam={0:0,fixed:1};vs=[]
 for i in keep:
  if i!=fixed:lam[i]=ys[len(vs)];vs.append(lam[i])
 A=S.Poly(S.prod(X-lam[i] for i in keep),X)
 q5=-13*lam[w[5]]
 q4=-78*lam[w[4]]**2-12*q5*lam[w[4]]
 Su=A.nth(3)-q5;Pr=q4-A.nth(2)+Su*A.nth(3)
 D=z*z-Su*z+Pr
 lam[omit[0]]=z
 if len(omit)==2:lam[omit[1]]=Su-z
 P=A*S.Poly(X*X-Su*X+Pr,X);E=[]
 for j in range(4):
  H=S.expand(sum((comb(7+k,7+j)%19)*P.nth(k)*lam[w[j]]**(k-j) for k in range(j,7)))
  if H.has(z):H=S.Poly(H,z,domain=F.poly_ring(*vs)).resultant(S.Poly(D,z,domain=F.poly_ring(*vs)))
  E.append(H)
 G=S.groebner(E,*vs,modulus=19,order='grevlex')
 if list(G)==[1]:
  print(w,'empty',flush=True);N[r,'empty']+=1;continue
 J=sat(G,vs)
 if list(J)==[1]:
  print(w,'collapsed',flush=True);N[r,'empty']+=1;continue
 B=list(J.fglm('lex') if J.is_zero_dimensional else J)
 print(w,'residue candidates',keep,omit,fixed,B,flush=True);N[r,'live']+=1
print(N,flush=True)
