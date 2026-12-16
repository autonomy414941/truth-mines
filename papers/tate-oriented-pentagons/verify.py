from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from sympy import Matrix, eye, ZZ, Poly, Symbol
from sympy.matrices.normalforms import smith_normal_form
E=list(combinations(range(5),2))
def eps(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
T=Matrix([[eps([next(iter(set(range(5))-{a,b,i,j})),i,j,a,b]) if len({a,b,i,j})==4 else 0 for i,j in E] for a,b in E])
B=Matrix([[int(e==(0,i))+int(e==(i,j))-int(e==(0,j)) for e in E] for i,j in combinations(range(1,5),2)])
M=B.row_join(B*(2*eye(10)-T)); cols=[tuple(M[:,j]) for j in range(20)]
def require(ok,msg):
 if not ok: raise ValueError(msg)
require(M.rank()==6, "weight rank")
C = Matrix([int((j-i)%5==1)-int((i-j)%5==1) for i,j in E])
Cp = Matrix([int((j-i)%5==2)-int((i-j)%5==2) for i,j in E])
require(T*C==2*C-Cp and T*Cp==-C-2*Cp and T*T*B.T==5*B.T, "star action")
EXPECTED = {1:{}, 2:{}, 3:{}, 4:{(0,4):10,(4,0):10}, 5:{},
            6:{(0,6):20,(1,5):20,(2,4):60,(3,3):300,(4,2):60,(5,1):20,(6,0):20}}
def tuples(k):
 h=defaultdict(set)
 for ls in combinations_with_replacement(range(40),k):
  u=[0]*20
  for l in ls:
   u[l//2]+=1-2*(l%2)
  if sum(map(abs,u))!=k:continue
  y=tuple(sum(u[j]*cols[j][c] for j in range(20)) for c in range(6))
  h[y].add(tuple(u))
 return h
H=[tuples(i) for i in range(4)]
def bidegree(z):
 return sum(map(abs,z[:10])),sum(map(abs,z[10:]))
def invariant(rows):
 if not rows:return 0,0
 S=smith_normal_form(Matrix(rows),domain=ZZ)
 d=[abs(S[i,i]) for i in range(min(S.shape)) if S[i,i]]
 return len(d),int(__import__('math').prod(d))
for n in range(1,7):
 p=n//2;q=n-p; R=set()
 for k,Us in H[p].items():
  for u in Us:
   for v in H[q].get(tuple(-x for x in k),()):
    z=tuple(a+b for a,b in zip(u,v))
    if sum(map(abs,z))==n:R.add(z)
 counts=Counter(map(bidegree,R))
 require(not any(a*b for a,b in counts) if n<6 else counts[(3,3)]>0,"minimum")
 require(dict(counts)==EXPECTED[n],"signed relation counts")
 print(n,sorted(counts.items()))
 if n==6:
  for ab in sorted(counts):
   print(ab,invariant([z for z in R if bidegree(z)==ab]))
  require(invariant([z for z in R if bidegree(z)==(3,3)])==(14,1),"saturation")
  require(invariant([z for z in R if bidegree(z)==(2,4)])==(14,2),"index two")
t=Symbol('t')
f=Poly(t**5-t**4-11*t**3+t**2+12*t-4,t)
require(len(f.intervals())==5 and f.galois_group()[0].order()==60 and Poly(f,t,modulus=13).is_irreducible,"quintic")
print("quintic: 5 real roots, A5, irreducible mod 13")
