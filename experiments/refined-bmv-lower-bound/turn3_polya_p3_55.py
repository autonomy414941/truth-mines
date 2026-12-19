# Parametric p=3 certificate for E_{5,5}: eigenvalues l0=a, l1=a+b, l2=a+b+c (a,b,c>=0).
# G^(m)(a,b,c) * (a+b+c)^k = sum_{|mu|=5+k} (a,b,c)^mu Q^(m)_mu,  Q^(m)_mu psd  (Polya-type).
import itertools, sys
from collections import defaultdict
from fractions import Fraction
import numpy as np, cvxpy as cp
kP=int(sys.argv[1]); slack=len(sys.argv)>2 and sys.argv[2]=='slack'
p=3
def canon(s):
    c=[]
    for r in range(5):
        t=s[r:]+s[:r]; c.append(t); c.append(t[::-1])
    return min(c)
seqs=list(itertools.product(range(p),repeat=5))
classes=sorted(set(canon(s) for s in seqs)); cid={c:i for i,c in enumerate(classes)}
pairs=list(itertools.product(range(p),repeat=2))
diag=set(cid[canon((m,b,a,a,b))] for m in range(p) for (a,b) in pairs)
def mul(P,Q):
    out=defaultdict(Fraction)
    for x,cx in P.items():
        for y,cy in Q.items(): out[tuple(i+j for i,j in zip(x,y))]+=cx*cy
    return out
def pw(P,k):
    out={(0,0,0):Fraction(1)}
    for _ in range(k): out=mul(out,P)
    return out
L=[{(1,0,0):Fraction(1)},{(1,0,0):Fraction(1),(0,1,0):Fraction(1)},{(1,0,0):Fraction(1),(0,1,0):Fraction(1),(0,0,1):Fraction(1)}]
Lp=[[pw(L[i],e) for e in range(6)] for i in range(3)]
comps=[c for c in itertools.product(range(6),repeat=5) if sum(c)==5]
tgt=[defaultdict(Fraction) for _ in classes]
for s in seqs:
    poly=defaultdict(Fraction)
    for c in comps:
        t={(0,0,0):Fraction(1,126)}
        for pos in range(5): t=mul(t,Lp[s[pos]][c[pos]])
        for k,v in t.items(): poly[k]+=v
    t={(0,0,0):Fraction(-1)}
    for pos in range(5): t=mul(t,Lp[s[pos]][1])
    for k,v in t.items(): poly[k]+=v
    for k,v in poly.items(): tgt[cid[canon(s)]][k]+=v
S=pw({(1,0,0):Fraction(1),(0,1,0):Fraction(1),(0,0,1):Fraction(1)},kP)
tgt=[mul(T,S) for T in tgt]
mons=[m for m in itertools.product(range(6+kP),repeat=3) if sum(m)==5+kP]
Q={(m,mu):cp.Variable((9,9),symmetric=True) for m in range(p) for mu in mons}
mpq=[[[cid[canon((m,P[1],P[0],R[0],R[1]))] for R in pairs] for P in pairs] for m in range(p)]
terms=[[] for _ in classes]
for m in range(p):
    for i in range(9):
        for j in range(9): terms[mpq[m][i][j]].append((m,i,j))
cons=[Qv>>0 for Qv in Q.values()]
for c in range(len(classes)):
    for mu in mons:
        expr=sum(Q[(m,mu)][i,j] for (m,i,j) in terms[c])
        rhs=float(tgt[c].get(mu,0))
        cons.append(expr<=rhs if (slack and c in diag) else expr==rhs)
t=cp.Variable()
pr=cp.Problem(cp.Maximize(t),cons+[t<=1]+[Qv>>t*np.eye(9) for Qv in Q.values()])
try: pr.solve(solver='CLARABEL')
except Exception as ex: print('err',ex); pr.solve(solver='SCS')
print('polya k',kP,'slack',slack,'blocks',len(Q),pr.status,pr.value)
pr2=cp.Problem(cp.Minimize(0),cons)
try: pr2.solve(solver='CLARABEL')
except Exception as ex: print('err',ex); pr2.solve(solver='SCS')
print('  plain feasibility:',pr2.status)
