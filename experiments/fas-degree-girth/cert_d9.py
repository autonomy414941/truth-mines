import os
import sys, itertools, numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lp_p3 import cycles, parse
A=parse("0>5 0>7 1>0 1>7 2>1 2>3 4>2 4>8 5>2 5>6 6>1 6>4 7>4 7>3 8>0 8>5 3>6 3>8")
n=9; m=len(A); C=cycles(n,A)
print("cycles:",len(C), "by length:", {L:sum(1 for c in C if len(c)==L) for L in sorted(set(map(len,C)))})
M=np.zeros((m,len(C)))
for j,c in enumerate(C):
    for a in c: M[a,j]=1
# integer double cover: find 9 cycles covering each arc exactly twice -> use ILP-ish: LP with equality and objective
r=linprog(-np.ones(len(C)),A_ub=M,b_ub=np.ones(m),bounds=(0,None),method='highs')
print("fractional cycle packing:", -r.fun)
supp=[j for j in range(len(C)) if r.x[j]>1e-9]
print("weights:", sorted(set(round(r.x[j],6) for j in supp)))
def vseq(c):
    # arc index list in cycle order -> vertex list
    return [A[i][0] for i in c]
load=[0]*m
for j in supp:
    for a in C[j]: load[a]+=1
print("loads:", load)
for j in supp: print(vseq(C[j]))
# automorphisms
out={u:set() for u in range(n)}
for u,v in A: out[u].add(v)
S=set(A); cnt=0
for p in itertools.permutations(range(n)):
    if all((p[u],p[v]) in S for u,v in A): cnt+=1
print("automorphism group order:", cnt)
