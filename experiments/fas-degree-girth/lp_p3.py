import os
import sys, numpy as np
from fractions import Fraction
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
def parse(s): return [tuple(map(int,t.split('>'))) for t in s.split()]
def cycles(n, arcs):
    adj=[[] for _ in range(n)]
    for i,(u,v) in enumerate(arcs): adj[u].append((v,i))
    res=[]
    for s in range(n):
        stack=[(s,[s],[])]
        while stack:
            x,path,ap=stack.pop()
            for (y,i) in adj[x]:
                if y==s: res.append(ap+[i])
                elif y>s and y not in path: stack.append((y,path+[y],ap+[i]))
    return res
if __name__=="__main__":
  for s in ["0>5 0>7 1>0 1>7 2>1 2>3 3>9 4>2 4>8 5>2 5>6 6>1 6>4 7>4 7>9 8>0 8>5 9>6 9>8",
          "0>3 0>9 1>4 1>7 2>5 2>6 3>1 3>8 4>2 4>9 5>0 5>1 6>0 6>8 7>6 8>4 8>5 9>2 9>3"]:
      A=parse(s); n=10; m=len(A); C=cycles(n,A)
      M=np.zeros((m,len(C)))
      for j,c in enumerate(C):
          for a in c: M[a,j]=1
      r=linprog(-np.ones(len(C)),A_ub=M,b_ub=np.ones(m),bounds=(0,None),method='highs')
      print("cycles",len(C),"lengths",sorted(set(map(len,C))),"fractional cycle packing =",-r.fun)
      y=r.x; supp=[(j,y[j]) for j in range(len(C)) if y[j]>1e-9]
      print(" support size",len(supp), [ (len(C[j]),round(v,4)) for j,v in supp])
