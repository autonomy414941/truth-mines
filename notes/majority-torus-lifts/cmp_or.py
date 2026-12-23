import math, sys, itertools
import numpy as np
from scipy.optimize import linprog
from math import comb

def real_err(k, d):
    # best uniform approx of delta_0 on {0..k} by degree-d poly (symmetric LP), returns E_d
    # variables: coefficients c_0..c_d in binomial basis C(t,j), and E
    A=[]; b=[]
    for t in range(k+1):
        row=[comb(t,j) for j in range(d+1)]
        target = 1.0 if t==0 else 0.0
        A.append(row+[-1.0]); b.append(target)
        A.append([-x for x in row]+[-1.0]); b.append(-target)
    c=[0.0]*(d+1)+[1.0]
    res=linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(None,None)]*(d+1)+[(0,None)], method="highs")
    return res.x[-1]

def parseval(k,d):
    return 2.0**(-k-1)*math.sqrt(sum(comb(k,j) for j in range(d+1,k+1)))

def best_parseval(u,d):
    return max(parseval(k,d) for k in range(d+1,u+1))

if __name__=="__main__":
    print("d  k  trivial   parseval(k)  bestParseval(<=k)  half_real_err")
    for d in range(1,9):
        for k in range(d+1, min(3*d+6, 26)):
            print(d,k, f"{2.0**-(d+2):.6f}", f"{parseval(k,d):.6f}", f"{best_parseval(k,d):.6f}", f"{real_err(k,d)/2:.6f}")
        print()
