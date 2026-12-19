import numpy as np, itertools
from math import comb
def words_avg(A,B,n,m):
    tot=0; cnt=0
    for pos in itertools.combinations(range(n+m),m):
        M=np.eye(A.shape[0],dtype=complex)
        for k in range(n+m): M=M@(B if k in pos else A)
        tot+=np.trace(M); cnt+=1
    return (tot/cnt).real
if __name__=='__main__':
  C=np.array([[1,-1],[-1,1.]])
  for x in [0.5,0.3,0.1,0.03,0.01]:
      A=np.zeros((3,3)); A[0,0]=1; A[1:,1:]=x*C
      B=np.zeros((3,3)); B[:2,:2]=x*C; B[2,2]=1
      up=np.trace(np.linalg.matrix_power(A,5)@np.linalg.matrix_power(B,5)).real
      av=words_avg(A,B,5,5)
      print(x,'trA5B5',up,'avg',av,'upper-avg',up-av, 'rel',(up-av)/max(abs(av),1e-300))
