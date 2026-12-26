"""All computations use unbounded integers from Python via dtype object."""
from itertools import product
import numpy as np
u=np.array([2,-1,1,4],dtype=object)
v=np.array([1,0,2,-1],dtype=object)
eye=np.eye(4,dtype=object)
M=((u@u)*eye-2*np.outer(u,u))@((v@v)*eye-2*np.outer(v,v))
assert not np.any(M % 4)
M=M//4
assert np.array_equal(M.T@M,33**2*eye)
print(M)
J=M[:,:2]
P=np.array([[[1,0],[0,1]], [[0,1],[1,0]], [[1,0],[0,-1]],[[0,-1],[1,0]]],dtype=object)
for x,y in product(range(4), repeat=2):
    if x==0 and y==0: continue
    Q=J.T@np.kron(P[x],P[y])@J
    D=(32*33)**2*np.eye(2,dtype=object)-Q.T@Q
    a,b,c,d=D.flat
    assert a>=0 and d>=0 and a*d>=b*c
    print(x,y,a,d,a*d-b*c)
