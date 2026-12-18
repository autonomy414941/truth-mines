# independent brute-force check of the lattice-lift conditions on all subsets of {0,1}^N (N<=4)
import itertools, sys
from lat import violated
N=int(sys.argv[1])
pts=list(itertools.product(range(2),repeat=N))
found=0
for mask in range(1,1<<len(pts)):
    if bin(mask).count('1')%2: continue
    T=[p for i,p in enumerate(pts) if mask>>i&1]
    v,n=violated(T,maxret=1)
    if n==0: found+=1; print('FOUND',T); break
print('N',N,'found',found)
