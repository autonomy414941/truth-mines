# brute-force cross-check of cone.py on tiny grids
import itertools, sys
from cegar import odd_constraints
K=[int(x) for x in sys.argv[1].split(',')]; R=int(sys.argv[2])
grid=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1)]
good=0
for mask in range(1,1<<len(grid)):
    P=[p for i,p in enumerate(grid) if mask>>i&1]
    S=list(set((k*x,k*y,k) for (x,y) in P for k in K))
    v,n=odd_constraints(S,maxret=1)
    if n==0: good+=1; print('FOUND',P)
print('K',K,'R',R,'all-even cones:',good)
