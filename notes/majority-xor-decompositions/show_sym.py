import sys
from sym_search import solve, young
n=int(sys.argv[1]); d=int(sys.argv[2]); D=int(sys.argv[3]); spec=sys.argv[4]
gens = [[(i+1)%n for i in range(n)]] if spec=='cyc' else young([int(t) for t in spec.split('+')])
name,t,b,nv = solve(n,d,D,gens,120)
print(name)
N=1<<n; wt=[bin(x).count('1') for x in range(N)]; h=(n+1)//2
a=[b[x]^(1 if wt[x]>=h else 0) for x in range(N)]
anf=a[:]
for i in range(n):
    for x in range(N):
        if x>>i&1: anf[x]^=anf[x^(1<<i)]
print('a monomials:', [''.join(str(i) for i in range(n) if x>>i&1) for x in range(N) if anf[x]])
print('b ones by weight', [sum(b[x] for x in range(N) if wt[x]==w) for w in range(n+1)])
