from itertools import combinations, permutations
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

E = list(combinations(range(5), 2))
P = {tuple(sorted((i, (i + 1) % 5))) for i in range(5)}
W = sorted({tuple(int(e in {tuple(sorted((g[i], g[j]))) for i,j in P})
                  for e in E) for g in permutations(range(5))})
U = {T: tuple(int(i in T) + int(j in T) - 1 for i,j in E)
     for T in combinations(range(5), 3)}
Wsame = Matrix([p + tuple(1-x for x in p) for p in W])
Wdiff = Matrix([p + q for p in W for q in W])
GS = Matrix([tuple(a-int(j == k) for k,a in enumerate(u))
             + tuple(-int(j == k) for k in range(10))
             for T,u in U.items() for j,(i1,i2) in enumerate(E)
             if i1 in T and i2 in T])
GD = Matrix([u + tuple(-a for a in v) for u in U.values() for v in U.values()])
for M,G,rank in ((Wsame, GS, 6), (Wdiff, GD, 11)):
    if M.rank()!=rank or M*G.T != Matrix.zeros(M.rows, G.rows):
        raise ValueError("model rank or annihilation failed")
    D=smith_normal_form(G,domain=ZZ)
    ds=[abs(D[i,i]) for i in range(min(D.shape)) if D[i,i]]
    if ds != [1]*(20-rank):
        raise ValueError("generation or saturation failed")
    print("matrix rank",rank,"kernel rank",len(ds),"all Smith invariants one")
