"""Small integer matrices for the stationary patch extension theorem.
python-flint.  No field sampling or floating point.
"""
from itertools import combinations, product
from functools import lru_cache
from math import comb
from flint import fmpz_mat, nmod_mat

I = tuple(range(4))
planes = list(combinations(I, 2))
def level(x):
    return sum(max(0, -a, a-1) for a in x)
def move(x, i, t=1):
    return x[:i]+(x[i]+t,)+x[i+1:]
def complex_at(n):
    if n < 0:
        return [], [], []
    V = [x for x in product(range(-n, n+2), repeat=4) if level(x) <= n]
    E = [(x, i) for x in V for i in I if level(move(x, i)) <= n]
    P = [(x, i, j) for x in V for i, j in planes
         if max(level(move(x, i)), level(move(x, j)),
                level(move(move(x, i), j))) <= n]
    return V, E, P
def bit(x, i, j):
    return [(x,i,1), (move(x,i),j,1), (move(x,j),i,-1), (x,j,-1)]
def lap(y, f):
    return sum(2*f(y)-f(move(y,i))-f(move(y,i,-1)) for i in range(len(y)))
def harmonic(alpha, mode):
    # Data P,P and 0,P on the two layers.
    @lru_cache(None)
    def H(x):
        t = x[0]
        if t in (0,1):
            v = 1 if mode==0 else t
            for i in range(3):
                v *= x[i+1]**alpha[i]
            return v
        s = t-1 if t>1 else t+1
        return 2*H((s,)+x[1:])-H((2*s-t,)+x[1:])+lap(
            x[1:], lambda y: H((s,)+y))
    return H
def codiff(E, H, i, j):
    return [(H(x)-H(move(x,j,-1)) if k==i else
             H(move(x,i,-1))-H(x) if k==j else 0) for x,k in E]
def curvature(E, P):
    idx = {e:k for k,e in enumerate(E)}
    loc = [[(idx[x,i],s) for x,i,s in bit(*p)] for p in P]
    return lambda a: [sum(s*a[k] for k,s in row) for row in loc]
def core_forces(n, E, P):
    _, F, _ = complex_at(n-1)
    loc = {z:k for k,z in enumerate(F)}
    A = [[0]*len(P) for _ in F]
    for k,p in enumerate(P):
        for x,i,s in bit(*p):
            if (x,i) in loc:
                A[loc[x,i]][k]=s
    return A
def generators(n,V,E,P):
    d = curvature(E,P)
    for deg in range(2,2*n+5):
        for m in (0,1):
            s = deg-m
            for u in range(s+1):
                for v in range(s-u+1):
                    H = harmonic((u,v,s-u-v),m)
                    for i,j in planes:
                        yield deg,d(codiff(E,H,i,j))
                    H.cache_clear()
def critical(n,P):
    q = 2*n+1
    def coeff(x,i,j):
        if (i,j)!=(2,3) or x[2:]!=(0,0) or x[1] not in (0,1):
            return 0
        k = x[0]+n
        return (-1)**(q-k+1-x[1])*comb(q,k)
    v = [coeff(*p) for p in P]
    z = [x[0]**q*x[1] if (i,j)==(2,3) else 0 for x,i,j in P]
    from math import factorial
    assert sum(a*b for a,b in zip(v,z))==factorial(q)
    return v
def audit(n):
    V,E,P = complex_at(n)
    b = len(V)-1
    r = len(complex_at(n-1)[1])-len(complex_at(n-2)[0])
    target = len(E)-b-r
    A = core_forces(n,E,P)
    if A:
        assert fmpz_mat(A).rank()==r
    v = critical(n,P)
    cols = []
    ranks = []
    for k,f in generators(n,V,E,P):
        if k<2*n+4:
            assert sum(a*b for a,b in zip(f,v))==0
        if cols and k!=deg:
            ranks.append(nmod_mat(cols,65537).rank())
        cols.append(f)
        deg=k
    M = fmpz_mat(cols)
    if A:
        assert (M*fmpz_mat(A).transpose()).is_zero()
    ranks.append(nmod_mat(cols,65537).rank())
    assert ranks[-1]==target and ranks[-2]<target
    if n<=1:
        assert fmpz_mat(cols).rank()==target
    print(n, (len(V),len(E),len(P)), 'gauge', b, 'core', r,
          'ranks through degree',deg, ranks, flush=True)
if __name__=='__main__':
    for n in range(3):
        audit(n)
