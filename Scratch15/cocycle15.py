"""Finite partial-permutation countertests for local-to-global-residues.md. Standard Python."""
from itertools import combinations, permutations
from fractions import Fraction
from math import comb
from functools import lru_cache

def compositions(total, m):
    if m == 1:
        yield (total,)
        return
    for k in range(total + 1):
        for tail in compositions(total-k, m-1):
            yield (k,) + tail

@lru_cache(None)
def binary(n, z):
    return [''.join('0' if i in S else '1' for i in range(n))
            for S in combinations(range(n), z)]

def states(M, N, Z):
    for lengths in compositions(N, M):
        for word in binary(N, Z):
            cuts = [sum(lengths[:i]) for i in range(M+1)]
            yield tuple(word[cuts[i]:cuts[i+1]] for i in range(M))

def move(w, i, j):
    if w is None or not w[j].startswith('0'):
        return None
    v = list(w)
    v[j] = v[j][1:]
    v[i] = '0' + v[i]
    return tuple(v)

def fact(n, a):
    answer = 1
    for k in range(a):
        answer *= n-k
    return answer

def predicted(M,N,Z,r):
    return Fraction(fact(Z,r),fact(N+M-1,r))

def coev(w, i, j, t):
    a, b = len(w[j]), w[j].count('0')
    if not b or a > b*t:
        return None
    v = list(w)
    u = binary(a-1, b-1)
    ell, k = divmod(binary(a,b).index(w[j]), len(u))
    assert 0 <= ell < t
    v[j] = u[k]
    v[i] = '0' + v[i]
    return tuple(v), ell

def ev(w, i, j, ell, t):
    if not w[i].startswith('0'):
        return None
    a, b = len(w[j])+1, w[j].count('0')+1
    if a > b*t:
        return None
    u = binary(a-1, b-1)
    k = ell*len(u) + u.index(w[j])
    source = binary(a,b)
    if k >= len(source):
        return None
    v = list(w)
    v[i] = v[i][1:]
    v[j] = source[k]
    return tuple(v)

def test(M, N, Z, t):
    assert M >= 4 and t*Z>N
    A = list(states(M,N,Z))
    assert len(set(A)) == len(A) == comb(N+M-1, M-1)*comb(N,Z)
    for r in range(M+1):
        nr = sum(all(w[i].startswith('0') for i in range(r)) for w in A)
        assert Fraction(nr, len(A)) == predicted(M,N,Z,r)
    pairs = 0
    for w in A:
        for i,j,k in permutations(range(M),3):
            assert move(move(w,j,k), i,j) == move(w,i,k)
            a = move(w, k, i)
            assert move(a,i,k)==move(w,i,i)
            # Move i out, j to i, and the auxiliary position back to j.
            swap = move(move(a,i,j),j,k)
            assert swap == move(move(w,j,j),i,i)
            pairs += 1
        for i,j,k,l in permutations(range(M),4):
            assert move(move(w,i,j), k,l) == move(move(w,k,l), i,j)
        y = coev(w,0,1,t)
        if y:
            assert ev(y[0],0,1,y[1],t) == w
        for ell in range(t):
            u = ev(w,0,1,ell,t)
            if u:
                assert coev(u,0,1,t)==(w,ell)
    print('M,N,Z',M,N,Z,'states',len(A),'ordered triples',pairs)

if __name__ == '__main__':
    test(4,7,3,4)
    test(4,8,4,3)
    test(5,6,2,4)
    # For a non-rational target use a truncated approximation.
    M,N,Z = 12, 100000000, 41421356
    r = Fraction(Z,N)
    for j in range(1, M+1):
        assert abs(predicted(M,N,Z,j)-r**j) <= Fraction(j*(j+M),N)
    print('examples at large N',*[float(predicted(M,N,Z,j)) for j in (1,2,3)])
