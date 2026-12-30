"""Exact quartic bound on the graph of 24 plaquettes in the four-cube."""
from itertools import product,combinations
def need(b):
    if not b:raise ArithmeticError
def maxima():
    V=[dict(zip(p,s))for p in combinations(range(4),2)for s in product((-1,1),repeat=2)]
    def adjacent(a,b):
        return len(a.keys()&b.keys())==1 and len(a.items()&b.items())==1
    V[1],V[4]=V[4],V[1]
    need(adjacent(*V[:2]))
    G=[sum(1<<i for i,y in enumerate(V)if adjacent(x,y))for x in V]
    need(all(m.bit_count()==8 for m in G))
    # Face permutations and coordinate flips act transitively on ordered edges.
    M=[0]*25
    T=bytearray(1<<22)
    M[2]=T[0]=2
    for u in range(1,len(T)):
        p=u&(u-1);i=(u^p).bit_length()+1
        s=u.bit_count()+2
        t=T[p]+2*(((p<<2)|3)&G[i]).bit_count()
        T[u]=t
        if t>M[s]:M[s]=t
    return M
if __name__=="__main__":
    M=maxima();print(M)
    for k,t in enumerate(M):
        need(M[24-k]==192-16*k+t)
        need(3*t*t<=8*k**3)
        if k<24:
            d=M[k+1]-t
            need(d>=0 and not(3*t<2*k*d<3*t+d))
    print("all integer sizes and linear intervals passed")
