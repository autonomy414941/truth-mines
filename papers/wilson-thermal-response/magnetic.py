"""Check the four orbits and the pure-gauge pin variation by integer sums."""
from itertools import product,permutations
from math import factorial
D={
    (0, 0, 0, 0): (2, 0, 0, 0),
    (0, 0, 0, 1): (1, -1, -1, 1),
    (0, 0, 1, 0): (1, -1, 1, -1),
    (0, 0, 1, 1): (0, 0, -2, 0),
    (0, 1, 0, 0): (1, 1, -1, -1),
    (0, 1, 0, 1): (0, 0, 0, 2),
    (0, 1, 1, 0): (0, -2, 0, 0),
    (0, 1, 1, 1): (-1, -1, -1, -1),
    (1, 0, 0, 0): (1, 1, 1, 1),
    (1, 0, 0, 1): (0, -2, 0, 0),
    (1, 0, 1, 0): (0, 0, 0, -2),
    (1, 0, 1, 1): (1, 1, -1, -1),
    (1, 1, 0, 0): (0, 0, -2, 0),
    (1, 1, 0, 1): (-1, 1, -1, 1),
    (1, 1, 1, 0): (1, -1, -1, 1),
    (1, 1, 1, 1): (-2, 0, 0, 0),
}
def add(x,i,k=1):return tuple(q+k*(j==i) for j,q in enumerate(x))
def step(x,i):return tuple(q%2 for q in add(x,i))
def conj(x):return (x[0],)+tuple(-s for s in x[1:])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(x,y):
    a,b,c,d=x; u,v,w,s=y
    return (a*u-b*v-c*w-d*s, a*v+b*u+c*s-d*w,
            a*w+c*u+d*v-b*s, a*s+d*u+b*w-c*v)
def stats(R):
    for j,k in product(range(4),repeat=2):
        assert sum(R[y][j]*R[y][k] for y in D)==16*(j==k)
    J={}
    for y in R:
        for j in range(4):
            w=tuple((-1)**sum(y[:j])*s for s in mul(conj(R[y]),R[step(y,j)]))
            assert w[0]==2 and dot(w,w)==16
            J[y,j]=w[1:]
        assert not any(map(sum,zip(*(J[y,j] for j in range(4)))))
    # At the initial gauge the derivative of a raw word is a signed sum.
    # Velocities are J/4 on positive links starting at coarse sites.
    def d(j,a,p):
        dirs=list(p)+[4+j,4+j]+list(p[::-1])
        signs=[a[u] for u in p]+[1,1]+[-a[u] for u in p[::-1]]
        x=(0,)*4
        for i,s in zip(dirs,signs):
            i%=4
            if s<0:x=add(x,i,-1)
            if all(v%2==0 for v in x):
                yield tuple(v//2 for v in x),i,s
            if s>0:x=add(x,i)
        assert x==add((0,)*4,j,2)
    total=0; count=0
    scale=256*24
    for a,j in product(product((-1,0,1),repeat=4),range(4)):
        axes=[i for i in range(4) if a[i]]
        m=scale//(2**(4+len(axes))*factorial(len(axes)))
        for p in permutations(axes):
            count+=1
            for k,i,s in d(j,a,p):
                for y in R:
                    z=tuple((t+u)%2 for t,u in zip(y,k))
                    total+=s*m*dot(J[y,j],J[z,i])
    assert total*16==3*len(R)*16*scale
    return count,total
if __name__=="__main__":
    T={y:tuple((-1)**sum(y[1:])*v for v in D[step(y,0)]) for y in D}
    for i,j in product(range(4),repeat=2):
        assert sum(T[y][i]*D[y][j] for y in D)==0
    print([stats(q) for a in (D,T) for q in (a,{y:conj(v) for y,v in a.items()})])
