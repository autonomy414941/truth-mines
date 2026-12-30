"""Signed half-edge currents in a nonstationary field. Exact quaternions."""
from jacobiedge import data,sub,axes
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product,permutations
from itertools import combinations
def torus(L=(3,2,2,2),seed=393):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    signs=list(product((-1,1),repeat=4))
    def go(x,i,m):return x[:i]+((x[i]+m)%L[i],)+x[i+1:]
    def vertex(c,s):return tuple((x+(1-y)//2)%t for x,y,t in zip(c,s,L))
    def sample():
        v=tuple(rng.randint(-2,2)for j in range(3));k=sq(v)
        d=rng.choice([80,160,320])
        return scale(Q(1,d*d+k),(d*d-k,*scale(2*d,v)))
    U={(x,i):sample()for x in X for i in I}
    E={}
    for c in X:
        E[c]={}
        for s in signs:
            x=vertex(c,s)
            for i in I:
                E[c][s,i]=U[x,i]if s[i]>0 else inv(U[go(x,i,-1),i])
    h2={};flux={}
    for c in X:
        for s in signs:
            z=vertex(c,s),s
            H=0;b=[0]*4;a=[0]*4
            for i,j in permutations(I,2):
                v=face(E[c],s,i,j)
                w=face(E[go(c,i,-s[i])],flip(s,i),i,j)
                om=2/(v[0]+w[0])
                H+=1-v[0]
                b[i]+=s[i]*om*dot(v[1:],add(v[1:],w[1:]))
            for t in combinations(I,3):
                f,Y,A,R,B,tau=data(E[c],t,s)
                for i in t:a[i]+=s[i]*dot(A[i],B[i])
            h2[z]=H
            flux[z]=[((a[i],b[i])if s[i]>0 else(b[i],a[i])) for i in I]
    counts={-1:0,1:0}
    for (x,s),H in h2.items():
        for i in I:
            y=(go(x,i,1) if s[i]>0 else x,flip(s,i))
            need(h2[y]-H==flux[x,s][i][0]+flux[y][i][1])
            counts[s[i]]+=1
    print("fundamental half-edge flux",counts)
if __name__=="__main__":torus()
