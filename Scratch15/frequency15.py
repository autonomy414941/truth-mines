"""The top additive conductors of the global first-pole calculation."""
from hilb15 import *
from collections import Counter

def frequency(w,p,m):
    q=Q(1,p)
    K=p**m
    X=[(0,1,0),(34,0,1),(0,0,1),(1,0,0),(1,1,0),(0,1,1)]
    if w[2]:X+=[(0,-1,1)]
    for j in range(1,m):
        X.append((0,1,p**j))
        X.append((p**j,1,0))
        X.append((1,p**j,0))
    h=sum(pol(w,v)%p==0 for _,v in projective(3,p,1))
    n=0
    C=Counter()
    for r,y in projective(3,p,m):
        n+=1
        A=cubic(w,p,m,r,y)
        B=[count(p,k,A) for k in range(m+1)]
        for x in X:
            g=sum(a*b for a,b in zip(x,y))
            for j in range(1,m+1):
                if g%(p**(j-1)):break
                c=p-1 if not g%(p**j) else -1
                for k in range(j+1):C[x,j,k]+=B[k]*c
    for x in X:
        for j in range(1,m+1):
            for k in range(j+1):
                actual=Q(C[x,j,k],n*(p-1))*(1-q**3)
                if j==k:
                    e=int(not pol(w,x)%(p**j))
                    b=q*int(not pol(w,x)%(p**(j-1))) if j>1 else q**2*h
                    z=q**j*(e-b)
                else:z=-q**3 if j==1 and k==0 else 0
                assert actual==z,(w,p,x,j,k,actual,z)
    print(p,m,len(X),n,"OK",flush=True)
    return n*len(X)
if __name__=='__main__':
    total=0
    for w,p,m in [((0,0,1,-1,0),2,6),((0,-1,1,-10,-20),2,5),((0,0,0,-34**2,0),3,4),
                  ((0,0,0,-34**2,0),5,3),((0,0,1,-1,0),5,3),((0,0,0,-34**2,0),7,3),
                  ((0,0,0,-34**2,0),11,2)]:
        total+=frequency(w,p,m)
    print(total,'pairs')
