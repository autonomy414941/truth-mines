import itertools, numpy as np
def negacirc(a):
    n=len(a); M=np.zeros((n,n),int)
    for i in range(n):
        for j in range(n):
            k=(j-i)%n; s=1 if j>=i else -1
            M[i,j]=s*a[k]
    return M
def npaf(a,s):
    n=len(a); return sum(a[i]*a[i+s] for i in range(n-s)) - sum(a[i]*a[i+s-n] for i in range(n-s,n))
for n in [2,4,6,10]:
    cnt=0; ok=0
    m=n//2
    for abits in itertools.product([1,-1],repeat=m):
        a=[0]*n; a[0]=1
        for i in range(1,m): a[i]=abits[i-1]; a[n-i]=abits[i-1]
        a[m]=abits[m-1]
        for b in itertools.product([1,-1],repeat=n):
            if all(npaf(a,s)+npaf(b,s)==0 for s in range(1,n)):
                cnt+=1
                A=negacirc(a);B=negacirc(list(b))
                H=np.block([[A,B],[-B.T,A.T]])
                N=2*n
                if (H@H.T==N*np.eye(N,dtype=int)).all() and ((H+H.T)==2*np.eye(N,dtype=int)).all(): ok+=1
    print(n,cnt,ok)
