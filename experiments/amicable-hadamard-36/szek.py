import itertools, numpy as np, sys
def pafv(a):
    l=len(a); return tuple(int(np.dot(a,np.roll(a,-s))) for s in range(1,(l-1)//2+1))
for l in map(int,sys.argv[1:]):
    m=(l-1)//2; A={}
    for bits in itertools.product([1,-1],repeat=m):
        a=np.zeros(l,int); a[0]=1
        for i in range(1,m+1): a[i]=bits[i-1]; a[l-i]=-bits[i-1]
        A.setdefault(pafv(a),[]).append(a)
    cnt=0; ex=None
    for bits in itertools.product([1,-1],repeat=m+1):
        b=np.zeros(l,int); b[0]=bits[0]
        for i in range(1,m+1): b[i]=bits[i]; b[l-i]=bits[i]
        key=tuple(-2-x for x in pafv(b))
        if key in A: cnt+=len(A[key]); ex=(A[key][0],b)
    print("l",l,"Szekeres pairs (skew-type a, symmetric b, PAF sum -2):",cnt, ex if ex is None else (list(ex[0]),list(ex[1])),flush=True)
