import itertools, numpy as np
def circ(a):
    l=len(a); return np.array([[a[(j-i)%l] for j in range(l)] for i in range(l)])
def paf(a,s):
    l=len(a); return sum(a[i]*a[(i+s)%l] for i in range(l))
def search(l):
    m=(l-1)//2
    sols=[]
    for abits in itertools.product([1,-1],repeat=m):
        a=[0]*l; a[0]=1
        for i in range(1,m+1): a[i]=abits[i-1]; a[l-i]=-abits[i-1]
        for bbits in itertools.product([1,-1],repeat=m+1):
            b=[0]*l; b[0]=bbits[0]
            for i in range(1,m+1): b[i]=bbits[i]; b[l-i]=bbits[i]
            if all(paf(a,s)+paf(b,s)==-2 for s in range(1,m+1)):
                sols.append((a,b))
    return sols
def border_try(a,b):
    l=len(a); A=circ(a); B=circ(b); e=np.ones((l,1),int)
    found=[]
    for (eps,al,be,ga,de) in itertools.product([1,-1],repeat=5):
      for core in range(4):
        if core==0: C=np.block([[A,B],[-B.T,A.T]])
        elif core==1: C=np.block([[A,-B],[B.T,A.T]])
        elif core==2: C=np.block([[A,B],[-B.T,A.T]]); 
        else: C=np.block([[A.T,B],[-B.T,A]])
        n=2*l+2
        H=np.zeros((n,n),int)
        H[0,0]=1;H[1,1]=1;H[0,1]=eps;H[1,0]=-eps
        H[0,2:2+l]=al;H[0,2+l:]=be;H[1,2:2+l]=ga;H[1,2+l:]=de
        H[2:,0]=-H[0,2:];H[2:,1]=-H[1,2:]
        H[2:,2:]=C
        if (H@H.T==n*np.eye(n,dtype=int)).all() and ((H+H.T)==2*np.eye(n,dtype=int)).all():
            found.append((eps,al,be,ga,de,core))
    return found
for l in [5,9,13]:
    s=search(l); print(l,len(s))
    if s:
        a,b=s[0]; print(a,b,sum(b)); print(border_try(a,b)[:4])
        for a,b in s:
            if sum(b)==-1: print('rowsum -1 case', border_try(a,b)[:2]); break
