"""Exact finite checks for the terminal-tile comparison. Python standard library."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod

def transpose(m):
    return list(map(list,zip(*m)))

def multiply(a,b):
    nb = len(b[0])
    c = [[0]*nb for _ in a]
    rows = [[(j,y) for j,y in enumerate(row) if y] for row in b]
    for i,row in enumerate(a):
        for k,x in enumerate(row):
            if x:
                for j,y in rows[k]:
                    c[i][j] += x*y
    return c

def subtract(a,b):
    return [[x-y for x,y in zip(j,k)] for j,k in zip(a,b)]

def pivotcols(a):
    m = [list(r) for r in a]
    k=0
    for j in range(len(m[0])):
        if k==len(m):
            break
        i = next((i for i in range(k,len(m)) if m[i][j]), None)
        if i is None:
            continue
        yield j
        m[k],m[i] = m[i],m[k]
        r = [F(x,m[k][j]) for x in m[k]]
        for i in range(k+1,len(m)):
            if m[i][j]:
                m[i] = [x-m[i][j]*y for x,y in zip(m[i],r)]
        k += 1

def invdet(a):
    n = len(a)
    m=[row+[int(i==j) for j in range(n)] for i,row in enumerate(a)]
    determinant = 1
    for j in range(n):
        d=m[j][j]
        assert d>0
        determinant *= d
        m[j]=[F(x,d) for x in m[j]]
        for i in range(n):
            if i!=j and m[i][j]:
                m[i]=[x-m[i][j]*y for x,y in zip(m[i],m[j])]
    return [r[n:] for r in m],determinant

def proj(a):
    cols=list(pivotcols(a))
    v=[[row[j] for j in cols] for row in a]
    t=transpose(v)
    b,_=invdet(multiply(t,v))
    p=multiply(v,multiply(b,t))
    assert p==transpose(p) and multiply(p,a)==a
    assert sum(row[i] for i,row in enumerate(p))==len(cols)
    return p,len(cols)

def shift(x,i,q):
    return x[:i]+((x[i]+1)%q,)+x[i+1:]

def matrices(q,dim):
    sites=list(product(range(q),repeat=dim))
    edges=list(product(sites,range(dim)))
    faces=list(product(sites,combinations(range(dim),2)))
    ids={e:i for i,e in enumerate(edges)}
    cut = {i for i,(x,j) in enumerate(edges) if x[j]==q-1}
    tree=set()
    for x in sites[1:]:
        j=max(i for i in range(dim) if x[i])
        tree.add(ids[x[:j]+(x[j]-1,)+x[j+1:], j])
    assert not tree&cut and len(tree)==q**dim-1
    torus, opened = [],[]
    for x,(i,j) in faces:
        r=[0]*len(edges)
        r[ids[x,i]]=r[ids[shift(x,i,q),j]]=1
        r[ids[x,j]]=r[ids[shift(x,j,q),i]]=-1
        torus.append(r)
        opened.append(r if x[i]!=q-1 and x[j]!=q-1 else [0]*len(edges))
    free=[k for k in range(len(edges)) if k not in tree|cut]
    gauge=[[r[k] for k in free] for r in opened]
    return torus,opened,gauge

def check(q,dim):
    a,b,h=matrices(q,dim)
    pt,rt=proj(a)
    po,ro=proj(b)
    pg,rg=proj(h)
    assert pg==po and rg==ro==len(h[0])
    assert rt==(dim-1)*(q**dim-1)
    assert ro==dim*(q-1)*q**(dim-1)-q**dim+1
    nrows=sum(x!=y for x,y in zip(a,b))
    assert nrows<=dim*(dim-1)*q**(dim-1)
    diff=subtract(pt,po)
    rk=len(list(pivotcols(diff)))
    assert rk<=2*len(list(pivotcols(subtract(a,b))))<=2*nrows
    # The fixed-orientation and shift sign tests use a partial permutation.
    for offset in (0,1,len(diff)//2):
        assert sum(abs(row[(i+offset)%len(diff)]) for i,row in enumerate(diff))<=rk
    # Bound the inverse in tree gauge through the diagonal trace.
    gram=multiply(transpose(h),h)
    inv,d0=invdet(gram)
    tr=sum(row[i] for i,row in enumerate(inv))
    assert tr<=len(inv)*(dim*q)**4
    # Boundary precision, once rank-one, then several boundary coordinates.
    rank=min(5,len(gram))
    extra=[r[:] for r in gram]
    for i in range(rank):
        extra[i][i]+=7
    _,d1=invdet(extra)
    assert d0<=d1<=d0*(1+7*tr)**rank
    print("tile",q,dim,"exact ranks",rt,ro,"projection difference",rk)

def failures():
    for n in (8,32,128,512):
        # Thickening a single configuration on independent bits by exp(C V).
        # An exponentially unlikely macroscopic deviation now has mass >1/2.
        ordinary = F(1,2**n)
        tilted = ordinary*2**n/(1-ordinary+ordinary*2**n)
        assert ordinary<=F(1,256) and tilted>F(1,2)
        # Likewise the all-good event need not have high global mass.
        assert F(9,10)**(n*20) < F(1,10**6)
        # A factor of 2 per tile costs only log(2)/q^4 per site.
        assert F(n,n*8**4)==F(1,4096)

if __name__=="__main__":
    for q,d in ((3,2),(4,2),(2,3),(2,4)):
        check(q,d)
    failures()
    print("OK: gauge, rank, covariance, boundary cost, exponential-tilt counterexample")
