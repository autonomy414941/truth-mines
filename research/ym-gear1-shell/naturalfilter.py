"""Local gauge-invariant chiral obstruction. Integer arithmetic throughout.
Run python3 -B -O naturalfilter.py. No external dependencies.
"""
from itertools import combinations,product
I=range(4)
planes=list(combinations(I,2))
o=(0,)*4
def need(b):
    if not b:raise ArithmeticError
def step(x,i,s=1):
    return tuple(y+s*(i==j) for j,y in enumerate(x))
def make_basis():
    # Evaluators on twice the input y. Basis uses 8 trace-free spatial slopes
    # followed by 3 constants. F is kept doubled.
    H=[[[0]*3 for j in range(5)] for l in range(11)]
    for t,(j,k) in enumerate(list(product(range(3),repeat=2))[:-1]):
        H[t][1+j][k]=1
        if j==k:H[t][3][2]=-1
        for a,b,c in [(0,1,2),(1,2,0),(2,0,1)]:
            H[t][0][a]=H[t][b+1][c]-H[t][c+1][b]
    for a in range(3):H[8+a][4][a]=1
    return H
H=make_basis()
def f(t,y,i,j):
    if i==j:return 0
    if j<i:return -f(t,y,j,i)
    k=planes.index((i,j))
    a=k if k<3 else 5-k
    q=sum(y[l]*H[t][l][a] for l in I)+2*H[t][4][a]
    return -q if k==4 else q
def g(t,k,i,j):return f(t,step(o,k),i,j)-f(t,o,i,j)
def field(t,a,b,r):
    return f(t,step(step(tuple(2*y for y in r),a),b),a,b)
def cr(p,q):return p[0]*q[1]-p[1]*q[0]
def source(t,u,a,b,r):
    # Four times the coefficient of the untransported Poisson source.
    y=tuple(2*v for v in r)
    W=0
    for i in set(I)-{a,b}:
        for s in (-1,1):
            def near(j,k,v,w):
                z=step(step(y,j,v),k,w)
                return tuple(v*w*f(l,z,j,k) for l in (t,u))
            def far(h,j,k,q,v,w):
                z=step(step(step(y,h,2*q),j,v),k,w)
                return tuple(v*w*f(l,z,j,k) for l in (t,u))
            p=near(a,b,1,1);q=near(b,i,1,s);h=near(i,a,s,1)
            P=far(i,a,b,s,1,1);Q=far(a,b,i,1,1,s);J=far(b,i,a,1,s,1)
            for k in (0,1):need(p[k]+q[k]+h[k]==P[k]+Q[k]+J[k])
            # cyclic order i,a,b, signed normal i. The two s factors cancel.
            W-=cr(J,p)+cr(p,q)+cr(q,J)+cr(Q,h)+cr(P,Q)+cr(h,P)
    return W
def cur(t,u,a,b,y,i):
    # Twice the i current at y/2 to integrate along the path.
    return sum(cr([f(l,y,k,i) for l in (t,u)],[g(l,k,a,b) for l in (t,u)]) for k in I)
def straight(t,u,a,b,r):
    # Straight line integral of affine current = endpoint times midpoint.
    return source(t,u,a,b,r)-8*sum(r[i]*cur(t,u,a,b,r,i) for i in I)
# A single constant self-dual field, 01=23=1.
R=[[0,0,0,0,0,1,0,2],[0,0,3,0,0,0,0,0],[0,-3,0,0,0,0,0,0],
   [0,0,-1,0,0,0,1,0],[0,0,0,0,0,3,0,3],[1,0,0,0,-2,0,0,0],
   [0,1,0,-1,0,0,0,0],[-1,0,0,0,-1,0,0,0]]
def act(v):return [sum(a*b for a,b in zip(v,w)) for w in zip(*R)]
D=[(0,1,-1),(0,3,-3),(1,4,-3),(3,4,-1),(6,7,1)]
def combine(phi):return sum(c*phi(i,j) for i,j,c in D)
def check():
    for t in range(11):
        for j in I:need(sum(g(t,k,k,j) for k in I)==0)
    pts=[o]+[step(o,i) for i in I]+[step(step(o,i),j) for i in I for j in range(i,4)]
    for t in range(8):
        v=[int(i==t)for i in range(8)]
        x=act(act(v));y=act(act(x))
        need(all(y[i]+10*x[i]+9*v[i]==0 for i in range(8)))
        for a,b in planes:
            for r in pts[:5]:
                need(straight(t,8,a,b,r)==8*sum(c*field(l,a,b,r) for l,c in enumerate(R[t])))
    # All pairs of constant self-dual inputs give self-dual outputs.
    for t,u in combinations(range(8,11),2):
        W=[source(t,u,a,b,o)for a,b in planes]
        need(all(W[i]==(-1)**i*W[5-i] for i in range(3)))
    print('Maxwell, constants, mixed source and spectral polynomial passed')
    # In the combination D, the affine current is a gradient; all paths agree.
    for a,b in planes:
        for i,j in product(I,repeat=2):
            need(combine(lambda t,u:cur(t,u,a,b,step(o,i),j)-cur(t,u,a,b,step(o,j),i))==0)
        for c,h in planes:
            def trace(t,u):
                return sum(cr([g(l,k,a,b)for l in (t,u)],[g(l,k,c,h)for l in (t,u)])for k in I)
            need(combine(trace)==0)
        val=[]
        for r in pts:
            val.append(combine(lambda t,u:straight(t,u,a,b,r)))
        need(set(val)=={24*((a==0 and b==3)-(a==1 and b==2))})
        print((a,b),'4 times combined output',val[0])
    print('current, trace, constant anti-self-dual output passed')
if __name__=='__main__':check()
