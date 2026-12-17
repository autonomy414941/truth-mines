"""Check the integer-affine Hall reduction for identity-wired odd ladders."""

import sys
from itertools import product

Z = (0, 0, 0)
ONE = (1, 0, 0)
def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def neg(x):
    return tuple(-a for a in x)
def sub(x,y):
    return add(x,neg(y))
def at(f,x,y):
    return f[0]+x*f[1]+y*f[2]
def sign(f):
    if min(f)<0<max(f):
        raise ValueError(("unstable affine comparison", f))
    return int(max(f)>0)-int(min(f)<0)
def pick(a,b,high):
    return a if sign(sub(a,b))*(2*high-1)>=0 else b

def region(mapper, phase, active):
    def build(x,y):
        r,d,c = mapper(x,y)
        m=r+d//2
        u=min(r,2*d)
        windows=[]
        for offsets,w in [([r],2*r-u),([r+d],2*r-u),([r,r+c,r+d],2*u)]:
            a=[0,*offsets,2*m]
            for lo,hi in zip(a,a[1:]):
                for j in range(2):
                    l=(j+lo-phase+1)//2
                    length=(j+hi-phase+1)//2-l
                    for lap in [-1,0,1]:
                        windows.append((l+lap*m,l+lap*m+(r-1)//2-j,length,w))
        return [(m,8*r,0,0),*windows]
    samples=[build(0,0),build(int(active[0]),0),build(0,int(active[1]))]
    affine=lambda a,b,c:(a,b-a,c-a)
    vals=[list(map(lambda v:affine(*v),zip(*row))) for row in zip(*samples)]
    (m,demand,_,_),*win=vals
    if any((size[0]==0 and size!=Z) or min(size)<0 for _,_,size,_ in win):
        raise ValueError("unstable event existence")
    win=[t for t in win if t[2]!=Z]
    A={Z,sub(m,ONE)}; B=set(); C={ONE,sub(m,ONE)}
    for l,u,n,w in win:
        A|={l,add(u,ONE)}; B|={sub(add(l,n),ONE),add(u,n)}
        C.add(sub(n,ONE))
    points=set(product(A,B))|{(a,add(a,c)) for a,c in product(A,C)}|{(sub(b,c),b) for b,c in product(B,C)}
    count=0
    for x,y in points:
        h=sub(y,x)
        bounds=[x,sub(sub(m,ONE),x),sub(h,ONE),sub(sub(m,ONE),h)]
        for f in bounds: sign(f)
        if any(f[0]<0 for f in bounds):
            continue
        iok=not any(f[1]<0 for f in bounds)
        jok=not any(f[2]<0 for f in bounds)
        restrict=lambda f:(f[0],f[1] if iok else 0,f[2] if jok else 0)
        x,y,h=map(restrict,(x,y,h))
        terms=[]
        for l,u,n,w in win:
            l,u,n,w=map(restrict,(l,u,n,w))
            count_aff=sub(add(pick(add(u,ONE),add(sub(y,n),ONE),False),Z),pick(l,x,True))
            if sign(count_aff)>0:
                terms.append((count_aff,w))
        def gain(i,j):
            return sum(at(a,i,j)*at(b,i,j) for a,b in terms)-at(h,i,j)*at(demand,i,j)
        f,g,h2,j,k,l=(gain(i,j) for i,j in [(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)])
        delta=[f]
        if active[0] and iok: delta.extend([g-f,h2-2*g+f])
        if active[1] and jok: delta.extend([j-f,k-2*j+f])
        if all(active) and iok and jok: delta.append(l-g-j+f)
        if max(delta)>0:
            raise ValueError(("positive Newton coefficient",delta))
        count+=1
    return count

def narrow_cells():
    for i in [0,1]:
        yield (lambda x,y,i=i:(5+2*i,2,1)),(False,False)
    yield (lambda x,y:(9+2*x,2,1)),(True,False)
    yield (lambda x,y:(9+2*x,4,1)),(True,False)
    yield (lambda x,y:(4*(y+3)+2*x+1,2*(y+3),1)),(True,True)

def middle_cells(ea,eb):
    def make(a,b):
        a,b=2*a+ea,2*b+eb
        l=a+1+b
        return 2*l+1+2*a,2*l,l-(1-l%2)
    def convert(f):
        return lambda x,y:make(*f(x,y))
    yield convert(lambda x,y:(5+x+y,2+y)),(True,True)
    yield convert(lambda x,y:(2+x,5+x+y)),(True,True)
    for d in range(-2,3):
        yield convert(lambda x,y,d=d:(2+x+max(d,0),2+x+max(-d,0))),(True,False)
    for v in [0,1]:
        yield convert(lambda x,y,v=v:(v,6+y)),(False,True)
        yield convert(lambda x,y,v=v:(6+x,v)),(True,False)
    for i,j in product(range(6),repeat=2):
        if min(i,j)<2:
            yield convert(lambda x,y,i=i,j=j:(i,j)),(False,False)

from fractions import Fraction as F
from collections import deque

def maxflow(events,m,demand):
    n=2+len(events)+m
    sink=n-1
    cap=[{} for _ in range(n)]
    def ins(a,b,w):
        cap[a][b]=w
        cap[b][a]=0
    for i,(support,weight) in enumerate(events,1):
        ins(0,i,weight)
        for x in support: ins(i,1+len(events)+x,m*demand)
    for x in range(m): ins(1+len(events)+x,sink,demand)
    total=0
    while True:
        prev={0:None}
        todo=deque([0])
        while todo and sink not in prev:
            i=todo.popleft()
            for j,w in cap[i].items():
                if w>0 and j not in prev:
                    prev[j]=i
                    todo.append(j)
        if sink not in prev:
            return total
        a=sink; path=[]
        while a:
            b=prev[a]; path.append((b,a)); a=b
        w=min(cap[a][b] for a,b in path)
        for a,b in path:
            cap[a][b]-=w; cap[b][a]+=w
        total+=w

def base_events(r,s,b,p):
    u=min(r,2*(s-r)); d=r+s
    out=[]
    for a,w in [([0,r,d],2*r-u),([0,s,d],2*r-u),([0,r,b,s,d],2*u)]:
        for j in range(r):
            for x,y in zip(a,a[1:]):
                points=[((z+j)%d)//2 for z in range(x,y) if (z+j)%2==p]
                if points: out.append((points,w))
    return out

def repair(r,s,bs,pairs,expected,corrupt=False):
    m=(r+s)//2
    scale=4*len(bs)
    u=min(r,2*(s-r)); theta=F(u,2*r)
    caps=[F(4,r)]*s
    for b in bs:
        for P,w in [([r],(1-theta)/2),([s],(1-theta)/2),([r,b,s],theta)]:
            for j in range(r):
                for x in P:
                    caps[x+j-r]-=2*w/r/len(bs)
    for x in pairs:
        caps[x]-=F(1,len(pairs))
        caps[x+1]-=F(1,len(pairs))
    if min(caps)<0:
        raise ValueError(("thick load over budget", r,s,caps))
    target=8*r*m*scale
    if target != expected:
        raise ValueError("wrong repair scale")
    for p in range(2):
        ev=[(a,w*4) for b in bs for a,w in base_events(r,s,b,p)]
        if maxflow(ev,m,8*r*scale)>=target:
            raise ValueError("unrepaired negative testcase should fail")
        gain=F(2*r*r*scale,len(pairs))
        if gain.denominator!=1:
            raise ValueError("noninteger scale")
        if not corrupt:
            ev.extend(([(x+r)//2],gain.numerator) for x in pairs if (x+r)%2==p)
        if maxflow(ev,m,8*r*scale)!=target:
            raise ValueError("small positive testcase failed")

if __name__ == "__main__":
    if sys.argv[1:] == ["--negative"]:
        repair(3,5,[4],[0,3],384,corrupt=True)
        sys.exit(0)
    if sys.argv[1:]:
        sys.exit("unknown arguments")
    narrow=sum(region(f,phase,active) for f,active in narrow_cells() for phase in range(2))
    middle=sum(region(f,phase,active) for ea,eb in product(range(2),repeat=2)
               for f,active in middle_cells(ea,eb) for phase in range(2))
    if (narrow,middle)!=(584,40834):
        raise ValueError(("wrong region coverage",narrow,middle))
    repair(3,5,[4],[0,3],384)
    repair(5,9,[6,8],[0,2,5,7],2240)
    s=[sum(w for _,w in base_events(7,11,8,p)) for p in range(2)]
    if s!=[532,546]: raise ValueError(("unexpected small surplus",s))
    print("PASS all identity ladder Hall regions and both exact repairs")
