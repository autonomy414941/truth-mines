"""An interval certificate for a 640-link locally stationary patch. python-flint."""
from shellflux import *
from flint import arb_series as Series,arb_mat as Matrix
ctx.cap=2
R3=R(3).sqrt()
A=(1,0,0);B=(0,1,0);C=(0,0,1);V=(1,1,1);W=(1,-1,1)
modes=[
    ((-1,-1,-1,0),[V]),
    ((-3,-1,-1,0),[A,(0,1,1)]),
    ((-2,-1,-1,-1),[W]),
    ((-5,-1,-1,0),[A,(0,1,1)]),
    ((-3,-3,-1,0),[(1,1,0),C]),
    ((-4,-1,-1,-1),[W]),
    ((-3,-2,-1,-1),[A,B,C]),
    ((-7,-1,-1,0),[A,(0,1,1)]),
    ((-5,-3,-1,0),[A,B,C]),
    ((-3,-3,-3,0),[V]),
    ((-6,-1,-1,-1),[W]),
    ((-5,-2,-1,-1),[A,B,C]),
    ((-4,-3,-1,-1),[A,B,C]),
    ((-3,-3,-2,-1),[A,B,C])]
coords=[R3/(12+R(147).sqrt())]+list(map(R,"""0.15013965436840845 0.06714964579795633 -0.00007248850044677835 0.08742865462276427 0.02175614176109964
0.0873178826171757 0.01961941264374636 -0.10872911217018 -0.0774827405315526 0.0030992422727822437 0.041807641976283554
0.04606616135705961 0.005412401443993975 0.05345791174914491 0.02909462250369384 0.00748383598418379 0.02781731722189883
-0.05078814149341607 -0.0342007892763266 -0.0005715647141120557 0.07981179097456423 -0.03549142672449178 0.02047542201482554
-0.07320563052395934 0.05289859239606221 -0.09892974215239252 -0.03450299149078173""".split()))
var=[1,2,3,4,5,6,7,9,10,11,26]
def axis(v):i,=[j for j in I if v[j]%2==0];return i
def edge(v):
    i=axis(v)
    x=tuple((j+1)//2 for j in v)
    return x,nxt(x,i)
def group():
    for p in permutations(I):
        for s in product([-1,1],repeat=4):
            if s.count(-1)%2!=odd(p):continue
            M=[sc(s[i]*s[3],tuple(int(r.unique_fmpz())for r in T[p[i],p[3]]))for i in range(3)]
            yield p,s,M
def setup():
    orbit={};a=0
    for v,L in modes:
        i=axis(v);tr=0
        for p,s,M in group():
            y=[0]*4
            for j in I:y[p[j]]=s[j]*v[j]
            y=tuple(y)
            if y==v:tr+=s[i]*sum(M[k][k]for k in range(3))
            def act(q):return sc(s[i],add(*(sc(k,w)for k,w in zip(q,M))))
            out=[(a+j,act(q))for j,q in enumerate(L)]
            if y in orbit:assert orbit[y]==out
            orbit[y]=out
        assert orbit[v]==[(a+j,q)for j,q in enumerate(L)]
        assert tr==len(L)*sum(tuple(s[j]*v[j] for j in sorted(I,key=p.index))==v for p,s,M in group())
        a+=len(L)
    assert len(orbit)==1600 and a==len(coords)==28
    return dict((edge(v),[(j,unit(q))for j,q in O])for v,O in orbit.items())
table=setup()
def build(z):
    @lru_cache(None)
    def t(x,y):
        if (x,y)not in table:return sc(-1,t(y,x))
        return add(*(sc(z[j],q)for j,q in table[x,y]))
    @lru_cache(None)
    def U(x,y):
        v=t(x,y);a=sq(v)
        return sc(1/(1+a),(1-a,*sc(2,v)))
    return U,t
def fun(z):
    U,t=build(z)
    eq=[]
    for v,L in modes[:7]:
        if v==modes[5][0]:continue
        i=axis(v);x,y=edge(v)
        P=[]
        for j,h in product(I,[-1,1]):
            if j==i:continue
            a=nxt(x,j,h);b=nxt(y,j,h)
            P.append(mul(mul(U(x,a),U(a,b)),U(b,y)))
        p=add(*P)
        g=sub(sc(p[0]+dot(U(x,y),p),t(x,y)),p[1:])
        eq.extend(dot(q,g)for q in L)
    assert len(eq)==len(var)
    return eq
def jac(z):
    a=[]
    for j in var:
        y=[Series([v,int(j==i)])for i,v in enumerate(z)]
        a.append([p[1]for p in fun(y)])
    return Matrix(a).transpose()
def root():
    n=len(var)
    e=R(1)/(1<<34)
    z=[a+R(0,e)if j in var else a for j,a in enumerate(coords)]
    P=jac(coords).inv()
    r=P*Matrix([[v]for v in fun(coords)])
    T=P*jac(z)
    d=R(0)
    for i in range(n):
        d=d.max(abs(r[i,0])+e*sum(abs(T[i,j]-int(i==j))for j in range(n)))
    print('image radius',d)
    assert d<e/100
    return z
def verify(z):
    U,t=build(z)
    V=set(x for x,y in table)|set(y for x,y in table)
    assert len(V)==560 and all(dist(x)<=3 for x in V)
    assert len(table)==sum(nxt(x,i)in V for x in V for i in I)
    count=n=0
    energy=R(0)
    for (x,y) in table:
        if max(dist(x),dist(y))>2:continue
        count+=1
        i=next(i for i in I if x[i]!=y[i])
        f=[]
        for j,h in product(I,[-1,1]):
            if i==j:continue
            a=nxt(x,j,h);b=nxt(y,j,h)
            f.append(mul(mul(U(x,y),U(y,b)),inv(mul(U(x,a),U(a,b))))[1:])
        assert all(0 in a for a in add(*f))
    for x in V:
        for i,j in pairs:
            y=nxt(x,i);a=nxt(x,j);b=nxt(y,j)
            if not {a,b,y}<=V:continue
            q=mul(mul(U(x,y),U(y,b)),inv(mul(U(x,a),U(a,b))))
            assert q[0]>0 and sq(q[1:])<R('.296')**2
            energy+=1-q[0];n+=1
    print('stationary links, faces, action',count,n,energy)
    assert (count,n)==(640,1680)
    assert R('10.56546')<energy<R('10.56549')<12*R.pi()**2/11
    u,jet,directed=calc({(a,b):U(a,b)for x,y in table for a,b in [(x,y),(y,x)]},"ex")
    cost=sum(u(C)**2 for C in C1)
    z=sum(u(C)**3 for C in C1)/cost
    c=4/R(6).sqrt();G=2*c/((6/R(11)).sqrt()/(1+z*z/24).sqrt()+c*z/6)
    e=R(0);phi=R(0)
    for C in C1:
        for i,j in product(I,[-1,1]):
            D=nxt(C,i,j)
            e+=(u(C).sqrt()-u(D).sqrt())**2
            if D in C1:continue
            h=1/u(C);f=1/u(D)
            J=jet(C)[1][i,j];K=jet(D)[1][i,-j]
            phi+=f*directed(C,i,j)-h*directed(D,i,-j)-3*(f-h)**2*(J/h-K/f)/8
    ratio=(e+phi)/cost
    print('e, flux, R, z, ratio, target',e,phi,cost,z,ratio,G)
    assert G<R('3.65974')<R('3.76627')<ratio<R('3.76631')
if __name__=='__main__':
    verify(root())
