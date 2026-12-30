"""Exact finite checks for the fundamental commutator and RMS force theorem."""
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product,permutations
from itertools import combinations
from math import comb,prod
def minus(a,b):return add(a,scale(-1,b))
def multiply(A,B):
    return [[add(*(mul(x,y)for x,y in zip(row,col)))for col in zip(*B)]for row in A]
def zero(t):return (t,0,0,0)
def scalar(t):return Q(t)
def trace(A):return sum(row[i][0]for i,row in enumerate(A))
def core(E,axes,fixed=None):
    d=len(axes)
    vertices=sorted({x for x,i in E if fixed is None or x[fixed[0]]==fixed[1]})
    rows=[x for x in vertices if prod(x)==1]
    cols=[x for x in vertices if prod(x)==-1]
    def eps(x,i):return prod(x[:i])
    def entry(x,y):
        p=[i for i in axes if x[i]!=y[i]]
        if len(p)!=1:return zero(0)
        i=p[0]
        return scale(eps(x,i),E[x,i])
    A=[[entry(x,y)for y in cols]for x in rows]
    W=multiply(A,[[inv(a)for a in row]for row in zip(*A)])
    for i,row in enumerate(W):
        need(row[i]==zero(d));row[i]=zero(0)
    W2=multiply(W,W);M=multiply(W,A)
    t2=trace(W2);t3=trace(multiply(W2,W))
    K=rad=alt=0
    Y={};delta=Q(0);delta2=Q(0)
    for x in vertices:
        for i,j in combinations(axes,2):
            if x[i]==x[j]==1:
                y=1-face(E,x,i,j)[0]
                delta+=y;delta2+=y*y;Y[x,i,j]=y
    need(t2==4*delta)
    for row,x in zip(M,rows):
        for q,y in zip(row,cols):
            idx=[i for i in axes if x[i]!=y[i]]
            if len(idx)!=1:
                alt+=sq(q);continue
            i=idx[0];p=[face(E,x,i,j)for j in axes if i!=j]
            e=add(*(minus(zero(1),inv(u))for u in p))
            need(q==scale(eps(x,i),mul(e,E[x,i])))
            K+=sq(e[1:]);rad+=e[0]**2
    need(K+rad+alt==d*t2+t3)
    if d==4:return K,rad,t2,t3,delta2,Y
    def U(x,i,j,k):
        return mul(mul(E[x,i],E[flip(x,i),j]),E[flip(flip(x,i),j),k])
    a,b,c=axes
    cyc=[(a,b,c),(b,c,a),(c,a,b)]
    L=[(a,b,c),(b,a,c),(b,c,a),(c,b,a),(c,a,b),(a,c,b)]
    def bracket(x,i,j,k):
        return minus(minus(U(x,i,j,k),U(x,i,k,j)),minus(U(x,j,k,i),U(x,k,j,i)))
    O=Q(0)
    for x in vertices:
        B=[bracket(x,*p)for p in cyc]
        need(add(*B)==zero(0))
        O+=sum(sq(h)for h in B)/8
    w2=Q(0);fs=Q(0);j0=Q(0);far=Q(0)
    for x in rows:
        paths=[U(x,*p)for p in L]
        delta=[minus(z,paths[(i+1)%6])for i,z in enumerate(paths)]
        far+=sq(add(*delta[::2]))
        m=scale(Q(1,6),add(*paths))
        w2+=sum(sq(minus(scale(Q(1,2),add(paths[i],paths[i+3])),m))for i in range(3))/3
        fs+=sum(sq(minus(z,delta[(i+1)%6]))for i,z in enumerate(delta))/2
        j0+=sum(sq(add(delta[i],delta[i+3])) for i in range(3))/4
    need(alt==far and j0==9*w2==O and K+rad==fs==2*t2+t3/2+O)
    return K,rad,t2,t3,O
def cube(seed=0,w=None):
    rng=Random(seed)
    axes=tuple(range(4));V=list(product([1,-1],repeat=4))
    E={}
    for x in V:
        for i in axes:
            if x[i]<0:continue
            d=80 if seed%2 else 5
            a=tuple(rng.randint(-3,3)for j in range(3));n=sq(a)
            z=scale(Q(1,d*d+n),(d*d-n,*scale(2*d,a)))
            if w is not None:
                t={}
                for h in range(3):
                    j,k=(h+1)%3,(h+2)%3
                    f=tuple(int(r==h)for r in range(3))
                    t[h,3]=t[j,k]=f;t[3,h]=t[k,j]=scale(-1,f)
                z=scale(Q(1,w[1]),(w[0],*add(*(scale(x[i]*x[j],t[j,i])for j in axes if i!=j))))
            need(sq(z)==1)
            E[x,i]=z;E[flip(x,i),i]=inv(z)
    K,rad,t2,t3,delta2,Y=core(E,axes)
    data=[core(E,tuple(j for j in axes if j!=i),(i,b))for i in axes for b in (-1,1)]
    A,B,C,D,O=map(sum,zip(*data))
    need(C==2*t2 and D==t3 and A+B==K+rad+2*t2)
    need(K+rad==2*t2+t3/2+O)
    masks={}
    for (x,i,j),y in Y.items():
        a,b=sorted(set(axes)-{i,j})
        masks.setdefault((a,b),{})[x[a],x[b]]=y
    h={};z={};D=Q(0)
    for (a,b),m in masks.items():
        def co(i,j):return sum(v*s**i*t**j for (s,t),v in m.items())/4
        h[a,b]=h[b,a]=co(0,0)
        z[a,b]=co(1,0);z[b,a]=co(0,1);D+=co(1,1)**2
    avg=sum(h.values())/12
    A=sum((v-avg)**2 for v in h.values())*2
    B=sum(v**2 for v in z.values())*4+4*D
    need(delta2==24*avg**2+A+B)
    need(rad-4*delta2<=192*avg**2+4*B)
    if w is not None:
        p=2*(w[0]-1)/(w[1]**2)
        need(t2==192*p**2 and t3==-1536*p**3 and O==0 and A==B==0)
        need(K==384*p**2*(1+p)*(1-3*p))
def constants():
    # 4 P + 4 (1-z) z + z^2 >= (25 sqrt(3)/6) sqrt(P z)
    # Bernstein at z=(1+4x)/5 for large z
    need(64*Q(17,20)>Q(625,12))
    v=[48,-433,1250,-1009,192]  # 48*(1+2z-2z^2)^2-625*z*(1-z)^2
    count=0
    for i in range(20,100):
        q=[sum(v[j]*comb(j,k)*Q(i**(j-k),100**j)for j in range(k,5))for k in range(5)]
        for t in range(5):
            need(sum(Q(comb(t,k),comb(4,k))*q[k]for k in range(t+1))>0)
            count+=1
    need(Q(193,216)**2<Q(4,5)and Q(179,216)<Q(5,6) and Q(165,216)<Q(4,5))
    need((4-Q(7,6))**2>8)
    print("scalar coefficients",count)
    for cap,margin in [('.3195','.553'),('.324','.536'),('.344','.454'),('.36','.381'),
                         ('.40','.167'),('.42','.042'),('.426','.002')]:
        l=Q(cap)
        a=4*l*(3+2*l)/(2-l*l);mix=a*l*Q(5,16)
        price=((4+a)*4*l*l+12*l*mix)/8
        print(cap,price,1-price,flush=True)
        need(mix<1 and 1-price>=Q(margin))
    need(Q('.324')**2*(1-Q('.324')**2/4)>Q('.3195')**2)
if __name__=='__main__':
    constants()
    for k in range(10):cube(k)
    for a in [Q(4),Q(10),Q(20)]:
        cube(w=((a-3/a)/2,(a+3/a)/2))
    print("rational checks passed")
