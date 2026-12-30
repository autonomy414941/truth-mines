"""The weighted Jacobi formula and midpoint identity on rational quaternions."""
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product,permutations
from itertools import combinations
from math import prod
def zero(x):return (x,0,0,0)
def sub(a,b):return add(a,scale(-1,b))
def axes(t):
    i,j,k=t
    return ((i,j,k),(j,k,i),(k,i,j))
def data(E,t,x):
    def path(i,j,k):return mul(mul(E[x,i],E[flip(x,i),j]),E[flip(flip(x,i),j),k])
    V={i:face(E,x,j,k)for i,j,k in axes(t)}
    Y={i:1-V[i][0]for i in t}
    f={i:scale(-prod(x[j]for j in t),V[i][1:])for i in t}
    A={i:sub(path(j,k,i),path(k,j,i))for i,j,k in axes(t)}
    R={i:sub(path(i,j,k),path(i,k,j))for i,j,k in axes(t)}
    B={i:sub(R[i],A[i])for i in t}
    # W at distance two between the three neighbors of x. Cyclic product.
    tau=zero(1)
    for i,j,k in axes(t):
        y=flip(x,i);z=flip(y,j)
        q=sub(mul(E[y,i],E[x,j]),mul(E[y,j],E[z,i]))
        tau=mul(tau,q)
    need(add(*B.values())==zero(0))
    return f,Y,A,R,B,tau[0]
def check():
    rng=Random(7)
    for d in [5,60]:
        X=list(product([-1,1],repeat=3))
        E={}
        for x in X:
            for i in range(3):
                if x[i]<0:continue
                v=tuple(rng.randint(-3,3)for j in range(3))
                r=sq(v);q=scale(Q(1,d*d+r),(d*d-r,*scale(2*d,v)))
                need(sq(q)==1)
                E[x,i]=q;E[flip(x,i),i]=inv(q)
        Z={x:data(E,(0,1,2),x) for x in X}
        for x,(f,Y,A,R,B,tau)in Z.items():
            for i,j,k in permutations(range(3)):
                d0=dot(f[i],f[j])
                w=Z[flip(x,j)]
                p0=dot(w[0][i],w[0][j])
                tz=Z[flip(x,k)][-1]
                need(dot(A[i],A[j])==tz-Y[i]*Y[j]+d0)
                need(dot(A[i],R[j])==Y[i]*w[1][j]-p0)
    print("hexagon polarizations passed")
def torus(L=(3,2,2,2),seed=393):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    signs=list(product((-1,1),repeat=4))
    def go(x,i,m):return x[:i]+((x[i]+m)%L[i],)+x[i+1:]
    def vertex(c,s):return tuple((x+(1-y)//2)%t for x,y,t in zip(c,s,L))
    def sample():
        v=tuple(rng.randint(-2,2)for j in range(3));k=sq(v)
        d=rng.choice([2,3,5])
        return scale(Q(1,d*d+k),(d*d-k,*scale(2*d,v)))
    U={(x,i):sample()for x in X for i in I}
    phi={x:Q(rng.randint(7,17),11)for x in X}
    E={}
    for c in X:
        E[c]={}
        for s in signs:
            x=vertex(c,s)
            for i in I:
                E[c][s,i]=U[x,i]if s[i]>0 else inv(U[go(x,i,-1),i])
    cost=base=force=force2=old=hook=traceerr=zeroorder=midpoint=raw=realpart=iso=0
    Astar=JA=spin=0
    for c in X:
        eta=phi[c]**-2
        lap=sum(1-phi[go(c,i,t)]/phi[c]for i in I for t in [-1,1])
        for s in signs:
            nei=[go(c,i,-s[i])for i in I]
            r=[phi[x]/phi[c]for x in nei]
            z=[1-v**-2 for v in r]
            star=[]
            vv=0
            for j in I:
                g=[]
                for i in I:
                    if i==j:continue
                    h=scale(s[j],face(E[c],s,i,j)[1:])
                    n=scale(-s[j],face(E[nei[i]],flip(s,i),i,j)[1:])
                    # n is in the current sign orientation
                    g.append((i,h,n,h))
                    vv+=sq(h)/2
                star.append(g)
            iso+=2*eta*lap*vv
            for t in combinations(I,3):
                f,Y,A,R,B,tau=data(E[c],t,s)
                star.append([(i,R[i],A[i],A[i])for i in t])
                for i,j,k in axes(t):
                    a,b=z[i],z[j];y=Y[i]*Y[j]
                    qi=2*(Y[i]*(Y[j]+Y[k])-tau)
                    cost+=eta*(2-a)*qi
                    realpart+=2*eta*(1-r[i])*(Y[i]**2+ (sq(R[i])**2)/4)
                    traceerr+=2*eta*a*b*(tau-y)
                    spin+=eta*((4-a-b)*(2*y-tau)+Q(3,2)*a*b*(y-tau))
                    JA+=eta*(2*dot(f[i],add(f[j],f[k]))-dot(A[i],B[i])-qi)*(1+a)
            for num,grp in enumerate(star):
                gs=[];bs=[];ns=[];lams=[]
                for i,x,y,h in grp:
                    g=sub(x,y);p=r[i];M=scale(Q(1,2),add(x,y))
                    b=scale(z[i],h)
                    gs.append(g);bs.append(b)
                    base+=eta*(sq(g)+dot(b,g))
                    old+=eta*dot(sub(x,scale(p**-2,y)),g)
                    zeroorder+=eta*(2*(1-p)*(sq(x)-sq(y)/p**3))
                    hook+=eta*(-2*dot(b,g)-Q(3,2)*sq(b))
                    t=(p*p-1)*(2*p*p-p+2)/p**3
                    w=(p-1)**2*(p*p+p+1)/p**3
                    d=(p+p**-3)/2
                    res=(p-1)**4*(2*p**4+6*p**3+11*p**2+6*p+2)/(3*p**3*(p**4+1))
                    need(res==2*w-t*t/(6*d))
                    v=scale(t/(2*d),M)
                    ns.append(v);lams.append(d)
                    raw+=eta*(d*sq(g)+t*dot(g,M)+2*w*sq(M))
                    midpoint+=eta*(res*sq(M)-d*sq(v)/3)
                    Astar+=eta*sq(b)
                D=add(*gs);T=add(*bs)
                Astar-=eta*sq(T)
                if num<4:
                    force+=eta*(sq(D)+dot(T,D))
                    force2+=eta*Q(2,3)*sq(D)
                else:need(sq(D)==0)
                P=scale(Q(1,3),add(D,scale(Q(3,2),T)))
                hook+=eta*sum(sq(sub(add(g,scale(Q(3,2),b)),P))for g,b in zip(gs,bs))
                K=add(D,*ns)
                S=sum(1/d for d in lams)
                midpoint+=eta*sq(K)/S
                for g,v,d in zip(gs,ns,lams):
                    midpoint+=eta*d*sq(sub(add(g,v),scale(1/(d*S),K)))
    need(JA==0 and base==cost+force==old)
    need(Astar==-traceerr and spin==cost-Q(3,4)*traceerr and hook==spin+force2)
    need(zeroorder==iso+realpart and raw==midpoint==base-zeroorder)
    print("off-shell certificate",L,seed,"nonzero force",force2>0,"all passed")
if __name__=='__main__':
    check()
    torus()
