"""Site weight, one-shell Jacobi trace and moving midpoint on exact Wilson fields."""
from jacobiedge import data,sub,axes
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product,permutations
from itertools import combinations
def torus(L=(3,2,2,2),seed=393):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    signs=list(product((-1,1),repeat=4))
    def go(x,i,m):return x[:i]+((x[i]+m)%L[i],)+x[i+1:]
    def vertex(c,s):return tuple((x+(1-y)//2)%t for x,y,t in zip(c,s,L))
    def sample():
        v=tuple(rng.randint(-2,2)for j in range(3));k=sq(v)
        d=rng.choice([201,173,230] if seed==393 else [12,14,17])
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
    corrected=extra=qi=qo=0
    cost=base=force=trace=pp=ss=mid=ang=scalar=unshift=delta=pcorr=0
    for c in X:
        def diff(o,j,k):
            h=flip(o,j)
            return sub(mul(E[c][h,j],E[c][o,k]),mul(E[c][h,k],E[c][flip(h,k),j]))
        cube={(t,s):data(E[c],t,s) for t in combinations(I,3)for s in signs}
        for s in signs:
            v=vertex(c,s);eta=phi[v]**-2
            nei=[go(c,i,-s[i])for i in I]
            r=[phi[go(v,i,s[i])]/phi[v] for i in I]
            z=[1-w**-2 for w in r]
            star=[];sources={};ys={}
            U=0;U2={}
            for j in I:
                g=[]
                for i in I:
                    if i==j:continue
                    a=face(E[c],s,i,j)
                    h=scale(s[j],a[1:])
                    n=scale(-s[j],face(E[nei[i]],flip(s,i),i,j)[1:])
                    g.append((i,h,n,h))
                    e=1-a[0]
                    e1=1-face(E[nei[i]],flip(s,i),i,j)[0]
                    if seed==393:need(2*e<Q(324,1000)**2)
                    b=(e+e1)/(2-e-e1)
                    M=scale(Q(1,2),add(h,n))
                    sources[j,i]=scale(4*(r[i]-1)*b,M)
                    ys[j,i]=e
                    need(e1**2-e**2==-2*b*dot(M,sub(h,n)))
                    U+=1-a[0]
                    U2[i,j]=(1-a[0])**2
                star.append(g)
            for i in I:
                lap=sum(1-phi[go(v,i,t)]/phi[v]for t in [-1,1])
                scalar+=2*eta*lap*U
                pcorr+=2*eta*lap*sum(U2[i,j] for j in I if i!=j)
            for t in combinations(I,3):
                f,Y,A,R,B,tau=cube[t,s]
                star.append([(i,R[i],A[i],A[i])for i in t])
                for i,j,k in axes(t):
                    t1=cube[t,flip(s,k)][-1]
                    def P(o):
                        return mul(inv(mul(diff(o,j,k),diff(o,k,i))),E[c][flip(o,j),k])
                    # normal k, other directions i and j
                    a1=flip(s,i)
                    need(dot(cube[t,a1][4][k],P(s))==t1-tau)
                    need(sq(P(s))==4*Y[i]*Y[j])
                    vp=vertex(c,a1)
                    H=(phi[vp]**-2-phi[go(vp,k,s[k])]**-2)/eta
                    M=scale(Q(1,2),add(A[k],R[k]))
                    sources[len(star)-1,k]=add(scale(z[k]*(Y[i]+Y[j]),M),scale(-2*H,P(a1)))
                    y=Y[i]*Y[j]
                    cost+=eta*(2*(4-z[i]-z[j])*y-4*t1)
                    unshift+=eta*(8*y-4*tau)
                    delta+=eta*(2*(r[j]**-2+r[i]**-2-2)*y-2*z[k]*(t1-tau))
                    trace+=2*eta*z[i]*z[j]*(t1-y)
            for num,grp in enumerate(star):
                gs=[];bs=[];ns=[];ds=[]
                for i,x,y,h in grp:
                    g=sub(x,y);p=r[i];M=scale(Q(1,2),add(x,y))
                    b=scale(z[i],h)
                    gs.append(g);bs.append(b)
                    base+=eta*(sq(g)-dot(b,g))
                    pp+=2*eta*(1-p)*(sq(y)-p**-3*sq(x))
                    ang+=eta*dot(sub(scale(p**-2,x),y),g)
                    t=(p*p-1)*(2*p*p-p+2)/p**3
                    w=(p-1)**2*(p*p+p+1)/p**3
                    d=(p+p**-3)/2
                    J=(p-1)**4*(2*p**4+6*p**3+11*p**2+6*p+2)/(3*p**3*(p**4+1))
                    need(J==2*w-t*t/(6*d))
                    n=scale(t/(2*d),M)
                    ns.append(n);ds.append(d)
                    ss+=eta*(d*sq(g)-t*dot(g,M)+2*w*sq(M))
                    mid+=eta*(J*sq(M)-d*sq(n)/3)
                    src=sources[num,i]
                    if num<4:
                        extra+=2*eta*w*ys[num,i]**2
                        qi+=eta*dot(src,g)
                    else:qo+=eta*dot(src,g)
                    corrected+=eta*(d*sq(g)-dot(add(scale(t,M),src),g)+2*w*sq(M))
                    trace+=eta*sq(b)
                D=add(*gs);T=add(*bs)
                trace-=eta*sq(T)
                if num<4:force+=eta*(sq(D)-dot(T,D))
                else:need(sq(D)==0)
                K=sub(D,add(*ns))
                S=sum(1/d for d in ds)
                mid+=eta*sq(K)/S
                for g,n,d in zip(gs,ns,ds):
                    mid+=eta*d*sq(sub(sub(g,n),scale(1/(d*S),K)))
    need(ang==base==cost+force)
    need(pp==scalar-pcorr and mid==ss==base-pp)
    need(cost==unshift+delta and trace==0)
    need(qi-extra==pcorr and qo==delta)
    need(corrected+extra==unshift+force-scalar)
    print("site midpoint",L,seed,"nonzero force and shift",force!=0,delta!=0)
if __name__=='__main__':
    torus()
    torus((2,3,2,2),1729)
    torus((2,2,3,3),841)
