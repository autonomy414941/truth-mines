"""Dual lower bound for any further extension stationary on an additional entire layer."""
from shell192 import *
from shellrobust import variant
def prev(x,i):return nxt(x,i,-out(x,i))
def pointwise(U,x,y):
    i=next(i for i in I if y[i]!=x[i])
    v=[]
    for j,t in product(I,[-1,1]):
        if i==j:continue
        a=nxt(x,j,t);b=nxt(y,j,t)
        if (a,b)in U:v.append(mul(mul(U[x,y],U[y,b]),inv(mul(U[x,a],U[a,b])))[1:])
    assert len(v)==3
    return add(*v)
def problem(U,k=2):
    # U gives all links through level k
    V={x for x,y in U}
    S=[x for x in sorted(V)if dist(x)==k-1]
    T=[x for x in sorted(V)if dist(x)==k]
    r={(x,i):pointwise(U,x,off(x,i))for x in S for i in I}
    for x in S:zcheck(add(*(r[x,i]for i in I)))
    d={(x,i):pointwise(U,x,nxt(x,i))for x in T for i in I if x[i]==0}
    Z=sorted({off(x,i)for x in T for i in I})
    Y={(x,i,j):trig(sc(R(1)/4,sub(r[x,j],r[x,i])))for x in S for i,j in pairs}
    return S,T,r,d,Z,Y
def lower(U,data,lam,Y=None,show=True):
    S,T,r,d,Z,Y0=data
    if Y is None:Y=Y0
    L={key:mul((1,*lam[key]),U[x,nxt(x,k)]) for key in d for x,k in [key]}
    W=sum(1-q[0]for q in Y.values())+sum(dot(lam[key],d[key])for key in d)
    G={b:(-R(1),R(0),R(0),R(0))for b in Y}
    counts=[0]*5
    for z in Z:
        pred=[i for i in I if z[i]not in (0,1)]
        for k in I:
            if z[k]!=0:continue
            m=len(pred);counts[m]+=1
            p=m*sum(sq(L[prev(z,i),k])for i in pred)
            minus=[]
            for i,j in combinations(pred,2):
                u=prev(prev(z,i),j)
                v=nxt(u,k)
                x=off(u,i);y=off(u,j)
                A=U[u,x];B=U[u,y];C=U[v,nxt(x,k)];D=U[v,nxt(y,k)]
                l=L[x,k];t=L[y,k]
                # D_ij = a Y_v b - c Y_u d
                a,b,c,f=mul(l,inv(C)),D,inv(A),mul(B,t)
                H=sub(mul(mul(a,Y[v,i,j]),b),mul(mul(c,Y[u,i,j]),f))
                p-=sq(H)
                minus.append((u,v,i,j,H,a,b,c,f))
            assert p>0
            p=p.sqrt()
            W+=m-p
            for u,v,i,j,H,a,b,c,f in minus:
                H=sc(1/p,H)
                G[u,i,j]=sub(G[u,i,j],mul(mul(inv(c),H),inv(f)))
                G[v,i,j]=add(G[v,i,j],mul(mul(inv(a),H),inv(b)))
    assert sum(i*v for i,v in enumerate(counts))==3*len(d)
    eps=R(0)
    for u in S:
        H={}
        for i,j in pairs:
            y=Y[u,i,j];g=G[u,i,j]
            H[i,j]=sub(sc(g[0]/y[0],y[1:]),g[1:])
            H[j,i]=sc(-1,H[i,j])
        h=[sc(R(1)/4,add(*(H[i,j]for j in I if i!=j)))for i in I]
        for i,j in pairs:
            q=Y[u,i,j]
            g=add(G[u,i,j],(0,*sub(h[i],h[j])))
            eps+=R(sq(g)).sqrt()+dot(g,q)
    if show:print('counts',counts,'trial',W,'loss',eps,'lower',W-eps)
    return W-eps,G
def trial(Y,G,damp):
    out={}
    for u in sorted({k[0]for k in Y}):
        H={}
        for i,j in pairs:
            g=G[u,i,j];y=Y[u,i,j]
            H[i,j]=sub(sc(g[0]/y[0],y[1:]),g[1:])
            H[j,i]=sc(-1,H[i,j])
        h=[sc(R(1)/4,add(*(H[i,j]for j in I if i!=j)))for i in I]
        for i,j in pairs:
            y=Y[u,i,j]
            out[u,i,j]=trig(add(y[1:],sc(damp,sub(H[i,j],sub(h[i],h[j])))))
    return out
if __name__=='__main__':
    for a,scale,p,q in [(links(),'.32','2.71524','10.79718'),(variant(),'.55','5.16826','13.54621')]:
        U=a[0];x=problem(U)
        assert len(U)==2*(192+448)
        core=audit(U,False,'.3195')[1]
        assert tuple(map(len,x))==(64,160,256,192,320,384)
        lam={k:sc(R(scale),v)for k,v in x[3].items()}
        Y=x[-1]
        for i in range(9):
            value,G=lower(U,x,lam,Y,show=i==8)
            if i!=8:Y=trial(Y,G,R('.38'))
        print('total lower bound',core+value,'vs',12*R.pi()**2/11)
        assert value>R(p) and core+value>R(q)>12*R.pi()**2/11
