"""One-shell transport lower bounds using arbitrary unit trial hinges.
All multipliers are witnesses, with no symmetry hypothesis on competitors."""
from shell192 import *
def lower(U,X,rn,rt,L,Y,show=True):
    B=R(0);Z=R(0)
    G={(x,i,j):(-R(1),R(0),R(0),R(0))for x in E for i,j in pairs}
    eps=R(0)
    for x in E:
        for i,j in pairs:
            w=mul(mul(U[x,flip(x,i)],U[flip(x,i),flip(flip(x,i),j)]),
                  inv(mul(U[x,flip(x,j)],U[flip(x,j),flip(flip(x,j),i)])))
            B+=(1-w[0])/4
            Z+=1-Y[x,i,j][0]
            for k in I:
                if k in (i,j):continue
                a=mul(X[x,i,k],X[flip(x,i),j,k])
                b=mul(X[x,j,k],X[flip(x,j),i,k])
                B+=(1-dot(a,b))/4
                if x[k]:continue
                y=flip(x,k)
                l=L[x,k,i];r=L[x,k,j]
                a=mul(l,Y[y,i,j]);b=mul(Y[x,i,j],r)
                w=R(sq(add(a,b))).sqrt()
                assert w>0
                H=sc(1/w,sub(a,b))
                Z+=2-w
                G[x,i,j]=sub(G[x,i,j],mul(H,inv(r)))
                G[y,i,j]=add(G[y,i,j],mul(inv(l),H))
        for k,i in permutations(I,2):
            if x[k]:continue
            B+=1-dot(X[x,k,i],U[x,flip(x,k)])
            l=L[x,k,i]
            lam=mul(l,inv(X[x,k,i]))[1:]
            Z+=dot(lam,rt[x,k,i])+1-R(sq(l)).sqrt()
    for x in E:
        H={}
        for i,j in pairs:
            y=Y[x,i,j];g=G[x,i,j]
            H[i,j]=sub(sc(g[0]/y[0],y[1:]),g[1:])
            H[j,i]=sc(-1,H[i,j])
        h=[sc(R(1)/4,add(*(H[i,j]for j in I if i!=j)))for i in I]
        for i,j in pairs:
            g=add(G[x,i,j],(0,*sub(h[i],h[j])))
            eps+=R(sq(g)).sqrt()+dot(g,Y[x,i,j])
    if show:print('inside',B,'trial',B+Z,'loss',eps,'lower',B+Z-eps)
    return B+Z-eps
if __name__=='__main__':
    p=links()
    a,b=audit(p[0])
    d=lower(*p)
    assert R('7.02074984')<d and d<a and a<R('7.02074985')
    assert R('8.08194525')<b and b<R('8.08194526')

    assert d>R('7.02074984762986') and a<R('7.02074984762995')
    for t,z,v in [('.2','.042978 -.1729159 -.10226','-.0540557'),('.85','-.1361403 .0693517 .018018','.2465471')]:
        p=links(theta=R(t),z=z.split(),a=v)
        print('theta',t)
        assert lower(*p)>R('11.23')>12*R.pi()**2/11
        if t=='.85':
            U=p[0]
            for x,y in U:
                if max(dist(x),dist(y))>1:continue
                for j in I:
                    a=nxt(x,j);b=nxt(y,j)
                    if max(dist(a),dist(b))>1 or (a,b) not in U:continue
                    v=mul(mul(U[x,y],U[y,b]),inv(mul(U[x,a],U[a,b])))
                    assert v[0]>0 and sq(v[1:])<R('.296')**2
