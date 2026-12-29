"""The reflected square and the residual in the weighted cube equation."""
import numpy as np
from itertools import combinations
from biform import unit,mul,adj,inv,dot,sq,almost
def check(L,amp,seed):
    rng=np.random.default_rng(seed)
    vtx=np.arange(16*L**4).reshape((L,)*4+(2,)*4)
    ix=np.indices(vtx.shape).reshape(8,-1)
    xyz=ix[:4]
    sg=1-2*ix[4:];sig=sg[:,:,None]
    n=xyz.shape[1]
    g=[];move=[];flip=[]
    raw=amp*rng.normal(size=(4,)+(L,)*4+(4,));raw[...,0]+=1
    raw=unit(raw)
    for i in range(4):
        j=ix.copy();j[4+i]^=1
        flip.append(vtx[tuple(j)])
        j=ix.copy();j[i]=(ix[i]-1)%L
        g.append(np.where(sig[i]==1,raw[i][tuple(xyz)],inv(raw[i][tuple(j[:4])])))
        j[i]=(ix[i]+sg[i])%L
        move.append(vtx[tuple(j)])
    eta=np.exp(rng.normal(size=L**4)).repeat(16)
    q=sg*np.array([eta[x]-eta for x in move])
    def S(i,x):return adj(g[i],x[flip[i][move[i]]])
    def der(i,x):return sig[i]*(S(i,x)-x[flip[i]])
    ps=list(combinations(range(4),2));ts=list(combinations(range(4),3))
    F=np.zeros((4,4,n,3))
    for i,j in ps:
        p=mul(mul(g[i],g[j][move[i]]),inv(mul(g[j],g[i][move[j]])))
        F[i,j]=sig[i]*sig[j]*p[:,1:]
        F[j,i]=-F[i,j]
    G=np.array([[[der(i,F[j,k])for k in range(4)]for j in range(4)]for i in range(4)])
    def K(G):
        return np.array([sum(G[i,i,j]for i in range(4))for j in range(4)])
    def W(G):
        return np.array([G[i,j,k]+G[j,k,i]+G[k,i,j]for i,j,k in ts])
    def s(a,b):
        return (a*b).sum(axis=tuple(x for x in range(a.ndim)if x!=a.ndim-2))
    def h(a,b):return s(a,b)/2
    def hs(a,b):return s(K(a),K(b))+s(W(a),W(b))
    cube=ix.copy();cube[:4]=(cube[:4]-cube[4:])%L
    C=vtx[tuple(cube)]
    order=C.argsort()
    eta=eta[C]
    q=sg*np.array([eta-eta[z]for z in flip])
    T=q[:,None,None,:,None]*F[None]
    O=np.array([[[F[j,k][flip[i]] for k in range(4)]for j in range(4)]for i in range(4)])
    dY=G*eta[:,None]+q[:,None,None,:,None]*O
    Q=hs(dY-G*eta[:,None]-T,G)
    almost(hs(T,T),h(T,T),"Kato projector")
    J=G.copy()
    Qp=0.;Dpair=0.;tail=0.;profile=0.
    R0=np.zeros(n);Rp=np.zeros(n);Tc=np.zeros(n)
    for t,b in zip(ts,W(G)):
        i,j,k=t
        mi=next(u for u in range(4) if u not in t)
        # Independent reflection parameter on the two facets for each triple
        idx=(C//16)*2+ix[4+mi]
        p0=rng.uniform(.003,.49,n//8)[idx]
        lam=.5/(1+p0)
        tri=[t,(t[1],t[2],t[0]),(t[2],t[0],t[1])]
        f=np.array([-sig[i]*F[j,k]for i,j,k in tri])
        Ft=f.sum(0);u=sq(Ft);rho=dot(Ft,b)
        de=b-4*p0[:,None]*Ft
        tail+=sq(de)*lam**2
        pe=-de.copy()
        profile+=(2*rho+8*p0*p0*u)/(1+p0)**2
        Dpair+=4*(sq(Ft)-s(f,f))
        Qp+=(1-2*lam+3*lam**2)*sq(b)
        det=dot(F[j,k],np.cross(F[k,i],F[i,j]))
        Tc+=np.sqrt(sq(F[j,k])*sq(F[k,i])*sq(F[i,j]))
        for i,j,k in (t,(t[1],t[2],t[0]),(t[2],t[0],t[1])):
            P=(b-S(i,b))/2
            J[i,j,k]-=lam[:,None]*(b-P)
            J[i,k,j]=-J[i,j,k]
            ee=(de-S(i,de))/2
            tail+=lam**2*sq(ee)
            pe+=ee
            almost((1+p0[:,None])*J[i,j,k],G[i,j,k]-2*p0[:,None]*(Ft+sig[i]*F[j,k])-.5*(de-ee),'jet')
            Qp-=lam**2*sq(P)
            R0-=2*sg[i]*dot(F[j,k],P)
            p=mul(mul(g[j],g[k][move[j]]),inv(mul(g[k],g[j][move[k]])))
            l1=sig[i]*np.cross(F[k,i],F[i,j])
            l2=sig[j]*np.cross(F[i,j],F[j,k])
            Rp-=4*(p[:,0]*det+dot(l1,l2))
        almost(J[t]+J[t[1],t[2],t[0]]+J[t[2],t[0],t[1]],lam[:,None]*pe,"changed wedge")
    almost((h(dY,G)-hs(dY,G)).sum(),eta@R0,"weighted Hodge")
    almost(Q.sum(),0.,"switch")
    cost=R0+Qp
    def av(a):
        return a[order].reshape(-1,16).mean(1)
    inc=sum(s(G[i,i],G[i,i])for i in range(4))
    almost(av(cost),av(Dpair+h(J,J)-inc),"internal charge")
    almost(av(cost+tail),av(profile),"four-pole square")
    P=G-J
    L0=-2*h(T,G)-1.5*h(T,T)/eta
    X=J+T*(1.5/eta)[:,None]
    mid=eta*(h(X,X)-hs(X,X)/3)
    carry=3*h(T,P)-hs(T,P)
    WJ=W(J)
    almost(eta@(cost+2*s(K(G),K(G))/3),
           (L0+mid+carry+eta*s(WJ,WJ)/3).sum(),"weighted reflected completion")
    if seed<2:print("weighted",seed,eta@cost,carry.sum(),eta@tail)
if __name__=="__main__":
    for k in range(30):check(2+k%3,[.001,.055,.3,1.,5.][k//6],k)
    print("all 30 checks passed")
