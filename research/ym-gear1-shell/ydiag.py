"""The weighted off-shell equation and the site RMS edge identity."""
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
    Cos=np.zeros((4,4,n))
    for i,j in ps:
        p=mul(mul(g[i],g[j][move[i]]),inv(mul(g[j],g[i][move[j]])))
        F[i,j]=sig[i]*sig[j]*p[:,1:]
        F[j,i]=-F[i,j]
        Cos[i,j]=Cos[j,i]=p[:,0]
    G=np.array([[[der(i,F[j,k])for k in range(4)]for j in range(4)]for i in range(4)])
    def K(G):
        return np.array([sum(G[i,i,j]for i in range(4))for j in range(4)])
    def W(G):
        return np.array([G[i,j,k]+G[j,k,i]+G[k,i,j]for i,j,k in ts])
    def s(a,b):
        return (a*b).sum(axis=tuple(x for x in range(a.ndim)if x!=a.ndim-2))
    def h(a,b):return s(a,b)/2
    def hs(a,b):return s(K(a),K(b))+s(W(a),W(b))
    T=q[:,None,None,:,None]*F[None]
    O=np.array([[[S(i,F[j,k]) for k in range(4)]for j in range(4)]for i in range(4)])
    dY=G*eta[:,None]+q[:,None,None,:,None]*O
    D=h(G,G);B=hs(G,G)
    X=G+T*(1.5/eta)[:,None]
    S0=eta*(h(X,X)-hs(X,X)/3)
    Q=hs(dY-G*eta[:,None]-T,G)
    almost(hs(T,T),h(T,T),"Kato projector")
    R0=np.zeros(n);R1=np.zeros(n)
    for t,b in zip(ts,W(G)):
        for i,j,k in (t,(t[1],t[2],t[0]),(t[2],t[0],t[1])):
            P=(b-S(i,b))/2
            R0-=2*sg[i]*dot(F[j,k],P)
            R1-=2*sg[i]*dot(S(i,F[j,k]),P)
    diag=np.zeros(n);side=np.zeros(n);local=np.zeros(n);mix=np.zeros(n);est=np.zeros(n)
    for t in ts:
        for i,j,k in (t,(t[1],t[2],t[0]),(t[2],t[0],t[1])):
            a,b,c=F[j,k],F[k,i],F[i,j]
            d=dot(a,np.cross(b,c))
            h0=dot(np.cross(b,c),np.cross(c,a))*sg[i]*sg[j]
            v=-4*(Cos[i,j]*d+h0)
            gi,gj=G[i,j,k],G[j,k,i]
            v0=-4*(Cos[i,j]*d-h0)
            delta=2*np.cross(c,sig[i]*sig[j]*Cos[i,j,:,None]*gj+np.cross(c,gj))
            local+=v0-2*dot(gi,delta)
            mix+=-2*dot(gi,delta)
            est+=2*np.sqrt(sq(c))*(sq(gi)+sq(gj))
            mi=flip[i][move[i]];mj=flip[j][move[j]]
            diag+=v[mi[mj]]
            side+=(v[mi]+v[mj])/2
    almost(diag,R1,"diagonal")
    almost(side,R0,"side")
    almost(local,2*R0-R1,"mixed")
    if np.any(abs(mix)>est+1.e-11):raise ArithmeticError("rotation")
    Z=T+2*q[:,None,None,:,None]*(O-F[None])
    X2=G+Z*(1.5/eta)[:,None]
    S2=eta*(h(X2,X2)-hs(X2,X2)/3)
    price2=2.25*(h(Z,Z)-hs(Z,Z)/3)/eta
    almost((-2*h(T,G)-price2+S2).sum(),eta@(local+2*B/3),"second completion")
    almost((h(dY,G)-hs(dY,G)).sum(),eta@R0,"weighted Hodge")
    almost(Q.sum(),eta@(R1-R0),"switch")
    lhs=-2*h(T,G)-1.5*h(T,T)/eta+S0
    almost(lhs.sum(),eta@(R1+2*B/3),"completion")
    def av(a):
        return a.reshape(-1,16).mean(1)
    usq=av(h(F,F))
    rhs=np.zeros_like(usq)
    for i in range(4):
        I=av(s(G[i,i],G[i,i]))
        A=h(F,F).reshape(-1,16)[:,sg[i,:16]==1].mean(1)
        C=h(F,F).reshape(-1,16)[:,sg[i,:16]==-1].mean(1)
        x=np.arange(0,n,16)
        y=move[i][x]//16
        e=eta[x];r=e[y]-e
        rhs-=r*(usq[y]-usq+(I-I[y])/2)
        rhs-=.75*r**2*(A/e+C[y]/e[y])
    almost((lhs-S0).sum()/16,rhs.sum(),"edge")
    if seed<2:print("sample",seed,lhs.sum(),eta@(R1+2*B/3))
if __name__=="__main__":
    for k in range(36):
        check(2+k%3,[.003,.03,.2,.5,1.,15.][k//6],k)
    print("all 36 checks passed")
