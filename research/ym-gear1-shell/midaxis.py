"""Moving midpoint identity, including off-shell terms. Requires biform.py."""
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
    O=np.array([[[S(i,F[j,k]) for k in range(4)]for j in range(4)]for i in range(4)])
    def weight(w,X):return w[:,None,None,:,None]*X
    def av(a):return a.reshape(-1,16).mean(1)
    # a constant auxiliary direction, not counted in G or the curvature terms
    extra=[0.,.001,.05][seed%3]
    U=np.sqrt(av(h(F,F))+extra**2).repeat(16)
    eta=1/U
    V=U[np.array(move)]
    r=(V-U)/(V+U);d=(1/U+1/V)/2
    q=sg*(1/V-1/U)
    P=np.stack([F[:,:,f]for f in flip])
    M=(O+P)/2
    Z=weight(3*sg*r,M)
    Zstar=weight(q,2*O-F[None])
    # All four new sets of incident faces from transverse ones and the forces
    force=K(G)
    normal={}
    HS=PS=0.
    for i in range(4):
        for j in range(4):
            if i==j:continue
            def odd(v,k):
                return (v-v[flip[k]])*sig[k]/2
            def step(v):return adj(g[i],v[move[i]])
            H=sum(odd(G[i,k,j],k) for k in range(4)if k!=i and k!=j)
            H-=sig[i]*(step(force[j])-force[j])/2
            X=F[i,j]
            N=odd(X,i);A=X-sig[i]*N
            Np=N-sig[i]*H
            Ap=A+2*sig[i]*N-H
            almost(2*N,G[i,i,j],"normal jet")
            almost(step(X),Ap+sig[i]*Np,"new outer face")
            almost(step(X[flip[i]]),Ap-sig[i]*Np,"shared face")
            almost(step(G[i,i,j]),2*Np,"new jet")
            almost(S(i,H),H,"reflected second difference")
            normal[i,j]=H
            PS+=(d[i]*sq(G[i,i,j])).sum()
            HS+=(d[i]*(sq(G[i,i,j]-sig[i]*H)+sq(H))).sum()
    almost(HS,PS,"edge variance")
    # scalar part in a spectator plane 01 contributes to the norms and traces
    aux=np.zeros((4,4,n,1))
    aux[0,1,:,0]=extra;aux[1,0,:,0]=-extra
    Z=np.concatenate((Z,weight(3*sg*r,aux[None])),axis=-1)
    Gp=np.concatenate((G,np.zeros_like(Z[...,3:])),axis=-1)
    Y=Gp-Z
    T=np.concatenate((weight(q,F[None]),weight(q,aux[None])),axis=-1)
    Zsp=np.concatenate((Zstar,weight(q,aux[None])),axis=-1)
    mix=H2=0;C0=0
    for t in ts:
        H=0.
        for i,j,k in (t,(t[1],t[2],t[0]),(t[2],t[0],t[1])):
            a,b,c=F[j,k],F[k,i],F[i,j]
            H+=sig[i]*np.cross(b,c)
            v=-4*(Cos[i,j]*dot(a,np.cross(b,c))-dot(np.cross(b,c),np.cross(c,a))*sg[i]*sg[j])
            gi,gj=G[i,j,k],G[j,k,i]
            delta=2*np.cross(c,sig[i]*sig[j]*Cos[i,j,:,None]*gj+np.cross(c,gj))
            C0+=v
            mix+=-2*dot(gi,delta)
        H2+=sq(H)
    C0+=8*H2/3
    Wside=weight(d,-3*weight(r,G)+2*weight(sg*r**2,M))
    almost(W(Zstar+2*Z[...,:3]*eta[:,None]/3),W(Wside),"W correction")
    x=np.arange(0,n,16);alpha=P4=E2=0.
    for i in range(4):
        a=U[x];b=V[i,x]
        # same endpoint signs on the full translated array
        Vb=adj(g[i][x][None,None,:,None,:],F[:,:,move[i][x,None]+np.arange(16)])
        Va=F[:,:,x[:,None]+np.arange(16)]
        gap=sq(Vb-Va).sum((0,1)).mean(-1)/2
        angled=(a+b)/(2*a*b)*(gap-(a-b)**2)
        alpha+=angled.sum()
        u=2*np.sqrt(a*b)/(a+b)
        E2+=2*((np.sqrt(a)-np.sqrt(b))**2).sum()
        P4+=(d[i,x]*(a-b)**2*(.5-u*u/(1+u))+1.5*r[i,x]**2*angled).sum()
    def inte(a):return a.sum()/16
    def norm(A):return inte(h(weight(d,A),A))
    almost(inte(h(T,Gp)+h(Gp,Gp)*eta),alpha,"angular")
    almost(alpha,E2+P4+norm(Y)-norm(Z)/3,"power correction")
    corr=Price=Sq=0.
    osq=esq=0.
    Kc=[[(i,i,j) for i in range(4) if i!=j] for j in range(4)]
    Wc=[[(i,j,k),(j,k,i),(k,i,j)]for i,j,k in ts]
    for group in Kc+Wc:
        R=sum(r[i] for i,j,k in group)
        L=sum(Y[i,j,k]for i,j,k in group)
        Price+=inte(eta*sq(L)/(3+R))
        corr+=inte(eta*sq(L)*R/(3*(3+R)))
        for i,j,k in group:
            C=L*((1+r[i])/(3+R))[:,None]
            def refl(X):return np.concatenate((S(i,X[:,:3]),X[flip[i][move[i]],3:]),axis=-1)
            dY=Y[i,j,k]-C
            Sq+=inte(d[i]*sq(dY))
            J=-(C-refl(C))/2
            if i==j:
                z=sig[i]*normal[i,k]
                J[:,:3]+=z+1.5*r[i,:,None]*(G[i,j,k]-z)
            almost((dY-refl(dY))/2,J,"odd part")
            osq+=inte(d[i]*sq(J))
            esq+=inte(d[i]*sq(dY-J))
    almost(Sq,osq+esq,'sum square')
    almost(norm(Y),Sq+Price,"projection")
    BE=hs(Gp,Gp)
    tr=inte(eta*hs(Z,Z))/3-norm(Z)/3
    loads=inte(eta*(mix+2*BE/3-8*H2/3)+hs(Zsp+Z*eta[:,None]*2/3,Gp))
    almost(eta@C0/16,E2+P4+Sq+tr-corr-loads,"full formula")
    if seed<3:print("sample",seed,extra,alpha,E2,P4,Sq,tr,corr,loads)
if __name__=="__main__":
    for k in range(30):
        check(3+k%2,[.003,.03,.2,.5,1.,15.][k//5],k)
    print("30 passed")
