"""The inverse-square weight, paired axes and constrained squares. NumPy."""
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
    phi=np.exp(.25*np.tanh(np.log(eta)))[C]
    if L>=3 and seed%4==1:
        coords=cube[:4].copy()
        shell=np.minimum(coords,L-coords).sum(0)
        phi=np.where(shell==0,2.32,np.where(shell==1,1.55,1.))
        phi[(coords[0]==1)&(shell==1)]=1.
    eta=1/phi**2
    q=sg*np.array([eta-eta[z]for z in flip])
    T=q[:,None,None,:,None]*F[None]
    O=np.array([[[F[j,k][flip[i]] for k in range(4)]for j in range(4)]for i in range(4)])
    dY=G*eta[:,None]+q[:,None,None,:,None]*O
    Q=hs(dY-G*eta[:,None]-T,G)
    almost(hs(T,T),h(T,T),"Kato projector")
    # Scalar test and full transformed edge expression
    r=np.array([phi[x]/phi for x in flip])
    partner=[flip[i][move[i]]for i in range(4)]
    z=np.array([r[i,partner[i]]for i in range(4)])
    t=(r**2-1)*(2*r**2-r+2)/r**3
    w=(r-1)**2*(r**2+r+1)/r**3
    a=t+2*w;d=(1+r**-2)/2;e=r+z-1
    if e.min()<=0:raise ArithmeticError
    def av(x):return x[order].reshape(-1,16).mean(1)
    def pair(i,x):
        b=ix[4+i]
        return sum(np.where((b==k)[:,None],np.repeat(x[b==k].reshape(-1,8,3).mean(1),16,0),
                            0.) for k in range(2))
    def avg(i,x):return pair(i,x[:,None]*np.ones((1,3)))[:,0]
    h2=h(F,F)
    pressure=4*(av(eta)*av(h2)*av((1-r).sum(0))).sum()*16
    direct=0.;init=0.;paired=0.;pin=0.;pout=0.
    base=eta@(2*w.sum(0)*h2)
    for i in range(4):
        x=r[i]
        hS=h2[partner[i]];hF=h2[flip[i]]
        direct+=eta@(2*(1-x)*(hS-hF/x**3))
        ini=s(G[i,i],G[i,i])
        out=h(G[i],G[i])-ini
        li=s(F[i],G[i,i])
        lo=h(F,G[i])-li
        init+=eta@(((2-x)/x**3)*ini+(2*x-1)*out+sg[i]*((t[i]-2*w[i])*li+a[i]*lo))
        pin+=eta@(d[i]*ini+sg[i]*t[i]*li)
        pout+=eta@(e[i]*out+sg[i]*a[i]*lo)
        paired+=eta@(d[i]*ini+e[i]*out+sg[i]*t[i]*(li+lo)+2*w[i]*(h2+sg[i]*lo))
    almost(pressure,direct,'scalar shift')
    total=h(dY,G).sum()-pressure
    almost(total,base+init,'point energy')
    almost(total,paired,'paired energy')
    almost(total,base+pin+pout,'split')
    # Whole star at each oriented edge
    star=0.
    for j in range(4):
        others=[i for i in range(4)if i!=j]
        A=avg(j,eta)
        M=np.array([avg(j,eta*sg[i]*t[i])[:,None]*(F[i,j]+F[i,j][flip[i]])/2 for i in others])
        B=M.mean(0)
        X=np.array([G[i,i,j]for i in others])
        D=X.sum(0)
        Bm=M-B
        rot=X-D/3+Bm/(2*A[:,None])
        star+=(A*(sq(D)/3+s(rot,rot))+dot(B,D)-s(Bm,Bm)/(4*A)).sum()
    almost(star,pin,"edge compression")
    # Test the transverse estimate against arbitrary Lagrange multipliers
    proj=0.;rho=0.
    for tri,b in zip(ts,W(G)):
        h0=rng.normal(size=b.shape)
        loc=2*dot(h0,b)
        i,j,k=tri
        for i,j,k in [tri,(j,k,i),(k,i,j)]:
            f=-sig[i]*F[j,k];rho+=2*dot(f,b)
            zz=a[i,:,None]*f/2+h0
            y=(zz+S(i,zz))/2
            loc+=e[i]*sq(G[i,j,k]-y/e[i,:,None])-sq(y)/e[i]
        proj+=eta@loc
    almost(pout,proj,'constrained wedge')
    almost(eta@rho-pressure,base+star+proj-eta@s(K(G),K(G))-hs(T,G).sum(),'force residual')
    if seed<2:print('bounds',L,r.min(),r.max(),e.min())
if __name__=='__main__':
    for k in range(30):check(2+k%3,[.001,.055,.3,1.,5.][k//6],k)
    print('passed 30 periodic checks')
