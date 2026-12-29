"""Independent AM-GM certificate. No trial consistency needed."""
from shelldual2 import *
def direct(U,scale,damp=0,k=2):
    S,T,r,d,Z,Y=problem(U,k)
    mult={(x,i):mul((1,*sc(scale,v)),U[x,nxt(x,i)])for (x,i),v in d.items()}
    pre=(scale-R(3)/2*scale*scale)*sum(map(sq,d.values()))
    def step(Y):
        cost=pre
        G={key:(0,0,0,0)for key in Y}
        for x in S:
            for t in I:
                if x[t]!=0:continue
                y=nxt(x,t)
                C={i:mul(mul(U[x,off(x,i)],mult[off(x,i),t]),inv(U[y,off(y,i)]))for i in I if i!=t}
                for i,j in pairs:
                    if t in (i,j):continue
                    m=2+sum(x[l] not in (0,1) for l in I if l not in (i,j,t))
                    H=sc(R(1)/m,sub(mul(C[i],Y[y,i,j]),mul(Y[x,i,j],C[j])))
                    cost-=R(m)/2*sq(H)
                    G[x,i,j]=sub(G[x,i,j],mul(H,inv(C[j])))
                    G[y,i,j]=add(G[y,i,j],mul(inv(C[i]),H))
        P={}
        for x in S:
            D={}
            for i,j in pairs:
                w=Y[x,i,j];g=G[x,i,j]
                D[i,j]=sub(sc((g[0]-1)/w[0],w[1:]),g[1:])
                D[j,i]=sc(-1,D[i,j])
            h=[sc(R(1)/4,add(*(D[i,j]for j in I if i!=j)))for i in I]
            cost+=sum(dot(h[i],r[x,i])for i in I)
            for i,j in pairs:
                v=sub(h[i],h[j])
                g=add(G[x,i,j],(-1,*v))
                cost+=1-R(sq(g)).sqrt()
                P[x,i,j]=trig(add(Y[x,i,j][1:],sc(damp,sub(D[i,j],v))))
        return cost,P
    c,P=step(Y)
    return c,step(P)[0]
if __name__=='__main__':
    for a,s,lo in [(links(),'.32','2.71075'),(variant(),'.55','5.09170')]:
        raw,polished=direct(a[0],R(s),R('.45'))
        print('initial, corrected',raw,polished)
        core=audit(a[0],False,'.3195')[1]
        assert polished>R(lo)
        assert core+polished>12*R.pi()**2/11
