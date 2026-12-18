# Rigorous branch-and-bound: count all critical points of V = sum q_j/|x-a_j| for the configuration in config.py.
# Interval arithmetic in float64 with outward rounding (every elementary result widened by one ulp each way).
import numpy as np, sys, time
from config import CHARGES
Q=np.array([float(q) for q,a in CHARGES]); A=np.array([[float(t) for t in a] for q,a in CHARGES])
# float conversions of rational data are not exact: enclose each datum in a 1-ulp interval
def enc(x): return (np.nextafter(x,-np.inf),np.nextafter(x,np.inf))
QL,QH=enc(Q); AL,AH=enc(A)
dn=lambda x:np.nextafter(x,-np.inf); up=lambda x:np.nextafter(x,np.inf)
def iadd(a,b): return dn(a[0]+b[0]),up(a[1]+b[1])
def isub(a,b): return dn(a[0]-b[1]),up(a[1]-b[0])
def imul(a,b):
    p=np.stack([a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]])
    return dn(p.min(0)),up(p.max(0))
def isq(a):
    lo=np.where((a[0]<=0)&(a[1]>=0),0.0,np.minimum(a[0]*a[0],a[1]*a[1])); hi=np.maximum(a[0]*a[0],a[1]*a[1])
    return dn(lo),up(hi)
def iinv_pos(a):  # a>0
    return dn(1.0/a[1]),up(1.0/a[0])
def isqrt(a): return dn(np.sqrt(a[0])),up(np.sqrt(a[1]))
def const(c,n): return np.full(n,c),np.full(n,c)
def gradhess(L,H):
    # L,H: (n,3) box bounds. returns grad intervals g[i]=(lo,hi) and hessian h[i][j], plus flag valid (r2>0)
    n=L.shape[0]
    g=[(np.zeros(n),np.zeros(n)) for _ in range(3)]
    h=[[(np.zeros(n),np.zeros(n)) for _ in range(3)] for _ in range(3)]
    valid=np.ones(n,bool)
    for j in range(4):
        d=[isub((L[:,i],H[:,i]),(np.full(n,AL[j,i]),np.full(n,AH[j,i]))) for i in range(3)]
        r2=iadd(iadd(isq(d[0]),isq(d[1])),isq(d[2]))
        valid&=r2[0]>0
        r2s=(np.maximum(r2[0],1e-300),np.maximum(r2[1],1e-300))
        r=isqrt(r2s); r3=imul(r2s,r); r5=imul(r3,r2s)
        i3=iinv_pos(r3); i5=iinv_pos(r5)
        q=(np.full(n,QL[j]),np.full(n,QH[j]))
        qi3=imul(q,i3); qi5=imul(q,i5)
        for a in range(3):
            g[a]=isub(g[a],imul(qi3,d[a]))
            for b in range(3):
                t=imul(imul(const(3.0,n),qi5),imul(d[a],d[b]))
                if a==b: t=isub(t,qi3)
                h[a][b]=iadd(h[a][b],t)
    return g,h,valid
def _dirs():
    dirs=[np.array(v,float) for v in ([1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1])]
    P=A
    for f in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]:
        a,b,c=P[f[0]],P[f[1]],P[f[2]]; nv=np.cross(b-a,c-a); o=[k for k in range(4) if k not in f][0]
        if np.dot(nv,P[o]-a)>0: nv=-nv
        dirs.append(nv)
    return dirs
DIRS=_dirs()
def tests(L,H):
    dirs=DIRS
    n=L.shape[0]
    status=np.zeros(n,int)  # 0 undecided, 1 excluded, 2 unique root
    tag=np.array(['']*n,dtype=object)
    # (1) separation: n.(x-a_j)>0 for all j  => n.gradV<0
    for di,nv in enumerate(dirs):
        ok=np.ones(n,bool)
        for j in range(4):
            s=(np.zeros(n),np.zeros(n))
            for i in range(3):
                d=isub((L[:,i],H[:,i]),(np.full(n,AL[j,i]),np.full(n,AH[j,i])))
                s=iadd(s,imul(const(nv[i],n),d))
            ok&=s[0]>0
        new=ok&(status==0); tag[new]='S%d'%di; status[ok]=1
    # (2) dominant charge
    r2s=[]
    for j in range(4):
        d=[isub((L[:,i],H[:,i]),(np.full(n,AL[j,i]),np.full(n,AH[j,i]))) for i in range(3)]
        r2s.append(iadd(iadd(isq(d[0]),isq(d[1])),isq(d[2])))
    for j in range(4):
        m=dn(QL[j]/up(r2s[j][1]))
        M=np.zeros(n)
        for k in range(4):
            if k==j: continue
            M=up(M+up(QH[k]/np.maximum(r2s[k][0],1e-300)))
            M=np.where(r2s[k][0]>0,M,np.inf)
        new=(status==0)&(m>M); tag[new]='D%d'%j; status[new]=1
    und=np.where(status==0)[0]
    if len(und)==0: return status,tag
    Lu,Hu=L[und],H[und]
    g,h,valid=gradhess(Lu,Hu)
    # (3) naive gradient exclusion
    ex=np.zeros(len(und),bool)
    gi=np.full(len(und),-1)
    for i in range(3):
        e=((g[i][0]>0)|(g[i][1]<0))&(gi<0); gi[e]=i
    ex=(gi>=0)&valid
    for k in np.where(ex)[0]: tag[und[k]]='G%d'%gi[k]
    status[und[ex]]=1
    # (4) Krawczyk on remaining valid boxes
    rem=np.where(~ex&valid)[0]
    if len(rem)==0: return status,tag
    Lr,Hr=Lu[rem],Hu[rem]; C=(Lr+Hr)/2; R=(Hr-Lr)/2
    gc,hc,vc=gradhess(C,C)
    K_ex=np.zeros(len(rem),bool); K_in=np.zeros(len(rem),bool)
    for t in range(len(rem)):
        Hm=np.array([[ (hc[a][b][0][t]+hc[a][b][1][t])/2 for b in range(3)] for a in range(3)])
        try: M=np.linalg.inv(Hm)
        except np.linalg.LinAlgError: continue
        Kin=True; Kex=False; nrm=0
        for a in range(3):
            s=(np.array([dn(C[t,a])]),np.array([up(C[t,a])]))
            for k in range(3):
                s=isub(s,imul((np.array([M[a,k]]),np.array([M[a,k]])),(np.array([gc[k][0][t]]),np.array([gc[k][1][t]]))))
            rs=0.0
            for b in range(3):
                e=(np.array([1.0 if a==b else 0.0]),)*2
                for k in range(3):
                    e=isub(e,imul((np.array([M[a,k]]),np.array([M[a,k]])),(np.array([h[k][b][0][rem[t]]]),np.array([h[k][b][1][rem[t]]]))))
                s=iadd(s,imul(e,isub((np.array([Lr[t,b]]),np.array([Hr[t,b]])),(np.array([C[t,b]]),np.array([C[t,b]])))))
                rs=up(rs+max(abs(e[0][0]),abs(e[1][0])))
            nrm=max(nrm,rs)
            if s[0][0]>Hr[t,a] or s[1][0]<Lr[t,a]: Kex=True
            if not (s[0][0]>Lr[t,a] and s[1][0]<Hr[t,a]): Kin=False
        if Kex: K_ex[t]=True
        elif Kin and nrm<1: K_in[t]=True
    status[und[rem[K_ex]]]=1
    status[und[rem[K_in]]]=2
    tag[und[rem[K_ex]]]='X'; tag[und[rem[K_in]]]='U'
    return status,tag
def run(out='tree.txt'):
    L=np.array([[-0.625,-0.90625,-0.125]]); H=np.array([[1.125,0.9375,3.125]])
    paths=[1]  # binary path with leading 1
    leaves={}; nroots=0; t0=time.time(); it=0
    while len(L):
        it+=1
        st,tag=tests(L,H)
        for k in np.where(st>0)[0]: leaves[paths[k]]=tag[k]
        nroots+=int((st==2).sum())
        keep=np.where(st==0)[0]
        L,H=L[keep],H[keep]; paths=[paths[k] for k in keep]
        if len(L)==0: break
        w=H-L
        if (w.max(1)<1e-10).any(): print('FAIL: box too small'); return None
        ax=np.argmax(w,1)  # first maximal side
        idx=np.arange(len(L)); m=(L[idx,ax]+H[idx,ax])/2
        L2=L.copy(); H1=H.copy(); H1[idx,ax]=m; L2[idx,ax]=m
        L=np.concatenate([L,L2]); H=np.concatenate([H1,H.copy()])
        paths=[2*p for p in paths]+[2*p+1 for p in paths]
        if it%10==0: print('iter',it,'active',len(L),'leaves',len(leaves),'roots',nroots,'t',round(time.time()-t0,1),flush=True)
    print('DONE roots',nroots,'leaves',len(leaves),'time',round(time.time()-t0,1),flush=True)
    # preorder encoding: internal node '.', leaf = its tag; tokens separated by spaces
    toks=[]; stack=[1]
    while stack:
        p=stack.pop()
        if p in leaves: toks.append(leaves[p])
        else:
            toks.append('.'); stack.append(2*p+1); stack.append(2*p)
    open(out,'w').write(' '.join(toks)+'\n')
    print('wrote',out,len(toks),'tokens')
    from fractions import Fraction
    import json
    json.dump([[str(Fraction(float(v))) for v in d] for d in DIRS],open('dirs.json','w'))
    return nroots
if __name__=='__main__': run()
