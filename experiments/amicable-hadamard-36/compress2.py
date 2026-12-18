import numpy as np, itertools, sys, time, collections
from multiprocessing import Pool
import compress as C0  # builds quads, PH, gsc (module-level); argv must not be 'dims'
import mitm
vals=np.array([-3,-1,1,3],dtype=np.int64)
n=12
def allvals(d): return np.array(list(itertools.product([-3,-1,1,3],repeat=d)),dtype=np.int64)
def search(Mc,Phi,J=4):
    S=Mc-np.eye(n,dtype=int); p=Phi.shape[1]; E=Phi.T.reshape(p,n,n)
    Cm=(np.einsum('ij,pjk->pik',S,E)+np.einsum('pij,jk->pik',E,S)).reshape(p,-1).T
    pivc,free,X,D=mitm.exact_null(Cm); d=len(free); h=d//2
    W1=allvals(h); W2=allvals(d-h)
    LA=W1@X[:,:h].T; LB=W2@X[:,h:].T
    J=min(J,len(pivc)); rows=list(range(J))
    off=int(max(np.abs(LA).max(),np.abs(LB).max())+3*D+1); base=2*off+1
    def key(V):
        kk=np.zeros(len(V),dtype=np.int64)
        for c in range(V.shape[1]): kk=kk*base+(V[:,c]+off)
        return kk
    kl=key(LA[:,rows]); order=np.argsort(kl); kls=kl[order]; cnt=0
    for s in itertools.product([-3,-1,1,3],repeat=J):
        tgt=key(D*np.array(s)[None,:]-LB[:,rows])
        lo=np.searchsorted(kls,tgt,'left'); hi=np.searchsorted(kls,tgt,'right')
        m=hi-lo; js=np.nonzero(m)[0]
        if len(js)==0: continue
        reps=m[js]; jj=np.repeat(js,reps)
        starts=np.repeat(lo[js],reps); offs=np.arange(len(jj))-np.repeat(np.cumsum(reps)-reps,reps)
        aa=order[starts+offs]
        tot=LA[aa]+LB[jj]
        good=np.all((tot%D==0)&np.isin(tot//D,vals),axis=1)
        for a,j in zip(aa[good],jj[good]):
            par=np.zeros(p,dtype=np.int64); par[free[:h]]=W1[a]; par[free[h:]]=W2[j]; par[pivc]=(LA[a]+LB[j])//D
            N=(Phi@par).reshape(n,n)
            if (N@N==36*np.eye(n,dtype=int)).all(): cnt+=1
    return cnt,d
def work(qi):
    Mc=C0.gsc(*C0.quads[qi]); out=[]
    for tt in C0.TYP:
        c,d=search(Mc,C0.PH[tt]); out.append((tt,c,d))
    return qi,out
if __name__=="__main__":
    t0=time.time(); live=collections.Counter(); tot=0; dmax=0
    idx=list(np.random.default_rng(7).permutation(len(C0.quads)))
    if len(sys.argv)>2: idx=idx[:int(sys.argv[2])]
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
        for c,(qi,out) in enumerate(pool.imap_unordered(work,idx,chunksize=8)):
            for tt,cnt,d in out:
                dmax=max(dmax,d)
                if cnt:
                    live[tt]+=1; tot+=1
                    print("LIVE",qi,"".join(map(str,tt)),cnt,flush=True)
            if c%100==0: print(c,"quads","%.0fs"%(time.time()-t0),"live pairs",tot,"dmax",dmax,flush=True)
    print("DONE quads",len(idx),"live (quad,typing) pairs",tot,dict(live),"dmax",dmax,"%.0fs"%(time.time()-t0),flush=True)
