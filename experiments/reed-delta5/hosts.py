import sys, time
from cegar import run
from col import schrijver, colorable
def cycle(n): return n,[(i,(i+1)%n) for i in range(n)]
def genmyc(G,r):
    # generalized Mycielskian M_r(G): layers 0..r-1, apex
    n,E=G; V=lambda v,i: i*n+v; apex=(r+1)*n; out=[]
    for a,b in E: out.append((V(a,0),V(b,0)))
    for i in range(1,r+1):
        for a,b in E: out.append((V(a,i),V(b,i-1))); out.append((V(b,i),V(a,i-1)))
    for v in range(n): out.append((V(v,r),apex))
    return (r+1)*n+1, [tuple(sorted(e)) for e in out]
def maxdeg(nv,E):
    d=[0]*nv
    for a,b in E: d[a]+=1;d[b]+=1
    return max(d)
if __name__=='__main__':
    hosts=[]
    for t in (2,3,4):
      for s in (1,2,3):
        for r in (1,2,3):
          G=genmyc(genmyc(cycle(2*t+1),s),r); hosts.append(('M%d(M%d(C%d))'%(r,s,2*t+1),G))
    hosts.append(('SG(13,5)',schrijver(13,5)))
    for name,(nv,E) in hosts:
        E=sorted(set(E))
        adj=[set() for _ in range(nv)]
        for a,b in E: adj[a].add(b); adj[b].add(a)
        tri=any(adj[a]&adj[b] for a,b in E)
        t=time.time()
        if tri: print(name,'has triangles; skip',flush=True); continue
        if colorable(nv,E,4,timeout=300):
            print(name,'nv',nv,'4-colorable host; skip',flush=True); continue
        best=None
        for D in range(5,maxdeg(nv,E)+1):
            F=run(nv,E,D)
            if F is not None: best=D; break
        print('RESULT',name,'nv',nv,'hostmaxdeg',maxdeg(nv,E),'min maxdeg of 5-chromatic subgraph =',best,'time %.0f'%(time.time()-t),flush=True)
    