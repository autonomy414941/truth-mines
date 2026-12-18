import sys, time
import cegar
from col import colorable, schrijver
from hosts import genmyc, cycle
cegar.QCOL=4
def blow(G,t):
    n,E=G
    return n*t, sorted(set((min(a*t+i,b*t+j),max(a*t+i,b*t+j)) for a,b in E for i in range(t) for j in range(t)))
if __name__=='__main__':
    hosts=[('Myc(Grotzsch)',genmyc(genmyc(cycle(5),1),1)),('M2(Grotzsch)',genmyc(genmyc(cycle(5),1),2)),('SG(11,4)',schrijver(11,4))]
    which=sys.argv[1:] 
    for name,G in hosts:
        if which and name not in which: continue
        for t in (2,3):
            nv,E=blow(G,t)
            d=[0]*nv
            for a,b in E: d[a]+=1;d[b]+=1
            t0=time.time(); best=None
            for D in range(5,max(d)+1):
                F=cegar.run(nv,E,D,maxit=20000)
                if F is not None: best=D; break
            print('RESULT',name,'blowup',t,'nv',nv,'edges',len(E),'min maxdeg',best,'time %.0f'%(time.time()-t0),flush=True)
            if best is not None and best<=6:
                open('blow_%s_%d.txt'%(name,t),'w').write('\n'.join('%d %d'%e for e in F))
    