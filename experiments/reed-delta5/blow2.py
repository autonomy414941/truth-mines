# Incremental-CEGAR version of the blow-up experiments.
import sys, time
import cegar2
from g6 import parse_g6
from col import colorable, schrijver
from hosts import genmyc, cycle
from blowup import blow
def maxdeg(nv,E):
    d=[0]*nv
    for a,b in E: d[a]+=1;d[b]+=1
    return max(d)
def minD(name,G,t,Dlo,Dhi):
    nv,EB=blow(G,t); t0=time.time()
    for D in range(Dlo,Dhi+1):
        F=cegar2.run(nv,EB,D,verbose=False)
        if F is not None and F!='TIMEOUT':
            open('b2F_%s_%d_%d.txt'%(name,t,D),'w').write('\n'.join('%d %d'%e for e in F))
            print('RESULT',name,'t',t,'nv',nv,'hostDelta',maxdeg(nv,EB),'min maxdeg',D,'|F|',len(F),'time %.0f'%(time.time()-t0),flush=True); return D
        print('  ',name,'t',t,'D',D,'UNSAT' if F is None else F,'time %.0f'%(time.time()-t0),flush=True)
    print('RESULT',name,'t',t,'min maxdeg >',Dhi,'time %.0f'%(time.time()-t0),flush=True)
mode=sys.argv[1]
if mode=='named':
    named={'MycG':genmyc(genmyc(cycle(5),1),1),'M2G':genmyc(genmyc(cycle(5),1),2),'SG114':schrijver(11,4)}
    name=sys.argv[2]; t=int(sys.argv[3]); Dlo,Dhi=int(sys.argv[4]),int(sys.argv[5])
    minD(name,named[name],t,Dlo,Dhi)
else:
    fn=sys.argv[2]; lo,hi=int(sys.argv[3]),int(sys.argv[4]); t=int(sys.argv[5]); Dlo,Dhi=int(sys.argv[6]),int(sys.argv[7])
    L=open(fn).read().split()
    for gi in range(lo,min(hi,len(L))):
        n,E=parse_g6(L[gi]); minD('g%d_n%d_D%d'%(gi,n,maxdeg(n,E)),(n,E),t,Dlo,Dhi)
