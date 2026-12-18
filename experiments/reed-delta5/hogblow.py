import sys, time
import cegar
from g6 import parse_g6
from col import colorable
from blowup import blow
cegar.QCOL=4
fn=sys.argv[1]; lo,hi=int(sys.argv[2]),int(sys.argv[3]); t=int(sys.argv[4]); Dmax=int(sys.argv[5])
lines=open(fn).read().split()
for gi in range(lo,min(hi,len(lines))):
    n,E=parse_g6(lines[gi])
    d=[0]*n
    for a,b in E: d[a]+=1;d[b]+=1
    assert not colorable(n,E,4)
    nv,EB=blow((n,E),t)
    t0=time.time(); best=None
    for D in range(5,Dmax+1):
        F=cegar.run(nv,EB,D,maxit=50000)
        if F is not None:
            best=D
            open('hogF_%d_%d_%d.txt'%(gi,t,D),'w').write('\n'.join('%d %d'%e for e in F))
            break
    print('RESULT graph',gi,'n',n,'Delta',max(d),'edges',len(E),'blowup',t,'min maxdeg <=%d:'%Dmax,best,'time %.0f'%(time.time()-t0),flush=True)
