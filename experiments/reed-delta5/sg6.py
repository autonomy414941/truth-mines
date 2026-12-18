import cegar, time
from col import schrijver, colorable
cegar.QCOL=5
for (n,k) in [(10,3),(12,4)]:
    nv,E=schrijver(n,k)
    d=[0]*nv
    for a,b in E: d[a]+=1; d[b]+=1
    print('SG',n,k,'nv',nv,'deg range',min(d),max(d),'5-col?',colorable(nv,E,5),flush=True)
    for D in range(6,max(d)+1):
        t=time.time(); F=cegar.run(nv,E,D)
        if F is not None: print('min maxdeg',D,flush=True); break
