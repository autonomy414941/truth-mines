import sys, time
from cyc import search
lo,hi=int(sys.argv[1]),int(sys.argv[2]); tl=float(sys.argv[3])
for n in range(lo,hi+1):
    for m in range(2,n//2+1):
        t=time.time(); r=search(n,[1,m],tl)
        print(n,m,r[0],r[1:] if r[0]!='FOUND' else r[1],'%.1fs'%(time.time()-t),flush=True)
