# asymptotic figure of merit: deficit mu = D/2 against wave size rms u' = (omega/2) rms(d_s beta); need rms u'/mu below about 0.4/eta (eta = 0.32 for p = 7)
import sys,numpy as np, dlat
kind,stag=sys.argv[1],int(sys.argv[2])
for Nt,Ns in ((2,2),(2,3),(2,4),(3,3),(3,4)):
    out=[]
    for g in (.5,.65,.8):
        r,Q,nw,b,ms=dlat.run(kind,Nt,Ns,g,stag,M=13,seeds=2); D=Q*(r-1); sig=np.sqrt(sum(.5*(n*x)**2 for (n,m),x in zip(ms,b)))/1.
        out.append((g,round(D,1),round(sig/D,2) if D>0 else None))
    print(kind,"Nt,Ns",Nt,Ns,"waves",nw,"(g, D, rms u'/(omega mu)):",out,flush=True)
