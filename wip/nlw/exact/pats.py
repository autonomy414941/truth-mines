import sys; sys.path.insert(0,'../bl'); import dlat,pickle,numpy as np,time
out={}; t0=time.time(); sel=sys.argv[1]
for Nt,Ns in ([(2,3),(2,4),(3,3)] if sel=='a' else [(3,4),(2,2),(4,4)]):
    for g in (.35,.5,.65,.8):
        try:
            r,Q,nw,b,ms=dlat.run('hex',Nt,Ns,g,False,M=16,seeds=2); D=Q*(r-1); us=.5*np.sqrt(sum((n*v)**2/2 for (n,s),v in zip(ms,b))); out[(Nt,Ns,g)]=dict(r=r,Q=Q,D=D,b=b,ms=ms,merit=us/(D/2))
            print(Nt,Ns,g,f"ratio {r:.2f} Q {Q:.2f} D {D:.2f} rms u'/(om mu) {us/(D/2):.2f} [{time.time()-t0:.0f}s]",flush=True)
        except Exception as ex: print(Nt,Ns,g,'fail',ex)
        pickle.dump(out,open(f'pats_{sel}.pkl','wb'))
