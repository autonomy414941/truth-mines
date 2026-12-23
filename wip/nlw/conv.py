# Grid convergence of the C1+C2 cases found by phase.py
import numpy as np, sys, time
sys.path.insert(0,'.'); f,Kb,idx,tlim=sys.argv[1],sys.argv[2],[int(i) for i in sys.argv[3].split(',')],float(sys.argv[4])
H=np.load(f); T0=time.time(); src=open('phase.py').read(); src=src[:src.index("n=int(n); tot=")]
for i in idx:
    sp_,an_,chi_,ph_,a_,w1,w2,w3=H[i]; print(f"case |c|={sp_:.3f} chi={chi_:.3f} phase={ph_:.2f} K={Kb}")
    for nn in (9,11,13):
        if time.time()-T0>tlim: print("  time limit"); break
        sys.argv=['x','0.3333333333','1','0',Kb,str(nn)]; g={}; exec(src,g); P=g['P']; n=int(nn); g['n']=n
        O=P.ops(np.array([sp_*np.cos(an_),sp_*np.sin(an_),float(Kb),float(Kb)*np.cos(chi_),float(Kb)*np.sin(chi_)])); R=g['reach'](O,np.array([w1,w2,w3]),ph_,chi_)
        if R is None: print(f"  grid {nn}: lam=1 not reached"); continue
        a,T,sg=R; B,rho=T[0],T[4]; z=np.zeros(P.N); e0=np.abs(g['Eh'](O,sg,B,-rho,z,[z]*3,0.)).max()*3; sol=[]
        for q0 in (0.,.15,1.,-1.,-3.,3.,-10.,10.):
            q=g['riccati'](O,sg,B,-rho,np.full(P.N,q0))
            if q is not None and not any(np.allclose(q,x,rtol=1e-3,atol=1e-5) for x in sol):
                fq=np.abs(np.fft.fft2(q.reshape(n,n))); sol.append(q); 
        tl=[max(np.abs(np.fft.fft2(q.reshape(n,n)))[n//2:n//2+2].max(),np.abs(np.fft.fft2(q.reshape(n,n)))[:,n//2:n//2+2].max())/np.abs(np.fft.fft2(q.reshape(n,n))).max() for q in sol]
        print(f"  grid {nn:2d}: slope A={a:.6f} |E|/alpha {e0:.0e} min disc/mean {T[3]:.3f} | q mean/std: "+", ".join(f"{x.mean():.4f}/{x.std():.4f}" for x in sol[:2])+f" | tail of q {[f'{t:.0e}' for t in tl[:2]]}",flush=True)
