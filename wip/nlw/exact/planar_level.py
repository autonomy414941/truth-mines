# smallest residual of the wave-free flow on the grids used by rs.py: the level that a run with waves has to beat.
# usage: planar_level.py alpha deps L,M,h0,h1 mu~1,mu~2,...
import sys; sys.path.insert(0,'.')
from ramp import *
al,deps=map(float,sys.argv[1:3]); L,M,h0,h1=map(float,sys.argv[3].split(',')); c=consts(al,0.); ep=c['epc']-deps; c=consts(al,ep)
for mt in map(float,sys.argv[4].split(',')):
    mu=c['g1']**2*mt; de=(c['sl']/2)*deps/mu; sp=Spl(1+de*np.asarray(brk(min(L,.93/de),M,h0,h1),float)); geo=Trav(1,1); best=(9e9,)
    P=Prob(geo,sp,dict(al=al,ep=ep,om=1.,Kx=1.,Ky=1.,unit=de,nu=0.,outer=.05,oslope=c['g1']/2,sonic=5.,fix1=5.),free=(),Wb=.3)
    for nu0 in (.5,1.,3.):
        Tm,_=mean_theta(al,ep,de,nu0*max(1.,mt),sp.X); V=np.zeros((len(sp.X),geo.nm)); V[:,geo.idx[(0,0,0)]]=Tm; C,r=P.solve(sp.fit(V),it=80,lam=1e-4,verbose=False,stall=1e-4,tmax=8); U=-(sp.ev(C,1)[:,0]*sp.X)/(1-ep*sp.ev(C,0)[:,0])/c['qs']; best=min(best,(r,nu0,float(U[0]),float(U[-1]),float(1-ep*sp.ev(C,0,at=1.)[0,0])))
    print("mu~ %.2f mu %.3f: planar level / mu^1.5 = %.3f (start nu %.1f), q/q_s at the outer and inner end %.2f %.2f, e(1) %.3f"%(mt,mu,best[0]/mu**1.5,*best[1:]),flush=True)
