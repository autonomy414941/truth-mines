import sys; sys.path.insert(0,'.')
from ramp import *
pat=patT(.8,4,4,.8)
for al,mf in ((.01,1.),(.05,1.),(.1,1.),(1/3,1.)):
    nu=2.; P,C,inf=setupT(1,1,al,0.,pat,4,lambda de: brk(min(30,.97/de),20,.7,3),amp=0.,mu_fac=mf,nu=nu); P.free=(); print("al %.3f de %.4f mut %.2f start res %.2e"%(al,inf['de'],inf['mut'],np.sqrt(P.cost(C))))
    for nu in (2.,1.,.5): P.par['nu']=nu; C,r=P.solve(C,it=40,lam=1e-5,verbose=False,stall=1e-3); print("   nu",nu,"res %.2e"%r,summ(P,C))
    X=np.array([.03,.1,.3,.6,.8,.9,.95,1,1.05,1.2,1.5,2,3]); X=X[(X>P.s.br[0])&(X<P.s.br[-1])]; print("   X",X); print("   q/q_s",np.round(-X*P.s.ev(C,1,at=X)[:,0]/inf['qs'],3))
