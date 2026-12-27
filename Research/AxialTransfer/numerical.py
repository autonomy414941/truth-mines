"""Compare signed horizon fields, mixed-channel cancellation and a second grid."""
import numpy as np
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

def profiles(v):
    t=np.log(v)
    C=np.zeros((len(v),4))
    A=C.copy()
    terms=[(0,2,1,0),(1,2,0,-3.2j),(2,0,0,1),
           (3,1.3,-1j,0),(3,np.sqrt(5),.25,0),
           (3,.7,0,-.8j),(3,np.sqrt(3),0,-1)]
    for k,w,u,z in terms:
        a=1j*w
        coef=((a*a-1)*z+a*(a*a-4)*u)*np.exp(a*t)
        C[:,k]+=coef.real
        A[:,k]+=((3-a)*coef).real
    return C*8/15,A/30,A/120

def observed(dat):
    v=dat[:,0]
    f=dat[:,1:]
    h=v[1]-v[0]
    # Differentiate on a fixed physical rather than fixed grid spacing.
    j=round(2/h)
    assert abs(j*h-2)<1e-9
    sub=lambda k: np.roll(f,k*j,axis=0)
    d1=(8*(sub(-1)-sub(1))+sub(2)-sub(-2))/(24)
    d2=(-sub(-2)+16*sub(-1)-30*f+16*sub(1)-sub(2))/(48)
    return (f*v[:,None]**3, -d1*v[:,None]**4/16,
            (4*d2-d1)*v[:,None]**4/64)

def compare(dt):
    v=dt[:,0]
    pred=profiles(v)
    obs=observed(dt)
    def mag(x):
        return np.sqrt(np.sum(x*x/v[keep,None],axis=0))
    for lo in (120,240,480):
        keep=(v>=lo)&(v<=2*lo)
        for name,sol,pre in zip(('master','shear','curvature'),obs,pred):
            rel=mag((sol-pre)[keep])/mag(pre[keep])
            null=mag(sol[keep,:2].sum(axis=1)[:,None])[0]/mag(pre[keep])[0]
            print(f'{lo:3d}-{2*lo:3d} {name:9s}  {rel}  pair={null:.7f}')
            if lo==480:
                assert max(rel)<.16 and null<.04
    return obs

def main(files):
    np.set_printoptions(precision=6,suppress=True)
    records=[np.loadtxt(f) for f in files]
    obs=[compare(dt) for dt in records]
    inds=[np.searchsorted(dt[:,0],np.arange(480,961)) for dt in records]
    for f,g in zip(*obs):
        a=f[inds[0]]
        b=g[inds[1]]
        print("grid relative L2 difference",np.linalg.norm(a-b)/np.linalg.norm(b))
        assert np.linalg.norm(a-b)/np.linalg.norm(b)<.015

if __name__=="__main__":
    if len(sys.argv)>1:
        main(sys.argv[1:])
    else:
        with TemporaryDirectory() as directory:
            path=Path(directory)
            run(["c++","-std=c++17","-O3",str(Path(__file__).with_name("evolve.cpp")),"-o",str(path/"evo")], check=True)
            files=[]
            for n in (8,12):
                files.append(path/f"e{n}.dat")
                with files[-1].open("w") as dest:
                    run([str(path/"evo"),str(n),"1000"],stdout=dest,check=True)
            main(files)
