"""Finite-volume tests of the harmonic and hard coordinates in four dimensions."""
from itertools import combinations, product
from math import pi
import numpy as np
from scipy.linalg import block_diag, null_space
from stencil import (E, D, ONE, check, qmul, adj, expq, gauge, energy, fresh)

I3 = np.eye(3)
axes = list(combinations(D,2))


def rot(u):
    return np.stack([qmul(qmul(u,np.r_[0.,v]),adj(u))[...,1:] for v in I3],axis=-1)


def dexp(z):
    # Left trivialization d exp(z) exp(-z).
    r = np.linalg.norm(z,axis=-1)
    c = np.cross(z[...,None,:],I3).swapaxes(-1,-2)
    w = np.divide(1.-np.sinc(2*r/pi),r*r,out=np.full(r.shape,2./3),where=r>.000001)
    return I3+(np.sinc(r/pi)**2)[...,None,None]*c+w[...,None,None]*(c@c)


def shifts(n):
    r = np.array(list(product(range(n),repeat=4)))
    return r, 2*pi*r/n


def scalar(p):
    return np.square(2*np.sin(p/2)).sum(axis=-1)


def seam(n,s,t):
    q = fresh(n)
    for i,a in enumerate([np.array([0.,1.,0.,0.]),np.array([0.,0.,1.,0.]),s*ONE,t*ONE]):
        q[np.indices((n,)*4)[i]==n-1,i,:]=a
    return q


def adjoint(u):
    n = u.shape[0]
    V = n**4
    cells,_ = shifts(n)
    def J(ix):
        return slice(3*ix,3*ix+3)
    idx = lambda x: int(np.ravel_multi_index(tuple(x%n), (n,)*4))
    go = rot(u.reshape(V,4,4))
    grad = np.zeros((12*V,3*V))
    curl = np.zeros((18*V,12*V))
    for x,y in enumerate(cells):
        for i in D:
            grad[J(4*x+i),J(x)]+=I3
            grad[J(4*x+i),J(idx(y+E[i]))]-=go[x,i]
        for k,(i,j) in enumerate(axes):
            p = J(6*x+k)
            curl[p,J(4*x+i)]+=I3
            curl[p,J(4*idx(y+E[i])+j)]+=go[x,i]
            curl[p,J(4*idx(y+E[j])+i)]-=go[x,j]
            curl[p,J(4*x+j)]-=I3
    return grad,curl


def direct():
    n=2
    V=n**4
    _,p=shifts(n)
    slope = np.array([.49,-.28,.15,.22])*pi
    u0 = fresh(n)
    a = slope[:,None]*I3[0]
    u = qmul(u0,expq(a/n))
    d0,_ = adjoint(u0)
    d,l = adjoint(u)
    check(np.linalg.norm(l@d)<1.e-11,'flat curl and gauge null')
    hard = null_space(np.column_stack([d0,np.tile(np.eye(12),(V,1))]).T)
    T = np.tile(block_diag(*dexp(a/n)/n),(V,1))
    P = l@hard
    H = P.T@P
    JD = np.column_stack([d[:,3:],T,hard])
    logvol = np.linalg.slogdet(JD)[1]-.5*np.linalg.slogdet(H)[1]
    theory = 6*np.log(n)+2*np.log(np.sinc(slope/n/pi)).sum()
    for q in [0,2,-2]:
        theory -= np.log(scalar(p[1:]+q*slope/n)).sum()
    print('rooted log volume including harmonic sinc',logvol,theory)
    check(abs(logvol-theory)<1.e-10,'rooted Jacobian times Gaussian determinant')
    iso = null_space(np.tile(I3,(1,V)))
    bad = np.linalg.slogdet(np.column_stack([d@iso,T,hard]))[1]-.5*np.linalg.slogdet(H)[1]
    check(abs(bad-logvol-1.5*np.log(V))<1.e-10,'missing root correction')
    print('log error from replacing rooted gauges by mean zero',bad-logvol)
    rng = np.random.default_rng(411)
    y = hard@rng.normal(size=hard.shape[1])
    z = y.reshape((n,)*4+(4,3))
    def logjac(t):
        v = expq(t*z)
        d1,_ = adjoint(qmul(v,u))
        T1 = block_diag(*rot(v.reshape(-1,4)))@T
        W = block_diag(*dexp((t*z).reshape(-1,3)))@hard
        ans = np.linalg.slogdet(np.column_stack([d1[:,3:],T1,W]))[1]
        b = np.linalg.slogdet(np.column_stack([d1@iso,T1,W]))[1]
        check(abs(b-ans-1.5*np.log(V))<1.e-10,'root correction away from a flat')
        return ans
    jac = logjac(0)
    coeff=[]
    for t in [.002,.001,.0005]:
        coeff.append((logjac(t)-jac)/t**2)
    print('quadratic quotient on the mean free slice',coeff)
    check(abs(coeff[-1]-coeff[-2])<.04,'translation kills the Jacobian slope')
    for s,t in product([1.,-1.],repeat=2):
        u = seam(n,s,t)
        d,l = adjoint(u)
        check(np.linalg.norm(l@d)<1.e-11,'twisted flat gauge null')
        check(np.linalg.matrix_rank(d)==3*V,'discrete twisted stabilizer')
        normal = null_space(d.T)
        P = l@normal
        G = .5*(np.linalg.slogdet(d.T@d)[1]-np.linalg.slogdet(P.T@P)[1])
        exact = -sum(np.log(scalar(p+pi*h/n)).sum() for h in (E[0],E[1],E[0]+E[1]))
        check(abs(G-exact)<1.e-10,'twisted volume by full real matrices')
        check(abs(energy(u)-2*n**2)<1.e-10,'one center sheet')
    print('all four twisted orbits, log volume',G)


def ratios():
    # Direct lower angle and scalar ratio tests on 4D momenta in chunks.
    for n in [4,8,16,24]:
        k,_=shifts(n)
        p=2*pi*((k[1:]+n//2)%n-n//2)/n
        h=np.exp(1j*p)-1.
        x=-(pi+.16)*np.sign(p)
        g=np.exp(1j*(p+x/n))-1.
        s=scalar(p)
        r0=np.min(np.sum((h.conj()*g).real,axis=1)/s)
        r1=np.min(scalar(p+x/n)/s)
        print('n, projected and shifted lower ratio',n,r0,r1)
        check(r0>.43 and r1>.21,'nonzero-mode gap on enlarged angular box')
        # Wrong branch: adding an entire adjoint period brings a nonzero
        # label to zero, so there is no uniform complement there.
        check(scalar((-2*pi*E[0]+2*pi*E[0])/n)==0,'full angular period foil')


def constant():
    rng = np.random.default_rng(178)
    for n in [3,4,9]:
        a = rng.normal(size=(4,3))*.37
        v = np.sinc(np.linalg.norm(a,axis=1)[:,None]/(n*pi))*a
        expect = 2*sum(np.linalg.norm(np.cross(v[i],v[j]))**2 for i,j in axes)
        u = qmul(fresh(n),expq(a/n))
        check(abs(energy(u)-expect)<1.e-11,'sine chart has exact quartic')
        g = expq(rng.normal(size=(n,)*4+(3,)))
        check(abs(energy(gauge(u,g))-expect)<2.e-11,'gauge restoration')
        # Mean-free increments give zero first variation even at nonflat a.
        z=rng.normal(size=(n,)*4+(4,3))
        z-=z.mean(axis=(0,1,2,3))
        d=1.e-6
        v1=energy(qmul(expq(d*z),u))
        v2=energy(qmul(expq(-d*z),u))
        check(abs(v1-v2)<2.e-12,'hard first variation')
        print('constant-link and mean-free tests', n,expect,(v1-v2)/d)


if __name__=='__main__':
    direct()
    constant()
    ratios()
