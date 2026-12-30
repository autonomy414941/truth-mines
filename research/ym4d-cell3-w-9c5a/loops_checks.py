"""Counterexamples and numerical controls for soft terminal modes at fixed order."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial as fac, comb
import numpy as np
from scipy.linalg import block_diag
from stencil import (ONE, E, adj, average, check, energy, expq, fresh,
                     gauge, move, noise_cost, qmul, unit)
from jets_checks import res, one_step, test_form, precision
from flux_checks import dagger
from gaussian_checks import symbol

pairs = list(combinations(range(4), 2))


def kernel():
    # Single block modulo a tree. Verify the actual rank and pencil roots
    # for unshifted, charged axial and obliquely shifted Bloch sectors.
    for q in [np.zeros(4),np.array([.47,0.,0.,0.]),np.array([.7,-.01,1.1,2.1])]:
        ps, full, _ = one_step(q)
        I = np.kron(np.exp(1j*res@ps.T)/4.,np.eye(4))
        free = np.ones(64,bool)
        for x in res:
            if any(x):
                d = max(i for i,j in enumerate(x) if j)
                free[4*np.dot(x-E[d],[8,4,2,1])+d] = False
        Q = dagger(I)[:,free]
        W = dagger(Q)@block_diag(*(test_form(p,'curl') for p in ps))@Q
        C = np.hstack(full)@Q
        h = np.exp(1j*q)-1.
        if abs(h).sum()==0:
            U = np.eye(4)
        else:
            U = h[:,None]/np.linalg.norm(h)
        a,R = np.linalg.eigh(W)
        R = R[:,a<1.e-9]
        check(R.shape[1]==U.shape[1],'nullity on the free tree')
        R = R@np.linalg.inv(dagger(U)@C@R)
        check(abs(C@R-U).max()<1.e-10,'closed modes have prescribed velocities')
        X = np.linalg.svd(dagger(U)@C,full_matrices=True)[2][U.shape[1]:].conj().T
        hard = X@np.linalg.inv(dagger(X)@W@X)@dagger(X)
        A = C@hard@dagger(C)
        if len(U.T)<4:
            h0,_ = symbol(q,2,gamma=1.e30)
            check(abs(A-np.linalg.pinv(precision(h0,q),rcond=1.e-11)).max()<1.e-10,
                  'hard root from alias covariance')
        else:
            check(abs(A).max()<1.e-10,'no hard roots at p=0')
        for v in [.5, 8., 1000.]:
            ans = v*R@dagger(R)+hard-hard@dagger(C)@np.linalg.solve(
                v*np.eye(4)+A,C@hard)
            check(abs(ans-np.linalg.inv(W+dagger(C)@C/v)).max()<2.e-6,
                  'pencil splits into linear and bounded parts')
        print('q, nullity, nonnegative roots',q,len(U.T),np.linalg.eigvalsh(A).round(8))


def exchange():
    # In a single periodic 2^4 block use the actual tree lift and compute
    # every symmetric polarization of its quadratic plaquette coefficient.
    xs = list(np.ndindex(2,2,2,2))
    ids = {x:i for i,x in enumerate(xs)}
    ix = lambda x,j: 4*ids[tuple(np.asarray(x)%2)]+j
    lines = [[(ix(x,i),1),(ix(x+E[i],j),1),(ix(x+E[j],i),-1),(ix(x,j),-1)]
             for x in xs for i,j in pairs]
    M = np.zeros((len(lines),64))
    for r,line in enumerate(lines):
        for d,s in line:
            M[r,d]+=s
    # A linear site potential xi(x)=x.h/2 kills every internal tree edge.
    R = np.array([x[i]*E[i] for x in xs for i in range(4)])
    C = np.tile(np.eye(4),(1,16))/8
    check(abs(C@R-np.eye(4)).max()<1.e-12,'soft unit normalization')
    check(abs(M@R).max()==0.,'zero curvature for lifted constant tangent')
    fixed = np.zeros(64,bool)
    for x in xs[1:]:
        d = max(i for i,j in enumerate(x) if j)
        fixed[ix(x-E[d],d)] = True
    hard = np.linalg.svd(np.vstack([C,np.eye(64)[fixed]]))[2][19:].T
    F = M@hard
    check(np.linalg.matrix_rank(F)==45,'hard plaquette rank')
    Ph = np.eye(len(lines))-F@np.linalg.pinv(F)
    modes = np.kron(R,np.eye(3)).reshape(64,3,12).transpose(0,2,1)
    Z = np.zeros((len(lines),12,12,3))
    desired = np.zeros_like(Z)
    G = np.eye(12).reshape(4,3,12).transpose(0,2,1)
    for r,line in enumerate(lines):
        for (i,s),(j,t) in combinations(line,2):
            Z[r]+=s*t*np.cross(modes[i,:,None,:],modes[j,None,:,:])
        i,j = pairs[r%6]
        desired[r] = .5*np.cross(G[i,:,None,:],G[j,None,:,:])
    sym = lambda T: (T+T.swapaxes(1,2))/2
    Z = sym(Z)
    reduced = np.einsum('rs,sabc->rabc',Ph,Z)
    check(abs(reduced-sym(desired)).max()<1.e-12,'quartic after cubic exchange')
    def wick(T):
        return float(.5*(np.einsum('raac,rbbc',T,T)+2*np.sum(T*T)))
    check(abs(wick(reduced)-72)<1.e-10,'actual block quartic')
    check(wick(Z)>2*wick(reduced),'dropping cubic exchange gives a wrong leading term')
    print('unadjusted quartic, exchange subtraction, adjusted quartic',
          wick(Z),wick(Z)-wick(reduced),wick(reduced))


def nonlinear():
    # Exact centered path integrals on two nested, nontrivial periodic grids.
    rng = np.random.default_rng(9435)
    L,m = 2,4
    g = rng.normal(size=(L*m,)*4+(3,))
    a = rng.normal(size=(4,3))
    z = 2*L**4*sum(np.linalg.norm(np.cross(a[i],a[j]))**2 for i,j in pairs)
    for t in [0.,.41]:
        eta = 1.e-3
        h = a.copy()
        if t:
            h[:,1:]=0.
        b = h*eta/m
        b[0,0]+=t/m
        u = gauge(qmul(fresh(L*m),expq(b)),expq(eta*g))
        bare = energy(u)/eta**4
        check(abs(bare-(0. if t else z))<5.e-7*z,'harmonic nonlinear energy')
        for j in range(2):
            y = average(u)
            u = unit(y)
            check(noise_cost(y,u)<1.e-24,'exact earlier centered alignment')
        v = np.zeros((4,3))
        v[0,0]=t
        y = qmul(u,adj(expq(v)))[...,1:]/eta
        xi = g[::m,::m,::m,::m]
        r = expq(v)
        dxi = np.stack([qmul(qmul(r[j],np.concatenate(
            [np.zeros_like(xi[...,:1]),move(xi,j)],axis=-1)),adj(r[j]))[...,1:]
            for j in range(4)],axis=-2)
        err = abs(y-(h+xi[...,None,:]-dxi)).max()
        print('two steps, angle, scaled action, tangent error',t,bare,err)
        check(err<.025,'soft velocities at the retained roots')


def connected():
    # Ordered eigenvalues of the real Wishart(4,3) matrix are x,x+y,x+y+z.
    # The Vandermonde density in spacings is proportional to
    # yz(y+z) exp(-(3x+2y+z)/2). Integrate each moment over positive spacings.
    p = {(2,0,0):6,(1,1,0):8,(1,0,1):4,(0,2,0):2,(0,1,1):2}
    def avg(i,j,k):
        return (fac(i)*Fraction(2,3)**i*fac(j+1)*fac(k+1)*2**k*
                Fraction((j+2)+2*(k+2),6))
    M,C = [1],[0]
    w = {(0,0,0):1}
    for n in range(1,37):
        out = defaultdict(int)
        for a,v in w.items():
            for b,t in p.items():
                out[tuple(x+y for x,y in zip(a,b))]+=v*t
        w = out
        m = sum(t*avg(*a) for a,t in w.items())
        c = m-sum(comb(n-1,k-1)*C[k]*M[n-k] for k in range(1,n))
        if n in [1,2,3,4,6,10,20,36]:
            print('order, cumulant/moment, root growth',n,float(c/m),
                  float(c/fac(n)**2)**(1/n))
        check(c>0 and c.denominator==1,'positive connected moment')
        if n>=5:
            check(c>=m/n,'factorial lower bound')
        M.append(m)
        C.append(c)
    check(M[1:4]==[72,9504,2004480] and C[2]==4320,'first moments')
    check(M[2]<2*M[1]**2,'naive factorial-normalized log convexity fails initially')
    check(C[4]!=M[4],'vacuum disconnected terms must cancel')


def rational():
    # Deliberately tune a numerator to defeat any pointwise conclusion at
    # a prescribed precision. Check the leading coefficient and lower bound
    # from interpolation and from derivatives at the exceptional point.
    nodes = [Fraction(j,20) for j in range(1,10)]
    def poly(roots,lead=1):
        out = [Fraction(lead)]
        for x in roots:
            out = [u-v*x for u,v in zip([0]+out,out+[0])]
        return out
    def ev(p,x):
        return sum(a*x**i for i,a in enumerate(p))
    pol = poly(nodes[:-1],-72)
    x0 = nodes[3]
    for B in [10,10000,10**10]:
        den = poly([0,-Fraction(1,B),-Fraction(1,2)]*2)
        val = [ev(pol,x)/ev(den,x) for x in nodes]
        check(val[3]==0,'exceptional point foil')
        # Eighth forward difference on nine equidistant points.
        diff = sum((-1)**i*comb(8,i)*val[i]*ev(den,x) for i,x in enumerate(nodes))
        check(diff*20**8==-72*fac(8),'top term survives tuning')
        check(max(map(abs,val))>=Fraction(72*fac(8),20**8*2**8),'lower bound from fixed probes')
        # Denominator positive. Reconstruct the leading coefficient using
        # the jet of the ratio at the exception.
        R = []
        for j in range(9):
            # Direct Taylor coefficients of a polynomial at x0.
            coeff = lambda pol,k: sum(c*comb(i,k)*x0**(i-k)
                     for i,c in enumerate(pol) if i>=k)
            R.append((coeff(pol,j)-sum(coeff(den,i)*R[j-i]
                            for i in range(1,j+1)))/ev(den,x0))
        check(sum(coeff(den,i)*R[8-i] for i in range(9))==-72,'jet certificate')
        print('pencil foil, B, fixed zero, max response',B,val[3],float(max(map(abs,val))))


if __name__=='__main__':
    kernel()
    exchange()
    nonlinear()
    connected()
    rational()
