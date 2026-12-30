"""Sampled real prefactors versus three omitted values.

These numerical diagnostics stress the analytic tests. None of the inputs
is a measurement of a Wilson string tension. Use mpmath and NumPy.
"""

from fractions import Fraction as F
import mpmath as mp
import numpy as np

mp.mp.dps = 125
p = mp.mpf(102)/121
c = 11/(3*mp.pi**2)
sig,nu = mp.mpf(1),mp.mpf(1)
lam = sig*p*mp.pi/4

def check(ok,*args):
    if not ok:
        raise ArithmeticError(args)

def close(u,v,eps='1e-75'):
    check(abs(u-v)<mp.mpf(eps)*(1+abs(u)+abs(v)),u,v)

def critical(m):
    a = ((2*m-3)*nu*mp.beta(m-mp.mpf('1.5'),mp.mpf('1.5'))
          /((2*m-2)*lam*mp.beta(m-1,1)))
    J = a**(2*m-3)*nu*mp.beta(m-mp.mpf('1.5'),mp.mpf('1.5'))/((2*m-2)*mp.pi)
    return a,J,(J/sig)**(1/mp.mpf(2*m-2))

def inverse_t(row):
    m=len(row)
    # sum v_i/a_i^(m-1) = 1 and lower powers vanish
    return mp.matrix([1/mp.fprod([1/row[i]-1/row[j] for j in range(m)
                                  if j!=i]) for i in range(m)])

def jclosed(row):
    m=len(row)
    v=inverse_t(row)
    for k in range(m):
        close(sum(v[i]/row[i]**k for i in range(m)),int(k==m-1),'1e-65')
    def h(x):
        return nu+sig*p/2*x*mp.log(x)
    D=mp.matrix([[(h(x)+h(y))/(x+y) for x in row] for y in row])
    return (v.T*D*v)[0]

def jint(row):
    m=len(row)
    return 2/mp.pi*mp.quad(lambda y:
        y**(2*m-4)*(nu-lam*y)/mp.fprod(1+(y/u)**2 for u in row),
        [0,nu/lam,mp.inf])

def optimization():
    rg=np.random.default_rng(48107)
    for m in range(2,9):
        a,J,K=critical(m)
        close(jint([a]*m),J)
        for i in range(2):
            row=[a*mp.exp(t) for t in (.03 if i==0 else 1)*rg.normal(size=m)]
            q=jclosed(row)
            close(q,jint(row),'1e-55')
            h=mp.fprod(1+(nu/lam/u)**2 for u in row)**(1/mp.mpf(m))
            r=nu/lam/mp.sqrt(h-1)
            eq=jint([r]*m)
            check(q<=eq<=J)
        # Log convexity changes to concavity exactly at y=nu/lam.
        x=np.exp(rg.uniform(-5,5,size=(4000,m)))
        h=np.mean(np.log1p(x*x),axis=1)
        for t in [.02,.81,1.01,4.,88.]:
            diff=np.mean(np.log1p(t*x*x),axis=1)-np.log1p(t*np.expm1(h))
            check(np.min(diff*(1-t))>=-2.e-12)
        print("m",m,"optimal common a",mp.nstr(a,10),"critical K",mp.nstr(K,10))
    # Fractional powers matter here.
    check(1-F(1,6)<F(102,121)<1-F(1,8))

def area(T,w):
    return w*(1+(p*mp.log(T)-mp.log(w))/(2*T))**p

def pick(g,t):
    return mp.matrix([[(v+w)/(a+b) for v,a in zip(g,t)] for w,b in zip(g,t)])

def pivot(M):
    return mp.det(M)/mp.det(M[:-1,:-1])

def zeta(W,r):
    return W-r*r/W

def chiral(T,row,R,nodes0=True,shift=0,cap=False):
    # log comparison target, exponential prefactors represented additively.
    V=T*mp.log(T)
    w=[V*a for a in row]
    r=R
    if nodes0:
        r*=1-1/T
    s=[zeta(u,r) for u in w]
    if cap:
        D=T**3/2
        s=[t/(1-t*t/D**2) for t in s]
    g=[sig*area(T,u)-nu*mp.log(area(T,u))+shift for u in w]
    if nodes0:
        # exponentially accurate in T for all these nodes
        g=[v-2*u/T**p-mp.log(8) for u,v in zip(w,g)]
    M=pick(g,s)
    if nodes0:
        # distant interpolation at z=0, Schur complement to exp accuracy
        M-=mp.ones(len(s))*4*mp.log(4/c)/T**p
    return M

def critical_tests():
    mp.mp.dps=865
    for m in [2,3,4,5,7]:
        a,J,K=critical(m)
        row=[a*(1+mp.mpf(i-(m-1)/2)*mp.mpf('.035')) for i in range(m)]
        v=inverse_t(row)
        q=jclosed(row)
        check(q>J*.95,q/J)
        K0=(q/sig)**(1/mp.mpf(2*m-2))
        # slope on the last new direction
        T=mp.exp(1500)
        for shift in [0.,1.,-1.]:
            for e in ['.95','1.05']:
                K1=K0*mp.mpf(e)
                R=K1*T**(1-1/mp.mpf(2*m-2))*mp.log(T)
                for nodes0 in [True,False]:
                    M=chiral(T,row,R,nodes0,shift,not nodes0)
                    target=sig*K1**(2*m-2)-q
                    have=T*(v.T*M*v)[0]
                    def offset(u):
                        return (nu*mp.log(u*mp.log(T))+nodes0*mp.log(8)-shift)/mp.log(T)
                    tail=mp.matrix([[(offset(x)+offset(y))/(x+y) for x in row]
                                    for y in row])
                    corrected=target-(v.T*tail*v)[0]
                    check(abs(have-corrected)<J*mp.mpf('1e-36'),m,mp.nstr((have-corrected)/J))
                    check(abs(have-target)<J*.1,m,mp.nstr(have/J),mp.nstr(target/J))
                    check((pivot(M)>0)==(e=='1.05'),m,shift,e,nodes0)
        print("last signed pivot and constant offsets tested",m)
    # Very late reversal in the four-sample test at R=T^p.
    for m in [4,5]:
        a,J,K=critical(m)
        row=[a*mp.mpf(z) for z in (['.6','.85','1.2','1.45'] if m==4 else
                                     ['.6','.8','1','1.2','1.45'])]
        signs=[]
        for s in [50,250,1000,2300]:
            with mp.workdps(int(s*.65+95)):
                T=mp.exp(s); R=T**(mp.mpf(102)/121)
                row2=[mp.mpf(str(u)) for u in row]
                M=chiral(T,row2,R)
                signs.append(int(mp.sign(pivot(M))))
        check(signs==([-1,-1,1,1] if m==4 else [-1,-1,-1,-1]),signs)
        print("one-loop pivot signs at log T = 50,250,1000,2300",m,signs)

def coalescence():
    # Stress the uniformity over the sample placement. The real data can be
    # much closer than the scale of a stable floating-point eigenvalue test.
    with mp.workdps(600):
        T=mp.exp(360)
        for m in [3,4,5]:
            a,J,K=critical(m)
            R=mp.mpf('1.12')*K*T**(1-1/mp.mpf(2*m-2))*mp.log(T)
            for center in [R/(T*mp.log(T)),a,T**2/(2*mp.log(T))]:
                row=[center*(1+(i+1)*mp.mpf('1e-23')) for i in range(m)]
                H=chiral(T,row,R)
                check(all(mp.det(H[:i,:i])>0 for i in range(1,m+1)),m,center)
            row=[a*T**i/mp.log(T) for i in range(3)]+[a*mp.mpf(2+j)
                                                        for j in range(m-3)]
            if all(x*T*mp.log(T)>R for x in row):
                M=chiral(T,row,R)
                check(all(mp.det(M[:i,:i])>0 for i in range(1,m+1)),m)
    print("coalescing nodes and unequal scales tested in high precision")

def contour():
    # Numerical residue identity with both a positive cut and a remote arc.
    mp.mp.dps=58
    M=mp.mpf(2000)
    r=mp.mpf(13)
    def h(t):
        W=(t+mp.sqrt(t*t+4*r*r))/2
        return W*(1-mp.log(W)/100)**p-mp.log(W)-2*W/60
    for v in [mp.matrix([2,-1,3,1]),mp.matrix([-3,1,4,-2])]:
        s=[mp.mpf(k) for k in [1,23,61,410]]
        def F(z):
            return sum(v[i]/(t-z) for i,t in enumerate(s))
        L=(v.T*pick([h(t) for t in s],s)*v)[0]
        line=2/mp.pi*mp.quad(lambda y:mp.re(h(1j*y))*abs(F(1j*y))**2,
                                                   [0,2*r,60,410,M])
        def fn(theta):
            z=M*mp.exp(1j*theta)
            return -mp.re(z*h(z)*F(z)*F(-z))/mp.pi
        arc=mp.quad(fn,[-mp.pi/2,0,mp.pi/2])
        close(line+arc,L,'1e-43')
    # Numerator sign mistakes at iy cost the decisive semicircle moment.
    for k in range(7):
        def u(x):
            a,b=0,1
            for _ in range(k):
                a,b=b,x*b-a
            return b
        close(mp.quad(lambda x: mp.sqrt(4-x*x)*u(x)**2,[-2,0,2])/(2*mp.pi),1,'1e-43')
    print("arc signs, branch cut and semicircle minimum checked")

if __name__=='__main__':
    optimization()
    critical_tests()
    coalescence()
    contour()
