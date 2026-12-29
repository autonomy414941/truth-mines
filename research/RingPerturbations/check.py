"""Exact symbol, gauge, polar and nondegenerate horizon tests."""
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path
from sympy import Matrix as M, Rational as R, I, cancel, diag, diff, eye, zeros, symbols, sqrt

base = Path(__file__).resolve().parents[1]
S = run_path(str(base/'TimelikeTubes'/'check.py'))
require, eq = S['require'],S['eq']


def symbols_test():
    order = list(combinations_with_replacement(range(5),2))
    base5 = eye(5)
    basis = []
    for i,j in order:
        b = zeros(5)
        b[i,j]=b[j,i]=1
        basis.append(b)

    def matrix(A):
        return M([[ (e*A*f*A).trace() for e in basis] for f in basis])

    def gauge(k):
        return M(15,5,lambda i,j:
                 k[order[i][0]]*base5[order[i][1],j]+k[order[i][1]]*base5[order[i][0],j])

    def ein(g,k):
        lower = g.inv()
        p = k.dot(g*k)
        cols=[]
        for e in basis:
            j = e*g*k
            r = p*e-k*j.T-j*k.T+(g*e).trace()*k*k.T
            b = g*(r-lower*(g*r).trace()/2)*g
            cols.append(M([(f*b).trace() for f in basis]))
        return M.hstack(*cols)

    g = diag(-1,1,1,1,1)
    xi = M([-1,1,0,0,0])
    d = M(5,5,lambda i,j: (i+2)*(j+2)+int(i==j))
    for k,nphys in [(xi,5),(xi+base5[:,0],0),(-base5[:,0],0)]:
        K = gauge(k)
        E = ein(g,k)
        require(E==E.T and E*K==zeros(15,5),'symmetry and gauge kernel')
        require(E.rank()==10-nphys,'unfixed rank')
        for pos in [eye(5),d,d.inv()]:
            J = K.T*matrix(pos)
            B = E+J.T*J
            W = B.nullspace()
            require(len(W)==nphys and B==B.T,'gauge rank')
            if nphys:
                w = M.hstack(*W)
                require(E*w==zeros(15,nphys) and J*w==zeros(5,nphys),'joint kernel')
                # Differentiate on representatives with nonzero gauge components.
                # g is an inverse metric throughout.
                t=symbols('t')
                gh=g+t*base5[:,0]*base5[:,0].T
                Jh=K.T*matrix(pos+t*eye(5))
                E1=(ein(gh,k)+Jh.T*Jh).diff(t).subs(t,0)
                scr=M.vstack(*(w.row(j) for j,(i,_) in enumerate(order) if i>=2))
                gram=scr.T*diag(1,2,2,1,2,1)*scr
                require(w.T*E1*w==gram and gram.det()>0,'differentiated kernel')
    print('Gauge kernel and projected derivatives in 3 positive metrics, 3 causal types')


def bolt():
    a,b,n,l,x,y,G,A,B,H = [S[r] for r in 'a b n l x y G A B H'.split()]
    # Ring scale R^2=2. Use a rational square root of b/a.
    rows=0
    for a0,R0 in [(R(1,3),R(99,100)),(R(2,5),R(3,4)),(R(3,4),R(1,2))]:
        b0=a0*R0**2
        d=1-a0*b0
        D=(1-a0*a0)*(1-b0*b0)
        h=R0*(1+a0*a0)/(a0+b0)
        Om=(1-a0)*(1-b0)/(2*sqrt(D))
        L=M([1,h*Om,Om])
        gradients=[]
        for x0 in [0,R(1,3),R(-1,2)]:
            def V(t):
                return cancel(t.subs({l:a0+b0,n:a0*b0,x:x0}))
            hp,hm=V(H(x,y)),V(H(y,x))
            J=V(l*(x-y)*(1-x*x)*(1-y*y)
                *(1+l*l-n*n+2*(x+y)*l*n-x*y*n*(1-l*l-n*n)))*a0*R0
            xy=V(G(x)*A(y)+G(y)*B(x))
            yx=V(G(y)*A(x)+G(x)*B(y))
            factor=-2*(a0+b0)*sqrt(D)/hm
            of=factor*V((1-x*x)*y)*a0*R0
            os=factor*V((1+y)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y))/(1-l+n))
            pref=2*hp/((x0-y)**2*d**2)
            shift=M([1,of,os])
            orbit=(-hm/hp*shift*shift.T+
                   pref/(hp*hm)*M([[0,0,0],[0,yx,-J],[0,-J,-xy]]))
            at={y:-1/a0}
            for entry in orbit.subs(at)*L:
                eq(entry,0,'kernel at the bolt')
            g1=cancel((L.T*orbit.diff(y).subs(at)*L)[0])
            normal=cancel((-pref/V(G(y)).diff(y)).subs(at))
            require(g1<0 and normal>0,'normal signs')
            gradients.append(cancel(-g1/(4*normal)))
            rows+=1
        require(len(set(gradients))==1,'common surface gravity')
    print('Horizon time, shift and common polar angle at',rows,'subextremal points')


def polar():
    # The adjoint norm and the transformed Einstein pairing are different.
    for rank in [1,2]:
        z=M([1+2*I,2-I,3,4*I,5-I])
        a=diag(I,1,1,1,1)
        r=diag(-1,1,1,1,1)
        if rank==1:
            require(a*z.conjugate()==r*(a*z).conjugate(),'reflection')
        else:
            e=z*z.T
            require(a*e.conjugate()*a==r*(a*e*a).conjugate()*r,'two indices')
    print('Polar conjugation tested in both tensor degrees')


if __name__=='__main__':
    symbols_test()
    polar()
    bolt()
