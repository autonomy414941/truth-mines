"""Pointwise exact tests for the angular no-line argument on a spacetime.

Y has three covector columns on (time,angle,angle). The extra column is
the physical twist. No derivative of a coupling constant is used.
"""
from sympy import Matrix, I, sqrt, cancel, factor, Rational as Q
from itertools import combinations
from screen_determinants import twist_potentials
from infinitesimal_test import s, x, y, l, n, ring, simplify, bracket


def mp_metric(a,b,m):
    A,B=y+a**2,y+b**2
    sigma=A*(1-x)+B*x
    vector=Matrix([1,0,0,a*x,b*(1-x)])
    eta=s.diag(-1,sigma/(4*x*(1-x)),sigma/(4*(A*B-m*y)),A*x,B*(1-x))
    potential=-m/sigma*Matrix([b*x,a*(1-x)])
    return eta+m/sigma*vector*vector.T,potential


def cases():
    for a,b,m in [(2,1,10),(1,1,5),(1,-1,5),(0,1,5),(0,0,5)]:
        yield 'MP(%s,%s)'%(a,b), *mp_metric(a,b,m), {x:Q(9,20),y:128}
    for name,lam,nu in [('ER',Q(1,2),0),('PS',Q(13,18),Q(1,9)),
                         ('PSext',Q(2,3),Q(1,9))]:
        pt={x:-Q(193,200),y:-Q(203,200),l:lam,n:nu}
        yield name,ring,twist_potentials(),pt


def coeffs(g,pot,p,horiz):
    def at(A):
        return simplify(A.subs(p,simultaneous=True))
    i=[0,3,4]
    base=at(g[1:3,1:3])
    G=at(g.extract(i,i))
    b=2/(1+G[0,0]**2) if horiz else 0
    J=Matrix([[b*G[0,j],int(j==1),int(j==2)] for j in (1,2)])
    Y=[simplify(J*at(g.extract(i,i).diff(v))) for v in (x,y)]
    twist=[-at(pot.diff(v)) for v in (x,y)]
    return base,G,Matrix.vstack(*Y),Matrix.vstack(*twist)


def det_comm(base,G,Y,u,c):
    # Order (two base, three fiber, auxiliary positive).
    eta_inv=s.diag(base.inv(),G.inv(),1)
    def matrix(a):
        M=s.zeros(6)
        M[:2,2:5]=-Y.extract([a,a+2],range(3))/2
        M[:2,5]=2*c*u.extract([a,a+2],[0])
        return simplify(eta_inv*(M-M.T))
    K=bracket(matrix(0),matrix(1))
    S=simplify(K*K)
    return cancel(((S*S).trace()-S.trace()**2/4)/16)


def test(name,g,pot,p,horiz):
    base,G,Y,t=coeffs(g,pot,p,horiz)
    inv=simplify(G.inv())
    normal=Y[:2,:]/sqrt(base[0,0])+I*Y[2:,:]/sqrt(base[1,1])
    gram=simplify(normal*inv*normal.T)
    D=cancel(gram.det())
    assert D.is_zero is False
    aug=Y.row_join(t)
    r,r4=Y.rank(),aug.rank()
    K0=det_comm(base,G,Y,t,0)
    assert K0.is_Rational and K0!=0
    print(name,'lift',horiz,'ranks',r,r4,'detGram',D.evalf(6),
          'detK0',K0.evalf(8),flush=True)
    if name=='MP(0,0)':
        assert r==2 and t==s.zeros(4,1)
        return
    assert r==3
    if name not in ('MP(1,1)','MP(1,-1)'):
        assert r4==4
        return
    for idx in combinations(range(4),3):
        V=Y.extract(idx,range(3))
        if cancel(V.det())==0:
            continue
        U=simplify(V.inv()*t.extract(idx,[0]))
        if r4==3:
            assert simplify(Y*U-t)==s.zeros(4,1)
        norm=cancel(U.dot(G*U))
        assert norm<0
        cc=cancel(-1/(16*norm))
        d=det_comm(base,G,Y,t,sqrt(cc))
        assert d.is_Rational and d!=0
        print(' tuned',idx,'c^2',cc.evalf(10),'detK',d.evalf(10),flush=True)
        break


if __name__=='__main__':
    for entry in cases():
        for h in (False,True):
            test(*entry,h)
