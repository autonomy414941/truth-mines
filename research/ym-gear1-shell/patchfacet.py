"""Sharp linear facet Schur form and a rational amplitude witness. python-flint."""
from itertools import combinations,product
from flint import fmpq as Q, fmpq_mat as M, arb, ctx
ctx.prec=160
def cube(n,k):
    return [(x,p) for p in combinations(range(n),k)
            for x in product(range(2),repeat=n) if all(x[i]==0 for i in p)]
def eye(n):
    return M([[int(i==j) for j in range(n)] for i in range(n)])
def diff(n,k):
    a=cube(n,k)
    b=cube(n,k+1)
    B=M(len(b),len(a))
    for t,(x,p) in enumerate(b):
        for j,i in enumerate(p):
            h=p[:j]+p[j+1:]
            B[t,a.index((x,h))]=-(-1)**j
            B[t,a.index((x[:i]+(1,)+x[i+1:],h))]=(-1)**j
    return B
def selection(n,k,i,t):
    c=cube(n,k)
    return M([r for r,(x,p) in zip(eye(len(c)).tolist(),c)
              if i not in p and x[i]==t])
def total(a):return sum(a[1:],a[0])
def sq(x):return (x.transpose()*x)[0,0]
F=list(product(range(4),range(2)))
G=diff(4,1)
d=diff(3,1)
P=[selection(4,2,i,t) for i,t in F]
R=[selection(4,1,i,t) for i,t in F]
T=(eye(12)+d.transpose()*d).inv()
J=[r.transpose()*T*r for r in R]
L=G.transpose()+total([r.transpose()*T*d.transpose()*p for r,p in zip(R,P)])
B=[p.transpose()*(2*eye(6)-d*T*d.transpose())*p for p in P]
def schur(w):
    A=total([j/z for j,z in zip(J,w)]).inv()
    return total([b*z for b,z in zip(B,w)])+L.transpose()*A*L,A
def spectrum():
    assert G.rank()==17
    assert all(d*r==p*G for r,p in zip(R,P))
    A,_=schur([Q(1)]*8)
    O=M(24,24)
    for k,(x,p) in enumerate(cube(4,2)):
        for l,(y,r) in enumerate(cube(4,2)):
            if r!=p:continue
            s=sum(a!=b for a,b in zip(x,y))
            O[k,l]=(8+Q(152,11)*(2-2*s)+Q(104,5)*(-1)**s)/4
    assert G.transpose()*(A-O)*G==M(32,32)
    assert [((O-a*eye(24))*G).rank()
            for a in [8,Q(152,11),Q(104,5)]]==[11,9,14]
def witness():
    # A small rational point chosen after minimization in the dual weights.
    w=list(map(Q,[1849,36812,31881,31881,31881,31881,10445,10445]))
    u=M([[{(0,1):3-6*x[2],(0,2):-3+6*x[1],(1,2):-17+12*x[0]}.get(p,0)]
         for x,p in cube(4,2)])
    assert diff(4,2)*u==M(8,1)
    A,H=schur(w)
    y=H*L*u
    a=[T*(r*y/z-d.transpose()*p*u) for z,p,r in zip(w,P,R)]
    assert total([r.transpose()*v for r,v in zip(R,a)])==G.transpose()*u
    f=[(sq(p*u)+sq(v)+sq(p*u+d*v))/sq(u) for p,v in zip(P,a)]
    assert sum(z*b for z,b in zip(w,f))==(u.transpose()*A*u)[0,0]/sq(u)
    print('neighbor ratios',*[round(float(arb(b).sqrt()),8) for b in f])
    for t in ['.5','.9285','.9286','1']:
        z=sum(arb(b)**(arb(t)/2) for b in f)
        print(t,z)
        if t in ['.5','.9285']:assert z<8
        else:assert z>8
if __name__=='__main__':
    spectrum()
    witness()
