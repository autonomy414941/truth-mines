"""Synthetic multiscale quaternion lines. The matrices are test data, not
a sample from a Wilson measure. NumPy uses two complex rows per quaternion.
"""
from collections import Counter
from math import exp,sqrt,cos,sin
import numpy as np
from line_lab import norm, inner, su, star

rng=np.random.default_rng(970164)
counts=Counter()


def need(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def near(X,Y,tol=5.e-10):
    need(np.linalg.norm(X-Y)<tol,np.linalg.norm(X-Y))


def unit(Q):
    need(norm(Q)>.01,norm(Q))
    return Q/norm(Q)


def step(x,a,b,name):
    counts[name+" "+("off" if x<=a else "on" if x>=b else "mixed")]+=1
    if x<=a or x>=b:
        return float(x>=b)
    u=(x-a)/(b-a)
    y=1/u-1/(1-u)
    # Stable floating version of the smooth cutoff.
    return 1/(1+exp(min(y,700)))


def candidate(B):
    w,v=np.linalg.eigh(B)
    need(w[-2]>.75 and w[-3]<.25)
    return v[:,-2:]@star(v[:,-2:])


def face(B,child):
    if child is None:
        return candidate(B),None
    w=step(inner(B,B),.80,.94,"spectrum")
    S=child
    if w:
        Q=candidate(B)
        w*=step(inner(Q,child),.17,.40,"overlap")
        S=child+w*(Q@child-child)
    H=unit(S)
    P=H@star(H)
    V=P@child
    need(norm(V)>=sqrt(.17)-1.e-11)
    return P,unit(V)


def edge(A,P,Q,route):
    B=P@A@Q
    if route is None:
        return unit(B)
    r=step(inner(B,route),.55,.85,"direction")
    return unit(route+r*(B-route))


def nested(raw,save=False):
    Es=Ps=None
    records=[]
    for As in reversed(raw):
        n=len(As)
        Bs=[A@star(A) for A in As]+[star(As[-1])@As[-1]]
        P,D=[],[]
        for a,B in enumerate(Bs):
            sub=None if Ps is None else np.pad(Ps[2*a],((0,len(B)//2),)*2)
            x,y=face(B,sub)
            P.append(x)
            D.append(y)
        E=[]
        for a,A in enumerate(As):
            W=None
            if Es is not None:
                route=np.pad(Es[2*a]@Es[2*a+1],((0,len(A)//2),)*2)
                W=D[a]@route@star(D[a+1])
                near(norm(W),1.)
            v=edge(A,P[a],P[a+1],W)
            near(v@star(v),P[a])
            near(star(v)@v,P[a+1])
            E.append(v)
        Ps,Es=P,E
        records.append((P,E))
    Y=Es[0]
    for e in Es[1:]:
        Y=Y@e
    near(norm(Y),1.)
    return (Y,list(reversed(records))) if save else Y


def ideal(n,m,q):
    return np.tile(q,(n,m))/sqrt(n*m)


def sample(depth=2,count=3,base=2,corrupt=True):
    raw=[]
    t=.37
    for j in range(depth+1):
        w=base*2**(depth-j)
        Q=su(np.array([cos(t/2**j),sin(t/2**j),0.,0.]))
        group=[]
        for a in range(count*2**j):
            A=ideal(w,w,Q)
            if corrupt and j<depth:
                s=rng.integers(0,7)
                if s==0:
                    A*=.97
                if s==1:
                    A=ideal(w,w,su(np.array([0.,1.,0.,0.])))
                if s==2:
                    A*= -1
                if s==3:
                    A*=.53
                if s==4:
                    A=np.tile(su(np.array([.7,0.,.714,0.])),(w,w))/w
                if s==5:
                    A[:w//2]*=-1
                if s==6:
                    A[:2]*=-1
            group.append(A)
        raw.append(group)
    return raw


def equivariance():
    for depth in (1,2,3):
        n=3
        for j in range(12):
            raw=sample(depth,n,corrupt=j>0)
            Y=nested(raw)
            N=n*2**depth
            m=2*2**depth
            h=su(rng.normal(size=(N+1,m,4)))
            seam=rng.integers(0,N)
            V=[]
            for i,group in enumerate(raw):
                w=m//2**i
                def diagonal(t):
                    return np.einsum('jk,jab->jakb',np.eye(w),
                        h[t*2**(depth-i),:w]).reshape(2*w,2*w)
                R=[diagonal(t) for t in range(len(group)+1)]
                V.append([R[t]@A@star(R[t+1])*(-1 if
                        t==seam//2**(depth-i) else 1) for t,A in enumerate(group)])
            H=lambda a:np.einsum('jk,jab->jakb',np.eye(m),h[a]).reshape(2*m,2*m)
            near(nested(V),-H(0)@Y@star(H(N)))
            if j==0:
                near(Y,ideal(m,m,su(np.array([cos(n*.37),sin(n*.37),0.,0.]))))
    # Direct and fallback phases vary continuously through the gate.
    D=np.eye(2)
    for theta in np.linspace(0.,np.pi,350):
        A=su(np.array([cos(theta),sin(theta),0.,0.]))
        E=edge(A,D,D,D)
        near(norm(E),1.)
    for kind in ("spectrum","direction","overlap"):
        for mode in ("mixed","on","off"):
            need(counts[kind+" "+mode]>0,kind,mode)
    print("36 nested gauge/center tests, flat transport, 350 angle tests")
    print(dict(sorted(counts.items())))


def differential():
    # Probe a single real quaternion entry. A smooth direct route
    # coupled to diffuse neighbors should have response of order 1/m.
    rates=[]
    for m in (4,8,16,32,64):
        A=sample(1,3,m//2,False)
        a,b,r=1,2,1.e-5
        Q=su(np.array([0.,0.,1.,0.]))
        V=np.zeros_like(A[0][1])
        V[2*a:2*a+2,2*b:2*b+2]=Q
        A[0][1]+=r*V
        plus=nested(A)
        A[0][1]-=2*r*V
        minus=nested(A)
        der=norm((plus-minus)/(2*r))
        need(.97<m*der<1.03,m,der)
        rates.append(m*der)
        A[0][1]+=r*V
        before=nested(A)
        # Child derivatives must vanish under interior direct gates.
        A[1][2][0:2,0:2]+=r*Q
        near(before,nested(A))
    print("scaled one-entry responses",*(round(w,8) for w in rates))


def foils():
    # A linear midpoint of opposite phases has no polar part.
    need(norm(.5*np.eye(2)+.5*(-np.eye(2)))==0.)
    # Trying to map a child to an orthogonal parent kills the bridge.
    P=np.diag([1.,1.,0.,0.])
    Q=np.eye(4)-P
    need(norm(P@Q)==0.)
    # A fixed child space compared to a *much* wider row cannot
    # replace the one-level bridge without scale-dependent losses.
    m=64
    P=ideal(m,m,np.eye(2))
    Q=np.zeros_like(P)
    Q[:2,:2]=np.eye(2)
    near(norm(P@Q),.125)
    # Bare projectors have a non-diffuse derivative if the neighboring
    # line is collapsed on one site.
    D=np.zeros_like(P)
    D[:2,:2]=np.eye(2)
    near(norm(Q@D@Q),1.)
    near(norm(P@D@P),1/m)
    print("opposite, orthogonal, skipped levels and collapsed support foils passed")


if __name__=="__main__":
    equivariance()
    differential()
    foils()
