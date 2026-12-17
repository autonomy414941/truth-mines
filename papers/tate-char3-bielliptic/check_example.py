#!/usr/bin/env python3
"""Exact arithmetic inputs for the characteristic-3 bielliptic construction.
Requires Python 3 and SymPy. This does not check the geometric proof.
"""
from collections import Counter
from functools import lru_cache
from warnings import filterwarnings
import sympy as s
from sympy.utilities.exceptions import SymPyDeprecationWarning

filterwarnings("ignore", category=SymPyDeprecationWarning)
X, Y, T = s.symbols("x y t")
P = [1,3,3,0,27,0,243,2187,6561]
C10 = [1,-1,-1,-2,9,-6,-9,-27,81]
C11 = [1,-1,2,4,0,12,18,-27,81]
C20 = [1,-3,5,-6,9,-18,45,-81,81]
Q = [1,-1,-6,-9,81]
MODS = ([1], [1,0], [1,2,0], [2,1,0,0], [1,2,0,0,0])


def check(cond, label):
    if not cond:
        raise ValueError(label)


def poly(a):
    return s.Poly.from_list(a, X)


def types(f, ell):
    factors = s.factor_list(f, modulus=ell)[1]
    check(all(e == 1 for _, e in factors), f"ramified test prime {ell}")
    return sorted(g.degree() for g, _ in factors)


def real(a, q):
    d = len(a)//2
    r = [s.Integer(2), X]
    for j in range(2,d+1):
        r.append(s.expand(X*r[-1]-q*r[-2]))
    return s.Poly(a[d]+sum(a[d-j]*r[j] for j in range(1,d+1)), X)


def field(f):
    n = len(f)
    check(s.Poly.from_list([1]+list(reversed(f)), X, modulus=3).is_irreducible,
          "field polynomial")
    q = 3**n
    digs = [tuple(x//3**i%3 for i in range(n)) for x in range(q)]
    def enc(a):
        return sum(3**i*(a[i]%3) for i in range(n))
    @lru_cache(None)
    def add(x,y):
        return enc([a+b for a,b in zip(digs[x],digs[y])])
    @lru_cache(None)
    def mul(x,y):
        c = [0]*(2*n-1)
        for i,a in enumerate(digs[x]):
            for j,b in enumerate(digs[y]):
                c[i+j] += a*b
        for i in range(2*n-2,n-1,-1):
            for j,a in enumerate(f):
                c[i-n+j] -= c[i]*a
        return enc(c)
    return q,add,mul


def counts():
    outputs = [[],[]]
    chars = [[],[]]
    for n,f in enumerate(MODS,1):
        q,A,M = field(f)
        sq = [M(x,x) for x in range(q)]
        p6 = [M(M(x,x),x) for x in sq]
        chi = [-1]*q
        for i in sq:
            chi[i] = 1
        chi[0]=0
        N = [Counter(),Counter()]
        for x in range(q):
            for y in range(q):
                a=A(p6[x],p6[y]); b=M(sq[x],y); c=M(x,sq[y])
                N[0][A(A(A(a,b),c),x)] += 1
                e=[a,M(2,b),c,M(2,sq[x]),M(2,sq[y]),x,M(x,y),2]
                z=0
                for h in e:
                    z=A(z,h)
                N[1][z] += 1
        for j in (0,1):
            # Infinity: two rational points on the normal pencil precisely
            # when i lies in the field. The double-plane character sum at
            # infinity is counted separately with y=1 or x=1.
            outputs[j].append([N[j][0]+2*(n%2==0),N[j][1]+2*(n%2==0)])
            inf=chi[1]+sum(chi[A(1,p6[y])] for y in range(q))
            chars[j].append(inf+sum(v*chi[x] for x,v in N[j].items()))
    check(chars == [[0,12,27,-36,675]]*2, "double-plane counts")
    c=[[3,7,18,103],[3,13,45,97],[1,11,28,95],[4,8,28,56]]
    out=[[outputs[i][n][j] for n in range(4)] for i in (0,1) for j in (0,1)]
    check(out==c, "pencil counts")
    for data,p in zip(c,[C10,C11,C20,poly(Q).compose(s.Poly(X**2,X)).all_coeffs()]):
        t=[3**n+1-v for n,v in enumerate(data,1)]
        a=[1]
        for i in range(1,5):
            z=-sum(t[j-1]*a[i-j] for j in range(1,i+1))
            check(z%i==0,"Newton integrality")
            a.append(z//i)
        a += [3**(i-4)*a[8-i] for i in range(5,9)]
        check(a==list(p),"pencil polynomial")
    # Raw double-plane counts contribute 1+q^2+q+character sum. Resolution
    # adds the exceptional traces, which are subtracted together with q.
    b=[1]
    for n,v in enumerate(chars[0],1):
        t=chars[0][:n]
        z=-sum(t[j-1]*b[n-j] for j in range(1,n+1))
        check(z%n==0,"surface Newton integrality")
        b.append(z//n)
    want=(s.Poly(X-3,X)*poly(P)).all_coeffs()
    # Remaining H^2 trace includes the hyperplane contribution q before
    # removing the exceptional components. Removing that hyperplane leaves
    # exactly the character sums used above.
    check(b==want[:6], "surface degree-nine polynomial / first half")
    check(b[5] == -3*b[4] and b[4] != 0,"degree-nine reciprocal sign")


def stability(a):
    d=len(a)-1
    K=[k for k in range(1,2*(d*(d-1))**2+1) if s.totient(k)<=d*(d-1)]
    todo=set(K)
    for ell in s.primerange(11,100):
        S=[d]+[0]*(d*max(K))
        for n in range(1,len(S)):
            S[n]=(-sum(a[j]*S[n-j] for j in range(1,min(d,n-1)+1))
                  -(n*a[n] if n<=d else 0))%ell
        for k in list(todo):
            b=[1]
            for n in range(1,d+1):
                b.append(-sum(S[k*i]*b[n-i] for i in range(1,n+1))
                         *pow(n,-1,ell)%ell)
            f=s.Poly.from_list(b,X,modulus=ell)
            if s.gcd(f,f.diff()).degree()==0:
                todo.remove(k)
        if not todo:
            return
    check(False,"stability orders left: "+str(sorted(todo)))


def local_checks():
    _, add, mul = field([1,0])
    i = 3
    for a0, a1 in [(1,1),(2,1)]:
        q0=add(mul(a0,i),2)
        a=mul(mul(q0,q0),q0)
        qh=mul(add(a0,mul(2,i)),i)  # inverse of 2i is i
        qz=0 if a0==1 else i
        beta=add(qz,mul(2,mul(a,qh)))
        check(beta==mul(2,i) and beta in {mul(t,t) for t in range(1,9)}, "split E6 cusp")
    F=X**6+Y**6+2*X**2*Y+X*Y**2+2*X**2+2*Y**2+X+X*Y+2
    for c in (0,1):
        g=s.groebner([F-c,s.diff(F,X),s.diff(F,Y)],X,Y,modulus=3)
        check(list(g)==[1],"affine good fibers")
    check(types(poly(C10),19)==[8] and pow(-2,9,19)==1, "Y1 specialization")
    check(poly(C11)==s.Poly(X**2-2*X+3,X)*s.Poly(X**6+X**5+X**4+3*X**3+3*X**2+9*X+27,X), "Y1 factorization")
    check(s.Poly(X**6+X**5+X**4+3*X**3+3*X**2+9*X+27,X).is_irreducible,"sextic")
    check(types(poly(C20),419)==[8] and types(poly(Q),419)==[1,1,1,1], "Y2 specialization")
    check(poly(Q).is_irreducible,"quartic")
    check(types(real(C20,3),5)==[4] and types(real(C20,3),17)==[1,3]
          and types(poly(C20),1433)==[1]*6+[2], "Jacobian W4")
    check(types(real(P,9),7)==[1,3] and types(real(P,9),13)==[4]
          and types(poly(P),1487)==[1]*6+[2], "transcendental W4")
    for a in (P,C10,C11,C20,Q):
        stability(a)


if __name__=="__main__":
    counts()
    local_checks()
    print("All characteristic-3 arithmetic certificates passed.")
