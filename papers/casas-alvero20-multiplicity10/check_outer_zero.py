"""Audit the zero F_19 coordinates in the exterior cases."""
import sympy as S
from itertools import product
from weighted_descent import initial_forms,show

def expr(mask,labels):
    ks=[i for i in range(10,19) if mask>>(i-10)&1]
    _,q=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*len(labels),6 if mask==71 else 5,9)
    return sum(n*S.prod(x**i for x,i in zip(labels,k)) for k,n in show(q,9).items())

a,b,c,d,e,f,w,K=S.symbols('a b c d e f w K')
Q71=expr(71,(a,b,c,d,w))+(K-1)*w**9
Q111=expr(111,(a,b,c,d,e,f,w))+(K-1)*w**9
def B(eq,*V): return list(S.groebner(eq,*V,modulus=19,order='grevlex'))
def check71():
    # A or B nonzero, normalize by B if possible. A repeated zero must satisfy
    # the vanishing of the linear and constant coefficients in Q.
    for sub in ({b:0,a:1},{b:1,c:10,a:0},{b:1,c:10,a:11}):
        Q=Q71.subs(sub)
        Q=Q.subs(K,S.solve(Q.subs(w,1),K)[0])
        if b in sub and sub[b]==0:
            assert B([Q.subs(w,0),c*Q.subs(w,c)],c)==[1]
        else:
            assert int(Q.subs(w,10))%19
    Q=Q71.subs({a:1,c:0})
    Q=Q.subs(K,S.solve(Q.subs(w,1),K)[0])
    assert B([Q.subs(w,0),b*Q.subs(w,b)],b)==[1]
    print('71: zero-root restrictions and simple inner singleton',flush=True)
def check111():
    Q=Q111.subs(d,0)
    for bits in product([0,1],repeat=3):
        if not any(bits):continue
        T=[x for x,i in zip((a,b,c),bits) if i]
        Z={x:0 for x,i in zip((a,b,c),bits) if not i}|{T[0]:1}
        P=Q.subs(Z);P=P.subs(K,S.solve(P.subs(w,1),K)[0]);T=T[1:]
        F=[P.subs(w,v) for v in T]
        simple=[P.subs(w,0),S.diff(P,w).subs(w,0)]
        if bits[0]:
            allzero=[P.subs(w,0)]
            if T:assert B(F+allzero,*T)==[1]
            else:assert int(allzero[0])%19
        if bits[1]:
            if T:assert B(F+simple,*T)==[1]
            else:assert any(int(x)%19 for x in simple)
    # A nonzero and D=0: D/F must use the center; C nonzero would force
    # E=+/-6C by the second H1 form.
    Q=Q.subs(a,1);Q=Q.subs(K,S.solve(Q.subs(w,1),K)[0])
    for sign in (6,-6):
        assert B([b*Q.subs(w,b),Q.subs(w,c),Q.subs(w,sign*c)],b,c)==[1]
    print('111: zero-root and H1 quadratic restrictions',flush=True)
if __name__=='__main__':check71();check111()
