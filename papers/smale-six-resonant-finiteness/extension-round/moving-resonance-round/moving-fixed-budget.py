"""Exact integer polynomial budget for the five residual block templates."""
from itertools import combinations
from functools import reduce
from math import lcm
import sympy as S

t,U,l1,l2,l3 = S.symbols("t U l1 l2 l3", real=True)
light=(l1,l2,l3)
unit,quarter = S.Integer(1),S.Rational(1,4)
H,Qh=S.symbols('H Qh',real=True)
mass = (unit,H,Qh,*light)
M=sum(mass)
A=sum(a*b for a,b in combinations(mass,2))
common=[U,300-U,M*U**3-A**3,*light,*(t-m for m in light),t-(H-unit),t+(H-unit),t-(Qh-quarter),t+(Qh-quarter)]
I=S.I
def C(name):
    r,i = S.symbols(name+'_r '+name+'_i',real=True)
    return r+I*i
def norm(z):
    return S.expand_complex(z*S.conjugate(z)).expand()
def expand_real(polys):
    for p in polys:
        f,g=S.expand_complex(p).as_real_imag()
        for r in (f,g):
            if r!=0: yield r
def budget(name, equations, inequalities, signs=()):
    exprs=list(expand_real(equations+inequalities))
    variables=set().union(*(v.free_symbols for v in exprs))
    quantified=variables-{t,*signs}
    vals=[]
    for expr in exprs:
        p=S.Poly(expr,*sorted(variables,key=str))
        cs=p.coeffs()
        den=reduce(lcm,(int(c.q) for c in cs),1)
        vals.append((p.total_degree(),sum(abs(c*den) for c in cs)))
    D=max(d for d,b in vals)
    B=max(b for d,b in vals)
    print(name,len(quantified),len(vals),D,B)
    assert len(quantified)<=39 and D<=8 and B<=2**64
def four(z,w,m):
    q={(i,j):C('h%d%d'%(i,j)) for i,j in combinations(range(4),2)}
    def at(i,j): return q[tuple(sorted((i,j)))]
    metric=[(z[i]-z[j])*(w[i]-w[j])*h**2-1 for (i,j),h in q.items()]
    def F(v,i):
        return v[i]-sum(m[j]*(v[i]-v[j])*at(i,j)**3
                        for j in range(4) if j!=i)
    V=sum(m[i]*m[j]*h for (i,j),h in q.items())
    return metric,F,V
for B1,B2 in ((unit,H),(H,unit)):
 for no,m,opp in [(1,(B1,*light),(B2,Qh)),
                 (2,(B1,Qh,l1,l2),(B2,l3))]:
    z=[C('x'+str(i)) for i in range(4)]
    w=[C('y'+str(i)) for i in range(4)]
    a,b=opp
    B=C('binary')
    g,F,V=four(z,w,m)
    eq=g+[sum(m[i]*v[i] for i in range(4)) for v in (z,w)] + [
       F(v,i) for v in (z,w) for i in range(4)]+[(a+b)*B**3-1,U-V-a*b*B]
    budget('honest-'+str(no),eq,common)
for B1,B2 in ((unit,H),(H,unit)):
 for no,m,b in [(1,(B1,Qh,l1,l2),l3),
               (2,(B1,l1,l2,Qh),l3),
               (3,(B1,l1,l2,l3),Qh)]:
    z=[unit,C('x1'),C('x2'),S.Integer(0)]
    w=[C('y'+str(i)) for i in range(3)]+[S.Integer(0)]
    D,Q,th=map(C,['D','Q','theta'])
    a=B2
    c=m[3]
    r=S.symbols('rho',real=True)
    ss=[unit,C('s1'),C('s2')]
    sg=S.symbols('sigma0:3 tau0:3',real=True)
    g,F,V=four(z,w,m)
    eq=g+[sum(m[i]*z[i] for i in range(3))]+[F(z,i) for i in range(4)]+[
      F(w,0)-F(w,i) for i in (1,2)]+[
      a*r**2-b, th**3-1, a*b*Q**2-(a+b)*(a+b*th**2),
      Q**3*(D**3-c)-(a+b), U-V-(a+b*th**2)*D**2]+[
      z[i]*ss[i]**2-1 for i in (1,2)]+[
      sum(m[i]*ss[i]*(sg[i]+I*r**3*sg[i+3]) for i in range(3))]
    budget('partial-'+str(no),eq,common+[r,norm(D),norm(Q)],sg)
