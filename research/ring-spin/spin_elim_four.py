"""Eliminate the null-cone moment equations for the two-spin family."""
import sympy as s,re
z,l,x,t=s.symbols("z l x t")
def pols(k=4,filename="spin_family_deeper.txt"):
    rows=[a for a in open(filename) if a.startswith('det')][2*(k-2):3*(k-2)]
    return [s.sympify(max(re.findall(r"\(([^()]+)\)",a),key=len).replace('^','**')) for a in rows]
def convert(p):
    # Divide reciprocal polynomial by the matching homogeneous power,
    # then z/(1+z^2) = x/2.
    g=p.subs(l,t*(1+z**2)).expand()
    d=s.degree(g,z)
    assert d%2==0
    y=s.S.Zero
    while g:
        e=min(k for (k,),_ in s.Poly(g,z).terms())
        c=g.coeff(z,e)
        assert e<=d//2
        g=(g-c*z**e*(1+z**2)**(d//2-e)).expand()
        y+=c*(x/2)**e
    return s.factor(y)
if __name__=='__main__':
    pp=pols(5,"spin_family_four.txt")
    for r in pp:print('cone',convert(r),flush=True)
    a,b,c=[convert(r) for r in pp]
    U=s.resultant(a,b,x)
    V=s.resultant(a,c,x)
    print("U",s.factor(U))
    print("V",s.factor(V))
    print("gcd",s.factor(s.gcd(U,V)))
