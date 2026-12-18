"""Rebuild finite arithmetic leaves for exact multiplicities 12,13,14."""
import sympy as S
from weighted_descent import initial_forms,show
from check_masks import initial_mask,h_residue
p=19
v,w,t,x=S.symbols('v w t x')
def forms(s,L,n,K):
    h,_=initial_forms(s,L,[1]*(n+1),K,K+2)
    return h
def expr(F,xx):
    return sum(a*S.prod(t**n for t,n in zip(xx,k)) for k,a in F.items())
def P(s,m):
    x=S.Symbol('x')
    return S.Poly(s,x,modulus=19)
# All higher-multiplicity normalized masks must have first nonzero m >= mu-10.
deep={s:next((j for j in range(9) if h_residue(initial_mask(s),j+10)),9)
      for s in (45,71,99,111,181,275,281,397)}
assert max(deep.values())==4 and sorted(s for s in deep if deep[s]>=3)==[71,111]
# mu=14: the first two H1 forms force H16 and H15 to use 1.
L={10:None,11:None,12:None,13:None,15:0,16:1}
h=forms(111,L,2,5);assert expr(show(h,6),(v,w,x))==8*w
L[16]=None;h=forms(111,L,2,5)
assert not show(h,6) and expr(show(h,7),(v,w,x))==7*v*v
# mu=13: m=3 leaves only H16 and this forces it to 1.
h=forms(71,{10:None,11:None,12:None,16:0},1,6)
assert expr(show(h,7),(v,x))==6*v
# mu=13: m=4 equality of H13/H16 leads to the incompatible H15 ratios.
h=forms(111,{10:None,11:None,12:None,13:0,15:1,16:0},2,5)
assert S.expand(expr(show(h,7),(v,w,x)))==2*v*v+5*v*w+7*w*w
P13=S.Poly(x**6+3*x-4,x,modulus=19)
assert P13.diff().eval(1)%19!=0
assert all(P13.eval(j)%19 for j in (7,14))
# mu=12: two m=2 masks.
h=forms(99,{10:None,11:None,15:0,16:1},2,7)
assert expr(show(h,8),(v,w,x))==17*w
assert expr(show(h,9),(v,0,x))==11*v*v
h=forms(275,{10:None,11:None,14:0,18:1},2,7)
assert expr(show(h,8),(v,w,x))==15*v+14*w
assert (15+14*3)%19==0 and pow(3,7,19)!=1
# mu=12: m=3, same H12/H16 witness by simplicity of 1.
h=forms(71,{10:None,11:None,12:0,16:0},1,6)
assert expr(show(h,8),(v,x))==17*v*v
assert (7+8)%19!=0
# mu=12: final m=4 boundary.
den=2+14*t
Q=den*(x**7+8*x-9)-8*(x*x+2*x-3)
P12=S.Poly(Q.subs(x,t),t,modulus=19)
assert P12.gcd(S.Poly(S.diff(Q,x).subs(x,t),t,modulus=19)).degree()==0
H=2*t*t+10*t+14+5*t*x+7*x*x
assert P12.gcd(S.Poly(S.resultant(H,x*Q,x),t,modulus=19)).monic()==S.Poly(t-1,t,modulus=19)
assert S.Poly(H.subs(t,1)-7*(x-1)**2,x,modulus=19).is_zero
print('PASS: high-multiplicity arithmetic for 12,13,14')
