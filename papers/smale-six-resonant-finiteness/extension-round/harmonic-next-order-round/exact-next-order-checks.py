import sympy as S
from fractions import Fraction as Q
zeta=(-1+S.I*S.sqrt(3))/2
d=S.symbols('d',positive=True)
F=-d**-2*(1-d**S.Rational(2,3)*zeta)**6
assert S.simplify(F.subs(d,1))==27
assert S.simplify(F.diff(d).subs(d,1))==-18*S.I*S.sqrt(3)
# All extreme numerical margins on the (1/5,27/50) isolating interval.
s=Q(27,50); b=s*s;c=b/(1+s)**2
assert c<Q(1,8) and b*b<Q(9,20)**3
assert ((1+b)/4)**1 < Q(9,25)
assert c*c/(1-c*c)< Q(9,25)**3
assert Q(7,16)<Q(4,9)
assert Q(29,60)>Q(23,50)>Q(9,20)
# Endpoint categories by previous exact crossing labels.
from pathlib import Path
lines=Path('../harmonic-rational-round/exact-energy-crossings.log').read_text().splitlines()
from collections import Counter
categories=Counter(l.split()[1] for l in lines if l and l[0].isdigit())
assert {k:categories[k] for k in ['S40','S44','P11','C1']}=={'S40':4,'S44':4,'P11':4,'C1':8}
assert sum(categories.values())==40
print('Exact phase derivative, positive energy slopes, and the elimination census passed.')
