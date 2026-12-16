"""Exact unfolding Jacobian at the symmetric restricted cusp."""
from pathlib import Path
from runpy import run_path

library = run_path(str(Path(__file__).with_name("verify-restricted-cubic-site.py")))
I, Q, check = (library[k] for k in ("I", "Q", "check"))
y = I(".49369872754", ".49369872755")
c = I(".27168639609", ".27168639610")
b = I(3).sqrt()/2-y
u = y.sq()+I(".25")
u3, b3 = u*u.sqrt(), b*b.sq()
u5, b4 = u3*u, b3*b
h = 2+c-2/u3+6*y.sq()/u5+2*c/b3
hy = 6*y/u5-I("7.5")*y/(u5*u)-3*c/b4
beta_d = 1-1/u3
alpha_c = 1-1/b3-hy*(1/b.sq()-b)/h
for n, v, lo, hi in (("h", h, 10, 20), ("beta_d", beta_d, -2, -1),
                      ("alpha_c", alpha_c, 10, 15)):
    print(n, v)
    check(lo*Q < v.a and v.b < hi*Q)
