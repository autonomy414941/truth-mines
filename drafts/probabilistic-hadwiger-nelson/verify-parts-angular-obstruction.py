"""Rational inequalities for a triangle-compatible Bessel countermodel."""

from fractions import Fraction as Q
from math import factorial, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def j(n, x, stop):
    return sum(
        (-1) ** k * (x / 2) ** (2 * k + n) / (factorial(k) * factorial(k + n))
        for k in range(stop + 1)
    )


# For all arguments used below (<= 21), terms decrease beyond these cutoffs.
def enclosure(n,lo,hi):
    return j(n,lo,47)-(hi-lo), j(n,lo,48)+(hi-lo)


z1=(Q(383170,100000),Q(383171,100000))
zm=(Q(701558,100000),Q(701560,100000))
z2=(Q(1017346,100000),Q(1017348,100000))
for interval,sgn in ((z1,1),(zm,-1),(z2,1)):
    left=enclosure(1,interval[0],interval[0])
    right=enclosure(1,interval[1],interval[1])
    require(left[(1-sgn)//2]*sgn>0 and right[(1+sgn)//2]*sgn<0, "J1 zero bracket")
require(z1[1]-Q(14,5)<3 and zm[1]-z1[0]<6 and z2[1]-zm[0]<6, "zero separation")
require(zm[1]/z2[0]<Q(7,10), "negative-mode range")

m1,m2=enclosure(0,*z1),enclosure(0,*z2)
require(Q(-41,100) < m1[0] <= m1[1] < Q(-2,5), "first minimum")
require(Q(-26,100) < m2[0] <= m2[1] < Q(-24,100), "second minimum")
require(z1[1]*Q(7,10)<Q(269,100), "first-mode argument bound")
require(enclosure(0,Q(269,100),Q(269,100))[0]>Q(-3,20), "first-mode floor")
require(Q(9,10)*(Q(2,5)-Q(3,20))/Q(141,100)>Q(1,10), "nonnegative mixture")


def sqrt_bounds(n,d):
    den=10**9
    num=isqrt(n*den**2//d)
    return Q(num,den),Q(num+1,den)


def mode_bound(r,m,z):
    ylo,yhi=enclosure(0,r[0]*z[0],r[1]*z[1])
    return (ylo-m[1])/(1-m[1]), (yhi-m[0])/(1-m[0])


def base_bound(r):
    u=mode_bound(r,m1,z1)
    v=mode_bound(r,m2,z2)
    return (9*u[0]+v[0])/10


for k,bad,total in [(192,24,3456),(193,40,6912),(196,36,6912)]:
    lower=Q(7,11)*base_bound(sqrt_bounds(k,169))
    require(Q(19,20)*lower>Q(bad,total), f"orbit {k}, including five-percent mixture")
    print(f"shell {k}: angular correlation > {float(lower):.8f}, required {bad}/{total}")

atom_base=(9*(-m1[1])/(1-m1[1])+(-m2[1])/(1-m2[1]))/10
require(Q(19,20)*Q(7,11)*atom_base>Q(1,6), "atom bound, including five-percent mixture")
require(Q(7,11)*(6*base_bound(sqrt_bounds(3,1))+3*base_bound((Q(2),Q(2))))>1,
        "wheel bound")
print("PASS: rational orbit, spectral atom, and wheel comparisons.")
