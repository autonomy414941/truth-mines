# Audit of the divided second coefficient on the real trace

This checks the necessity and signs of the existing divided test
for a mixed pole with unequal opposite pair and an as-yet-unexcluded
triplet. Equal-triplet and equal-opposite-pair exclusions remain
separate inputs. It does not replay the real-axis interval tests.

Normalize t_1=1 and use z=w_2=t_2^(-2) on the projective
reciprocal-moment line, so d w_3/dz=-B_2/B_3.
At the limiting shape let k=(i-e x^3)/(i+e x^3), with
x>0, e=+/-1, and let p>0 be the first opposite mass. After
choosing the singleton phase label as 3, the first cross term is
`D=p(i+e x^3)(B_1+B_2 t_2+k B_3 t_3)`.
Its derivative is exactly
`D'=-i p B_2 Delta/(1+k)`, where Delta=t_2^3-k t_3^3.
There is no omitted t_2^3 factor when differentiating in z,
rather than in t_2.

If Delta were zero, the reciprocal and cross moments would
give t_2^3=k t_3^3=1. Since |k|=1, all three t_i would
be unit complex numbers. Here is a direct check of the
unit-circle obstruction, independent of the numerical trace.
Write t_j=exp(i theta_j) and delta=theta_i-theta_j. The
stationary edge coefficient is
`Y_ij=-exp(2i(theta_i+theta_j)) cos(delta)/(2 sin(delta)^2)`.
Removing the common exponential from the three signed terms
gives a real relation on the same w_k=exp(-2i theta_k) as
the positive reciprocal moment. This moment has rank two.
In particular no two w are antipodal: with a positive third
weight it would force the third w onto their real span, which
is impossible for three distinct unit w. Thus all cos(delta)
are nonzero, and the real null-vector coordinates are
proportional in absolute value to both
`|cos(delta)|/sin(delta)^2` and
`|sin(2 delta)|` (the latter are the cyclic real minors).
It follows that all three |sin(delta)| are equal. The three
w have equal mutual chord lengths and hence are equilateral;
their positive weights must be equal. Thus outside the
previous equal-triplet exclusion D' is nonzero.

To compute the next coefficient set a_0=-1/x^2 and use
alpha=s^2 T_+, beta=T_- as normal coordinates, with reciprocal
triplet transverse variable beta-s^2 A_- and pair variable
a-a_0=(alpha-s^2 B_+)/(p x^2) to first relevant order.
Here A_-=p(1-x^4). The indirect term is -alpha beta/(2s^2);
normal stationarity gives alpha=2s^2 lambda+O(s^3) and
beta=2s^2 L+O(s^3), where L=V_A'(a_0)/(p x^2). The resulting
s^2 contribution before the shape solve is
`C=2L lambda-L B_+-lambda A_-`.
Cross terms are s times a power series in s^2 before the
normal solve and acquire no new s^2 term from it.

For a first nonconstant triplet value term of degree m>=3,
stationarity and D'!=0 force a displacement of order
s^(1/(m-1)). The coefficient in the composed value at order
s^(m/(m-1)) is (1-m) times the nonzero leading triplet
contribution, a contradiction. Thus H=V_B''!=0. Solving
the shape row to first order leaves the necessary equality
`C-D'^2/(2H)=0`.

Differentiate the signed pair potential
`V_A(a)=e_A p^2 x^2 sqrt(-a)/(1-a)` on its specified branch:
`L=e_A p x^3(1-x^2)/(2(1+x^2)^2)`.
Put
```
g=x^3/(1+x^2)^3,
K=e_A g (2 lambda-B_+)/2-lambda,
W=K k H conj(Delta^2).
```
Then C=p(1-x^2)(1+x^2)K. Substitute the formula for D' and
use (1+k)^2=k |1+k|^2. Solving the resulting identity yields
```
p = -2 (1-x^2) (1+x^2) |1+k|^2 W /(B_2^2 |Delta|^4).
```
All factors other than -(1-x^2) and W are strictly positive.
When x!=1 it follows that Im W=0 and Re(k) Re(W)<0, since
Re(k)=(1-x^6)/(1+x^6). The formula is valid for either
orientation of the signed triplet energy: lambda and H
are those of the same orientation, and B_+ does not change.
This does not justify applying the strict sign to x=1 or
skipping an orientation in a computational replay.

## Orientation correction and replay

The earlier real-axis fallback and the secondary local box
explicitly looped only over the opposite pair sign. This did not
also cover the triplet orientation: lambda and H both reverse,
whereas B_+ stays unchanged. Both checkers now loop independently
over the two triplet orientations and the two pair signs. The
corrected real-axis driver again completed 510 tube tests and
four explicit branch transfers with no unresolved interval; the
secondary box also replayed successfully at its original radius.
Thus the earlier omission is repaired in these two computational
certificates without narrowing their certified real-axis regions.
