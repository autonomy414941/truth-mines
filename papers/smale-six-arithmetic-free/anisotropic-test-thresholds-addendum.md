# All unequal binary test counts in the anisotropic boundary model

This sharpens the preceding at-most-nine result to an exact count
for every positive binary mass ratio and every positive stiffness
ratio. It concerns the zero-test-mass limit only.

Let the binary weights be alpha,beta>0, alpha+beta=1, at
(-beta,0),(alpha,0). Normalize the axial stiffness to one and
write eta>0 for the transverse stiffness. Let W_L,W_M,W_R be
the inverse-cube force sums at the three axial test positions,
one in each interval cut by the sources. These positions are
independent of eta. Then the number of physical test positions,
with labels and in the fixed axes, is
`3 + 2[eta>W_L] + 2[eta<W_M] + 2[eta>W_R]`,
where brackets denote indicators of strict inequalities.
In addition
`1<W_L,W_R<4<W_M<=8`.
In particular eta=4 gives nine positions for every positive
binary mass ratio, now without choosing the equal-binary example.
All off-axis equilibria are nondegenerate. Off-axis equilibria
whose abscissa is exterior to the sources are saddles of the
test potential, and the middle off-axis pair consists of minima.

## Three abscissa branches and their orientation

Use the scalar reduction of the companion boundary note:
s1=eta+(1-eta)x/alpha, s2=eta-(1-eta)x/beta, and
F(x)=s1^(-2/3)-s2^(-2/3)-2x-beta+alpha.
For eta>1 the positive-distance interval for x contains
both source abscissae. F tends to negative infinity at the
left endpoint (s2→0) and positive infinity at the right
endpoint (s1→0). Meanwhile F(-beta)>0 and F(alpha)<0:
at the first point s2=1 and the constants cancel, and
at the second s1=1 and the constants cancel.
So there is a root in each of the three regions, and F'''
is strictly positive throughout the positive-distance
interval. By Rolle there are precisely three roots, each
simple. Indeed F' is strictly convex, with at most two zeros,
already attained between the three roots of F. It cannot be
zero at any of those roots as well. The two exterior branches
cross from negative to positive, so their F' is positive;
the middle F' is negative. These three branches vary
analytically with eta>1, even at abscissae where the
reconstructed height squared is not physical.

To relate these signs to height, extend the horizontal
equation to v=y², allowing negative v whenever both
squared distances are positive. Use the actual distance
variables s_i=((x-a_i)²+v)^(-3/2) and write
W=alpha s1+beta s2 and
E=x(1-W)-alpha beta (s1-s2).
The two reduced equations are E=0,W=eta.
At fixed x, W_v<0. Holding W=eta, put z=s1-s2; then
s1=eta+beta z and s2=eta-alpha z. The distance-difference
function D(z)=s1^(-2/3)-s2^(-2/3) has D_z<0 and
the actual values obey D(z)=2x+beta-alpha.
The horizontal force at W=eta is alpha beta times
(z_star-z), with z_star=(1-eta)x/(alpha beta).
At a root, comparison with F=D(z_star)-D(z) yields
`(dE/dx)|W=eta = alpha beta F'/D_z`.
Consequently det D_(x,v)(E,W) is a positive factor times
F', since W_v<0. At v=0 the ordinary horizontal
derivative E_x is strictly positive (it is 1+2W).
Solving E=0 locally for x as a function of v therefore gives
dW/dv=det D_(x,v)(E,W)/E_x with sign F'.
In particular the height squared crosses through zero
with positive derivative on an exterior branch and
negative derivative on the middle branch.

Each branch can encounter v=0 only at the unique axial
test position in its own region, and it does encounter it
at eta equal to that site's W: the original equations at
x=x_axis and v=0 then satisfy E=0,W=eta.
All three thresholds exceed one by the identities below.
As eta decreases to one from above the middle position
has positive height squared by continuity at the
equilateral test of the isotropic problem. The outside
abscissae diverge toward their respective infinities:
a bounded subsequence would limit to the root of the
affine eta=1 equation, strictly between the sources.
For the right outside abscissa s2>1, and for the left
s1>1. Its height squared is then negative for sufficiently
large absolute abscissa. Thus each branch has exactly the
physical side of its threshold asserted by the count.
At equality its zero-height position is already axial.
For eta≤1, F is strictly decreasing and affine at eta=1,
so there is at most one nonaxial abscissa. There is at
least one: the coercive test potential has a minimum away
from collisions, and all axial critical points have a
negative transverse derivative eta-W. Reflection gives
two off-axis points, consistent with the indicator formula.
At any physical off-axis point the full planar Hessian
determinant is -2y² det D_(x,v)(E,W), because its vertical
residual is y(eta-W). Its trace is 1+eta+W>0, so the
stated nondegeneracy and signatures follow.

## Strict rational bounds on the thresholds

For a middle axial test write distances p=t/(1+t) and
q=1/(1+t), t>0. Its axial equation gives
alpha=(q^(-2)-q)/(p^(-2)+q^(-2)-1).
Put B=t^4+2t^3+t²+2t+1>0. Direct calculation yields
`W_M-4=2t(3t²+8t+3)/B` and
`8-W_M=2(t-1)²(t+2)(2t+1)/B`.
For a right exterior test let t be the distance to the
nearer (right) source, so the farther distance is 1+t.
Then alpha=(t^(-2)-t)/(1-(1+t)^(-2)+t^(-2));
positivity forces 0<t<1. The sum W_R obeys
`4-W_R=2t(2t^4+6t^3+6t²+4t+3)/((1+t)B)`,
`W_R-1=(1-t)(t²+t+1)(t²+3t+3)/((1+t)B)`.
Reflection gives the same strict bounds for W_L.
The rational derivatives of both the farther mass alpha and
W_R with respect to t are strictly negative, as checked by
positive-coefficient derivative numerators with the minus sign
factored out. Thus the exterior threshold is greater on the
side of the lighter source (the farther source then has greater
mass), and the thresholds coincide only for equal masses.
The full rational identities are replayed by
`verify-anisotropic-test-thresholds.py`.

As before, these are test positions in a limiting
anisotropic quadratic field, not counts of the six-body
system at finite positive masses. The isotropic special
case is classical; for the anisotropic cluster model compare
[Moczurad–Zgliczyński](https://arxiv.org/html/2109.09110v1).
No literature-priority claim is made for a constituent
identity or classical threshold.
