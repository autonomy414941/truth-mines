# Two positive weights and one test: sharp anisotropic boundary count

This is a quantitative version of the two-positive/one-test boundary
chart in the companion anisotropic-triple argument, not a global
six-body bound. For a planar positive-definite diagonal field
and a binary central configuration on one eigendirection, the
massless third body has **at most nine collision-free physical
positions**. Nine are attained with two equal source weights and
transverse-to-axial stiffness ratio two. All such real solutions
are locally isolated in the physical complexification, including
singular axial Hessians. We make no claim for a negative
transverse stiffness or for general centrally weighted clusters.

## Scalar reduction and upper bound

Normalize the binary source separation and axial stiffness to one,
let the positive source weights be alpha,beta with alpha+beta=1,
and put the sources at (-beta,0),(alpha,0). This scaling is
consistent with their mutual force because their normalized
total weight is one. Write eta>0 for the transverse stiffness.
The test equations are
(x,eta y)=alpha s_1 (x+beta,y)+beta s_2 (x-alpha,y),
where s_i are the inverse cubes of the distances to the sources.

On the axis the scalar force residual is strictly increasing
on each of the three intervals cut by the source poles, with
opposite limits at its endpoints. There is exactly one root
per interval; its horizontal derivative is
1+2(alpha s_1+beta s_2)>0.

At any nonaxial solution the vertical relation gives
alpha s_1+beta s_2=eta. The horizontal one then gives
s_1=eta+(1-eta)x/alpha,
s_2=eta-(1-eta)x/beta.
The squared distances differ by 2x+beta-alpha, so the
nonaxial abscissa is a zero of
F(x)=s_1(x)^(-2/3)-s_2(x)^(-2/3)-2x-beta+alpha
on the interval where both s_i are positive.
If eta≠1, the slopes of s_1,s_2 are nonzero and opposite,
and the third derivative of z^(-2/3) is strictly negative
for z>0. Thus F''' has constant strict sign on that interval.
There are at most three roots by Rolle's theorem. For eta=1
the equation is affine, giving just one abscissa.
Each abscissa determines y²=s_1^(-2/3)-(x+beta)²
and hence at most two nonaxial positions. This gives at
most six off-axis and three axial positions.

These relations are also holomorphic in the collision-free
branches at a real test point. At a nonaxial point they
give finitely many nearby complex solutions: F is not
identically zero and y² is determined. At an axial point,
if alpha s_1+beta s_2≠eta, no nearby off-axis solutions are
possible. Otherwise the same F relation applies to any
nearby points with y≠0, with both analytic inverse-power
branches continued from the positive s_i at the axis.
The axis equation has a nonzero horizontal derivative.
Thus every real test point is complex-isolated even when
its transverse axis derivative vanishes. This finite-fibre
argument is a bound on the limiting test positions, not a
count for their finite-mass perturbations.

## Sharpness and balanced-pair classification

Let alpha=beta=1/2 and eta=2. Apart from the three axial
positions, x=0 has positive y². A positive root of F lies
between 4/5 and 17/20 by the following rational comparisons:
at 4/5, s_1^(-2/3)<19/10 and s_2^(-2/3)>2/5;
at 17/20, s_1^(-2/3)>11/5 and s_2^(-2/3)<9/20.
All comparisons follow by cubing positive quantities.
Over this bracket y²=s_2^(-2/3)-(x-1/2)² is positive,
since s_2<=37/10 and (x-1/2)²<=49/400.
Reflection gives the negative x root. Each of the three
abscissae gives two positions, proving the upper bound is sharp.
The inequalities are replayed in
`verify-anisotropic-test-boundary.py`.

For clarity the balanced pair count at all eta>0 can be
specified exactly. Let u>1/2 be the positive exterior
axial root (it is independent of eta), and put
eta_out=((u+1/2)^(-3)+(u-1/2)^(-3))/2.
Then 1<eta_out<2, and the physical counts are
five for 0<eta<=eta_out, nine for eta_out<eta<8,
and seven for eta>=8.

For 0<eta<=1 this count follows directly from the previous
scalar equation: if eta<1, F' is strictly negative, and
if eta=1 F is affine. At x=0 y²=eta^(-2/3)-1/4>0.
For eta>1, F is odd and F''' is positive on the symmetric
positive-distance interval. Moreover
F'(0)=(8/3)(eta-1)eta^(-5/3)-2<0:
the factor (eta-1)eta^(-5/3) attains its maximum at
eta=5/2, and there it is smaller than 3/5.
It follows that F''>0 for x>0 and there is exactly one
positive root of F, simple, before its pole where s_1 tends
to zero. It lies beyond x=1/2 because F(1/2)<0. This
root depends continuously on eta>1 and diverges as
eta decreases to 1, since F tends to -2x on bounded
x intervals. Its y²=s_2^(-2/3)-(x-1/2)² is then negative.
The only way that y² can vanish is at the unique positive
exterior axial position u with eta=eta_out; the equation
at y=0 would be the already classified axis test and W=eta.
The eta=2 witness above has y²>0, so continuity shows
there is such a crossing with 1<eta_out<2, and no other.
The central x=0 pair exists precisely when eta<8.
This proves the counts also at both threshold values.
The off-axis roots are simple in the balanced case because
F' is nonzero at each admissible abscissa and recovering
the nonzero y is regular.

## Relation to the six-body argument

The result belongs only to the zero-weight boundary where
exactly two weights have positive limits. The noncollinear
interior three-weight bound and one-positive nested regimes
use separate arguments. The anisotropic model and related
equal-light numerical/analytic results are described in
[Moczurad–Zgliczyński, Sections 5–7](https://arxiv.org/html/2109.09110v1);
no priority claim is made here. The contribution to this
Draft is a sharp upper bound and a direct local isolation
check for one of its boundary charts.
