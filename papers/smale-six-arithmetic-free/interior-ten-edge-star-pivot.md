# Ten variable distances: the fixed-star reduction

Author proof, independent review not complete. The inventory
`verify-ten-edge-fixed-graphs.py` gives fifteen graph types for
five fixed distances, covering all 3,003 labeled edge subsets.
Type 103 consists of two fixed triangles sharing one edge and
two free labels. Fix the shared bar by direct isometry and
use the finite two-circle intersections to fix all four triangle
positions. The existing four-fixed-position lemma excludes
this entire type. Here we address the fixed star, type 31.

## Fixed pivot implies fixed mass centre after anchoring one ray

Assume all five distances from body A are fixed. Place A at
zero and use a fixed positive radius to anchor one satellite's
ray by a direct rotation. Complete the algebraic physical
curve in this gauge. With isotropic coordinates z_i,w_i the
fixed radii give z_i*w_i=r_i^2 with r_i>0. At any place
which has a coordinate pole, divide satellites into those
that have a pole in some column and those that do not.
The latter group is nonempty because the anchored
satellite is in it; its satellites all have units in both
columns by the fixed positive radius. Every cross distance
to a pole satellite diverges: its growing column has a
pole and its other column tends to zero, distinct from the
unit coordinate of the finite satellite. Both force
components at such a finite satellite are then bounded,
since the unit/pole factors in the squared metric yield an
inverse cube that decays faster than the pole numerator.
Take the mass-weighted sum of both force rows over all
finite satellites. All internal forces cancel exactly, even
when some signed distances vanish, while external forces
from the pivot and pole satellites remain bounded. Their
total positive mass times either centre coordinate would
have a pole if the coordinate did. This is impossible.
At places without coordinate poles there is likewise no
centre pole, so both centre coordinates are constant on
the complete curve.

Therefore, on the four moving satellites, write
a_i=r_i^(-3). The geometric centre and pivot force
give constant sums
    sum m_i*z_i=C,  sum m_i*a_i*z_i=C2,
    sum m_i*w_i=D,  sum m_i*a_i*w_i=D2.
Indeed the pivot equation is lambda*c in each column;
the anchored satellite terms are constants. The original
real arc gives D=conj(C), D2=conj(C2).

## No arc when at least four of the five pivot radii are distinct

Choose the anchored satellite so that all four moving radii
are distinct. If a nonconstant arc exists, some moving
coordinate has a pole somewhere. Interchange columns so
that there is a z pole. At least three z coordinates
of the movers must have poles: if only one or two had
the maximal pole order, the two homogeneous leading
equations from C,C2, with nonzero positive masses and
distinct a_i, could not both hold. There can be no w
pole because at most one label remains, and the first w
sum cannot cancel a lone pole.

If all four have z poles, then all four w coordinates
tend to zero, so D=D2=0 and C=C2=0. Solve the two
homogeneous z equations for z_3,z_4 as real linear
combinations of z_1,z_2. The coefficients expressing
z_3 are both nonzero: up to nonzero mass and determinant
factors they are differences of the four distinct a_i.
On the real arc the norm |z_3| is fixed, as are
|z_1| and |z_2|. The nonzero coefficient product
therefore fixes the cosine of the difference of the
phases of z_1,z_2. Continuity fixes their relative phase
on a connected subarc. The other linear expressions
show that all four movers then rotate rigidly; A and
the anchored satellite form the other rigid block.
The previously proved two-rigid-block exclusion applies.

If exactly three movers have z poles, let i be the
remaining mover. Its z_i and w_i limits are units,
and taking limits gives D2=a_i*D and D≠0; thus
C2=a_i*C and C≠0 as well. Subtracting a_i times the
first z sum from the second gives a three-vector
closure for the remaining movers, with each coefficient
m_j*(a_j-a_i) real nonzero. Each vector has fixed
positive norm. Therefore their three mutual phases are
constant on a connected real subarc (the cosine rule
or the elementary classification of a triangle including
the collinear degeneracy). They rotate as one rigid
block about A. Their total weighted position is thus
g*e^(i theta) for some constant g, while the remaining
mover satisfies m_i*z_i=C-g*e^(i theta). Because C≠0
and |z_i| is fixed, a nonconstant real theta requires
g=0: otherwise this squared norm fixes the cosine of
a nontrivial rotated angle. The nonconstant physical
arc indeed needs theta nonconstant, since if the three
positions were fixed the first sum would fix z_i.
It follows that mover i is fixed as well, and A,
the anchor, and i form a second rigid block. This
again contradicts the two-block exclusion.

Hence type 31 is excluded whenever at least four of
its five pivot radii are distinct, at arbitrary positive
masses. Repeated-radius regimes with at most three
distinct radii and the other thirteen graph types are
not disposed of by this proof.

## Repeated radii: only the single-radius resonant star remains

For the exact five-edge star pattern one cannot have even
one more fixed satellite distance. This simplifies the
several-radius cases further.

If the five pivot radii have exactly three distinct values,
choose the anchor so the four moving radii have multiplicities
(2,1,1). This is possible for either partition (3,1,1) or
(2,2,1). Subtract the repeated radius factor times C from
C2. This leaves a constant sum of two vectors, one from
each singleton. Both coefficients are real nonzero, and
their vectors have fixed positive norms. If the sum is
nonzero their individual phases take finitely many values
(two-circle intersection), so both positions are fixed on
a connected arc. If the sum is zero the two vectors are
always opposite with equal magnitude, fixing their relative
phase. Either way the distance between the singleton
satellites is constant, contradicting the exact star.

If the five radii have exactly two distinct values,
the two linear sums solve for both radius-class weighted
sums separately. For multiplicities (4,1) choose the anchor
in the class of four. Then the singleton is fixed, making
its distance to the anchor fixed. For multiplicities (3,2)
choose the anchor in the class of three. In the remaining
class of two, the same two-vector constant sum argument
fixes a distance. Again neither case is the exact star.

Thus only a single common radius r remains. At the pivot
the force equation now reads (M/r^3-1)*c=0. If c=0, the
tangential equations of the five satellites on that
circle are precisely stationarity of their pair potential
    sum_{i<j} m_i*m_j /(2*r*sin((theta_j-theta_i)/2)).
Choose a cyclic order and anchor theta_1=0, with
0<theta_2<...<theta_5<2*pi. This domain is convex.
Every pair summand is strictly convex in its angle
difference in (0,2*pi): the second derivative of
1/(2*sin(t/2)) is (1+cos(t/2)^2)/(8*sin(t/2)^3)>0.
The anchored pair terms already make the Hessian
positive definite. Hence this potential has at most
one critical point for that cyclic order, ruling out
a physical arc. The pivot and central forces are radial
here and contribute no tangential terms.

The only unresolved exact-star case is therefore equal
pivot radii satisfying r^3=M and a nonzero mass centre
relative to the pivot. No convexity is claimed in
that case: the fixed nonzero centre introduces tangential
terms even though its location is constant along the arc.

## Completion of the star by deleting its resonant pivot

The final equal-radius case has an exact reduction to five
positive masses. It uses Tomar, *Smale's sixth problem
for five bodies in the plane, with a proof formalized
in Lean*, [arXiv:2610.13100v2](https://arxiv.org/abs/2610.13100v2),
Theorem 1.1 (finiteness of physical five-body shapes for
all fixed positive masses). This note uses the result as
an imported theorem and does not rerun its formal proof.

In the normalized six-body configuration, set the pivot
A at zero, denote its mass by m_A, the remaining mass by
M_s=M-m_A, and the six-point centre by c. The five-point
centre is c_s=(M/M_s)*c. When all pivot radii are r and
r^3=M, for each satellite x_i remove the A force
-m_A*x_i/r^3 from its Newton row. The remaining acceleration
is exactly
    c-x_i+m_A*x_i/M = (M_s/M)*(c_s-x_i).
Thus the five satellites alone form a positive-mass central
configuration, with fixed multiplier M_s/M>0. Finiteness
up to similarity of that five-body system then gives
finiteness up to direct isometry here, since the multiplier
fixes scale (and allowing a reflection at most doubles
the count). Finally, the five satellites lie on the
circle of radius r centred at A, and five distinct real
points on a circle cannot be collinear. The circumcentre
is unique, so recovering A cannot give any new deformation.
This excludes the equal-radius resonance as well as
its centred subcase.

In conclusion the entire fixed-star graph type 31 is
excluded, for arbitrary fixed positive six-body masses.
Together with 103, two of fifteen ten-variable-distance
patterns are now closed in this author proof; the other
thirteen patterns are not resolved.
