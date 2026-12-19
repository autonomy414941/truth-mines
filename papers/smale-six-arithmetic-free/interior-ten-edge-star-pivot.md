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
