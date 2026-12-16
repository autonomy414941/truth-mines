# Wider effective isosceles primary range

The preceding continuous-isosceles result gives a Draft small-light
six-body finiteness candidate for each fixed (1,1,c) in [1/32,64].
This addendum extends the explicit interval to
**[1/65536,262144]**. For each fixed c in this interval, the
three trailing masses can be arbitrarily unbalanced, provided
each is sufficiently small. This does not give a common numerical
light-mass threshold, nor establish all positive c. The separate
non-effective limiting statements near zero and infinity remain.

The new portions [1/65536,1/32] and [64,262144] have **only
regular simple restricted Hessians** for all primary shapes.
Their certification does not involve any additional exceptional
ratios. The original five exceptional values remain in the
previously certified continuous middle interval.

## Equal endpoint Euler shape: all positive ratios

Take collinear primary sites -1,0,1 with masses a,b,a>0.
The multiplier from the end equation is L=b+a/4 and the
barycenter is zero. Let W=sum m_i/r_i³ at any collision-free
restricted critical point, and let a_i be the primary
positions. At an off-axis point the vertical force yields
W=L and the horizontal force yields sum m_i a_i/r_i³=0.
These equal outer masses must be equidistant from the test
point, so its horizontal coordinate is zero. An axial
critical point cannot have W=L: it would give the same
weighted position identity and thus the collision at zero.
At an axial test the horizontal/vertical Hessian entries
are L+2W and L-W, distinct and nonzero.

At an off-axis test write its height magnitude as y>0.
The Hessian is a positive weighted sum of rank-one
source directions because W=L. The source directions
span the plane and hence it is nonsingular. To be scalar
its two diagonal entries would have to agree, giving
b/y³=2a(1-y²)/(1+y²)^(5/2). This forces y<1, but then
the equilibrium equation W=L is impossible:
2a/(1+y²)^(3/2)+b/y³ > a/4+b.
Thus this Euler shape requires no computer interval
check, including highly unequal positive a,b. This
argument concerns the Hessian, not novelty of the
equilibria or enumeration in the equal-endpoint model.

## Force and Hessian in a rotating test basis

For the other Euler shape and equilateral primaries use
exact dyadic spatial/parameter boxes and normalize the
primary mass sum to one. As before their sites and
barycenter lie in [-1,1]^2 and the multiplier L is
between 1/6 and 32, checked on each slab. Outside
[-4,4]^2 the linear term dominates.

The important new checks exploit exactly the cancellation
of a near-single-primary radial field, which becomes
large relative to the transverse force in the tails.
Choose a reference primary q_0 and write d=x-q_0,
s_i=q_0-q_i, W_i=m_i/|x-q_i|³, and
F=(L-sum W_i)d+sum (L m_i-W_i) s_i.
The torque d-perp dot F excludes zeros independently
of the radial compensation. If F=0 and d is nonzero,
the scalar factor in the Hessian identity satisfies
L-sum W_i=sum (W_i-L m_i)(d dot s_i)/|d|².
Thus at a potential root, we can enclose the Hessian
in the orthonormal basis d/|d|,d-perp/|d| without first
subtracting two large radial terms. Specifically its
non-isotropic summands are
3 W_i / (|x-q_i|² |d|²)
times the outer product of
(|d|²+d dot s_i, d-perp dot s_i).
The same formulas work if the reference primary
is not the dominant one. Both Cartesian and rotated
Hessian determinant and discriminant checks are valid
at every possible force zero. The rotated expressions
are used only when the interval for |d|² is bounded
away from zero.

Collision exclusions are adapted to each parameter
slab. If p is a lower bound for all primary masses
and l for all pair distances, choose a radius r<=1/64
such that r<l and p/r² > 128+1/(l-r)². The inverse-square
contribution of the nearest primary then dominates
the others and the linear term at all distances below
r. Here 128 bounds the linear term within any such
collision neighborhood, because the multiplier is
less than 32 and its distance to the barycenter is
less than 4. The dyadic radius is selected by halving
from 1/64, not by sampling equilibria.

## Replay and interpretation

Run `python3 verify-wide-isosceles-tails.py`. The number
of accepted slabs for the new lower bands split at
1/4096, 1/1024, 1/128 is 1,1,3,10. For the new upper
bands split at 256, 1024, 4096, 16384, 65536 it is
24,34,61,94,208,384. These counts are for verifying both
remaining primary shapes, not numbers of equilibria.
The replay can select a single numbered band with
a zero-based positional argument. It fails if any
band segment remains uncovered or an expected count
differs.

The candidate six-body inference is the one in the
earlier Draft: the companion local-fibre theorem near
regular simple restricted points covers any positive
small trailing masses at a fixed primary triple.
The extension here consists of the exact input
verification on the new ranges. This does not
formalize or independently review the six-body
analytic theorem. The analytic Euler-middle check and
the rotated interval formulas also do not establish
nondegeneracy for unrestricted unequal primary
masses away from the stated certification.
