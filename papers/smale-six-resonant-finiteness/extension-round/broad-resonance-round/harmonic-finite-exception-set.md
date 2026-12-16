# Harmonic resonant arc: all but an effective finite parameter set

This addendum assumes the corrected v4 pole and Puiseux exclusions, as
does the broad energy criterion. It adds an independent restriction
from the *physical* finite-scale limit and extends the harmonic
branch beyond the interval previously certified by one-sided energy
gaps. It neither lists all exceptional parameters explicitly nor
asserts a counterexample at any of them.

For positive algebraic s, put

    a=1, b=s^2, c=s^2/(1+s)^2.

Subject to the same arithmetic place/unit conditions and (1,6,35)
light valuation orders, the physical six-body fibre is finite for
all sufficiently small positive light masses, for all s outside an
explicitly described finite algebraic set E. This does not impose
real comparability of the light masses. The threshold may depend
on s. Both (a,b,c) and swapped/scaled triples at 1/s give the
same calculation, so take 0<s<=1.

## The physical energy is a three-body energy in the small-light limit

Suppose, for a fixed s, physical normalized fibres of infinite
cardinality existed with the three light masses tending to zero.
For each fibre pick a physical point on an infinite component and
use its constant U=I for the subsequent signed pole extraction.
All these real physical configurations are uniformly bounded, via
the projection-gap estimate R^3<=288 M. Pass to a convergent
subsequence after centring. The fixed heavy-heavy distances have a
uniform positive lower bound since all m_i m_j/r_ij are positive
and U has a uniform upper bound. Partition the converging positions
into clusters of equal limit. Each original heavy label is alone
among heavy labels in its cluster, although any number of light
labels can share its limit. Sum the weighted force equations over
that cluster. All internal forces cancel. All inter-cluster
distances are bounded away from zero, so terms involving any light
mass tend to zero. The resulting three limit positions obey the
normalized force equations for exactly the three heavy masses.
Since the light contributions to I vanish on bounded positions,
the limit U_* is the energy of this real normalized three-body
configuration.

The possible values are E_eq(s)=(ab+ac+bc)/(a+b+c)^(1/3) and
three collinear values E_j(s), one per choice of middle label.
For completeness, in the noncollinear three-body case the two
coordinate vectors span the centred plane, so the normalized
weighted Laplacian is the identity there and all distance cubes
are the total mass. In a fixed collinear order, the critical point
of U+I/2 is unique: the Hessian of U in that order is positive
semidefinite, and I/2 is positive definite. Existence follows by
coercivity at infinity and collision divergence. The normalized
solution hence depends real-analytically on positive s by the
implicit function theorem, and is semialgebraic by the ordered
force description with positive denominators. Reversing the
order preserves energy, giving the three choices above.

The signed block limits and the physical E_j must use the *same*
U_*. One rigorous way to ensure this interface is to add an energy
variable constrained to an arbitrarily small neighbourhood of the
selected real limit U_* to the semialgebraic block formula at
every counterexample (choose a parameter also bounding the width
of that neighbourhood); real curve selection supplies the
auxiliary Puiseux arc with residue exactly U_*. No arithmetic
condition is needed after the block extraction.

## A finite list of signed limits

For h in {1,b}, define B_h,P_h,K as in the broad energy criterion.
Let T_h(s) consist of zero and all sixth-root-of-unity multiples
of the following positive real magnitudes:

    B_h,  h c^(2/3),  c h^(2/3),  P_h,  (c/h)P_h,
    B_h |1+3 sqrt(3)|^(2/3),  B_h |1-3 sqrt(3)|^(2/3).

After eliminating two cases discussed below, every possible
remaining limit U_* belongs to T_1(s)+T_b(s). This is a finite
superset, not a realizability result:

* In the small blocks, complete two-fixed scalar/triple cases
  tend to a signed binary or zero. The two-extreme plus tail
  formula gives, in the respective heavy placements, a signed
  B_h, h c^(2/3), or c h^(2/3): if the tail is light, the
  fixed distance cube tends to h+c; if the tail is fixed and
  one of two extremes is light, the tail distance cube tends
  to the tail mass. Every light-only contribution vanishes.
  The finite middle-bond cube is an endpoint mass or their
  sum and gives the same three possible moduli. The fixed
  pair (h,c) can enter at most one such block.
* In an honest two-fixed four side the nonzero limiting
  possibilities are a signed binary, the low-light cube
  being one endpoint mass, or the bounded corner
  r^3/(h+c)=1+-3 sqrt(3) with real physical energy and vanishing
  opposite binary. Pole and zero branches have no nonzero
  limit; the 3:2 unbounded corner gives strictly less than B_h
  and is ruled out by the physical lower bound. The remaining
  binary outcomes are covered.
* In the double-attached partial four, the three-extreme side
  either contributes zero, an endpoint-tail cube, a binary,
  or one of the two heavy cubes c(1-(c/h)^2),
  h(1-(h/c)^2). The last two give P_h and (c/h)P_h,
  respectively, up to a sixth-root phase (using all phases is
  safe when the actual cube is signed negative). In the shared
  fixed tail case each fixed pair can contribute once.
  Both signed side energies add to the physical U_*.

The excluded one-heavy honest four case has either zero energy
(no issue) or a limit on the rays of angles pi/3,pi,5pi/3.
For all 0<s<=1 the maximum possible opposite signed binary is
B_1 and

    L/B_1 = 2(1+s+s^2)*[(1+c)/(1+b+c)]^(1/3)
            >= 2^(2/3) > 2/sqrt(3),

where L=E_eq is the Jensen bound on every physical U_*. Thus
the distance of positive U_* from all three rays is too large
to be covered by the opposite binary. This also gives
L>B_1>=B_b, used above for the 3:2 branch. Any zero limit from
the four side is likewise impossible by L>B_1.

Define E within 0<s<=1 by the equality of any one of
E_eq,E_j to any of the finite analytic expressions in
T_1+T_b, and for the full arc include its images under s->1/s.
This is a fully specified semialgebraic condition over the real
algebraic numbers (the real and imaginary parts of the sixth
roots are algebraic). The description is effective by polynomial
conversions and real quantifier elimination. We next show it is
zero-dimensional without having to run that elimination.

## No equality is an analytic identity

As s tends to zero, every physical three-body branch has
energy U_*= (2+o(1)) s^2. The following direct argument gives
the needed uniform statement for all real branches. Translate
the heavy label of mass 1 to the origin and pass to converging
satellite positions using the uniform bound. If a cluster of
satellites converges to zero, write R_C>0 for the largest radius
in that cluster. Project in the direction of that satellite,
and choose the group above a positive gap in [R_C/2,R_C].
All cut forces from the same cluster have nonnegative projected
component. The unit mass contributes at least 1/(2 R_C^2)
per grouped mass in that direction. Forces from other distant
satellite clusters are uniformly small, and the weighted
left-hand position divided by the grouped mass remains bounded.
This is impossible as R_C tends to zero. Sum the force
equations in any nonzero limiting satellite cluster and divide
by its positive total mass. Other satellite clusters have
vanishing masses and positive separation, and internal terms
cancel. Its limiting position q satisfies q=q/|q|^3, so
|q|=1. Restoring the weighted centre changes the central
position by O(b+c) and the other positions by O(b+c), hence
I/(b+c) tends to one. Finally b+c=(2+o(1))s^2.

On the other hand T_b(s) consists only of terms o(s^2).
Indeed b,c are both asymptotic to s^2, and
1-(c/b)^2 = 1-(1+s)^(-4) is asymptotic to 4s, so
P_b is O(s^3) and all remaining terms are even smaller.
At h=1 the nonzero candidates after dividing by s^2 have,
in modulus, either limit 1 (B_1 and c), zero
((c/1)P_1), infinity (c^(2/3) and P_1), or
|1+-3 sqrt(3)|^(2/3)>2 (the two corner magnitudes).
No term can give complex limit exactly 2, and summing T_b
adds only o(s^2). Thus no equality can hold identically on the
connected interval (0,1). Analyticity precludes it on any
open subinterval. The zero set is semialgebraic, hence a
finite union of points and intervals; therefore it consists
of finitely many (algebraic) points. In particular the excluded
set is empty sufficiently close to zero and in the interval
already certified by the broad energy criterion if one keeps
the actual branch constraints rather than this generous sum
superset. The present conservative definition of E can
include unused coincidences; it is sufficient for finiteness,
not claimed minimal.

The two arcs' Tomar projective witnesses remain as previously
verified. This note does not replace the full cube-arc result,
and it does not yet decide the individual harmonic points
left by E.
