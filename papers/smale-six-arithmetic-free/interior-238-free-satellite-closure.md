# Exclude nine-edge type 238 (three common satellites and one free point)

Author proof, not independently reviewed. Hubs A,B share three
fixed-radius satellites, and P has no fixed bars. The variable
hub separation d has both zero and infinity places. The
zero-place argument in interior-5907-hub-place.md forcing
X/d->k!=0,1 and Y=O(d^2) uses only the three common satellites
and the hub equations through that step (not the extra P bars).
In particular signed AP and BP vanish on the physical
component at d=0. Use the same algebraic hub gauge.

## Common bounds and phase notation at infinity

With A=(0,0), B=(d,d) in z,w, each satellite is either L
(z=a_i^2/d+O(d^-3), w=d-b_i^2/d+O(d^-3)) or R
(the exchanged columns). Indeed the Cartesian y radical
has its convergent expansion in even powers after dividing
by d, as in the 5911 proof. Write the corresponding total
masses M_L,M_R. P's coordinates are O(d): otherwise dividing
both hub rows by its growing column forces both centre-
corrected P force scalars to tend to zero. Both hub radii
would be bounded, so two-circle projection would give
X=d/2+O(1/d), Y=O(d), contradiction.
Let p=lim(z_P/d),q=lim(w_P/d).

## All satellites in one phase

Orient them all L. If AP tends to zero, both P coordinates
are o(d) by the A row. Then BP diverges and the B w
row has only its same-sign centre terms from A and P
at scale d, impossible. Exchanging hubs and columns gives
the BP version. Hence both P force scalars are bounded.
The A z and B w equations force p!=0 and q!=1. If BP
diverges, the B w balance gives q=1+M_A/m, where m is
the mass of P, so AP diverges too; the A z balance then
gives p=-M_B/m. Similarly an AP divergence gives both.
In that case the d^2 coefficient of centred inertia is
nonzero: the scaled z centre is zero, and its uncentred
coefficient is M_B+m*p*q=-M_A*M_B/m. Contradiction.

Thus both AP and BP have unit distances and p=1,q=0.
Their bounded squares give z_P=d+O(1/d), w_P=O(1/d).
The A z and B w equations divided by d show their signed
inverse cubes are a nonzero constant plus O(d^-2), so
their inverse distances have no term of order 1/d.

Within the three same-phase satellites each difference
is O(1/d). A scaled squared metric at scale d can be
zero only when the pair shares one of its hub radii.
They cannot share both, since at the same phase both
circle-intersection coordinates would then coincide
identically. If only one pair has an equal radius, one
of its force columns is of order d^5 (one coordinate
difference has order d^-1, the other d^-3) and dominates
all forces on one of its endpoints. If two such pairs
use different hubs, an unshared endpoint has the same
contradiction. Thus either no scaled metric is zero
or the three all have one hub radius in common.

If no scaled metric is zero, scale the satellite
coordinates about their common corner by d in both
columns. They have a limiting cluster with O(d^-2)
corrections. All three leading scaled force vectors
vanish: internal forces are of order d^2 and external
ones at most O(d). The signed cluster potential is
therefore stationary and has value zero by homogeneity
at that scaled limit, as in the 5941 proof. Its unscaled
contribution is O(d^-3), with no 1/d term. If all
share one radius, subtract the leading common coordinate
and scale the two columns by d and d^3, respectively.
Distinct other radii give nonzero limiting squared
differences in this scale, and their expansions are even
in 1/d. The potential is d^2 times an analytic function
of 1/d^2, again with no order 1/d term.

The only remaining variable contributions at order
1/d come from A-B and P to the common satellites.
The former is the nonzero real M_A*M_B/d; the latter
have leading squared distances -d^2 and hence purely
imaginary coefficients, even allowing either signed
root. They cannot cancel the real coefficient.
This contradicts U constant. Thus every infinity
place must have mixed phases.

## Mixed phases force P into the two-satellite corner

Orient the phase with two satellites to be L. Its
pair separation has both coordinate orders d^-u,d^-v
with (u,v) either (1,1),(1,3),(3,1); the equal-radius
statements of the previous paragraph give these exact
orders and a common-radius pair cannot share both
radii. Their pair forces grow faster than d in *both*
columns. All other forces at either of the pair
(besides P) are O(d), since their hub distances
are fixed and the opposite-phase satellite diverges
from them. Hence P's force must balance both leading
orders. If its two differences from the first member
have orders d^-a,d^-b, matching force exponents
(a+3b)/2=(u+3v)/2 and (3a+b)/2=(3u+v)/2 gives
a=u,b=v. Therefore P joins L with p=0,q=1.
Its AP,BP inverse cubes are bounded: one numerator
has order d at each hub and the hub force equations
have only O(d) terms. Both its squared distances
are o(d^2).

In every mixed place the A z and B w equations at
leading order now give
sum_R m_i*(a_i^(-3)-1/M)=M_B/M and
sum_R m_i*(b_i^(-3)-1/M)=M_A/M, exactly as for 5911.

## Radicals and the same rational obstruction

If the three satellite square classes admit an
equal-phase place, there is already a contradiction.
Otherwise there is a duplicate unordered pair of
radii with opposite relative phases. If all three
square classes agree, the vertical fixed-satellite
forces are multiples of one radical, as required
below. If the third class is independent, choose
its phase to coincide with either of the opposite
pair. With the majority designated L, either member
of the opposite pair can thus be the singleton R.
The two hub equalities force these two satellites
to have the same ordered radii and equal masses:
if ordered radii were swapped and distinct, the
equations would give m_i*A=m_j*B and m_i*B=m_j*A
with A,B positive distinct, impossible. For identical
ordered radii equality of masses follows from either
nonzero sum. Their opposite vertical terms cancel
exactly at both hubs, so the vertical fixed-satellite
forces again use just one radical.

Now apply the rational cubic argument in
interior-5911-closure.md, Rational cubic obstruction.
It uses only this single-radical form, vanishing AP
and BP at d=0, and the p=0,q=1 infinity phase;
it does not use a fixed P attachment. The hub
equations force AP proportional to d in that
argument, contrary to the o(d^2) squared AP at
infinity. This excludes type 238.
