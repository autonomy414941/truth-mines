# A six-label ordinary-triangle detector with two auxiliary triples

Author proof candidate for a generic positive mass divisor, conditional
on the earlier exhaustive strongest-depth classification. This is
the O3+A6 profile with auxiliary partition 3+3; it does not resolve
intersections of mass detectors or all six-label profiles.

## Coordinates, real sign and parametrization

Call the literal ordinary triangle A, with masses a_i, and the
auxiliary-only triple B. The three distinct leading z rows of A
are z_i; all are nonzero. The two w classes have fixed values
W,V such that W/V is the negative ratio of their mass totals.
Every B row belongs to A: an unsupported row would have uncancelled
nonzero auxiliary residual. B cannot occupy a single row since
its weighted z sum vanishes. Thus B has three rows, or two rows
with a split pair in one. Let b_i be its row totals, including
the zero in the two-row case, and put k=sum(b)/sum(a). Normalize
the w scale to W=k,V=-1. Let d=b-ka, so the force rows on A are
F_i=-d_i. We have a dot z=b dot z=0 and sum(d)=0. In the
nonproportional case the directed cyclic z differences, opposite
the three vertices, are proportional to d_i. Thus all d_i are
nonzero. We may scale z so that these differences are d_i.
Proportional positive triples, possible only in the three-row
case, already impose two mass-ratio equations.

On a generic real mass divisor, the conormal is real up to
common scale. The B normal entries are m_j V z_j/2; at least two
distinct row coordinates occur there. A's z barycentre then
places all three z entries in a common real line, and the A
ordinary degree entries are real in the same normalization
of the weights. In fact these degrees are minus the opposite
edge weights, since the unsourced exclusive coordinate forces
the three cyclic weights u_i to sum to zero. The other cubic
identities give a_i^2 d_i u_i^3 constant and nonzero. In
particular u_i/d_i all have one sign.

Write u_i proportional to d_i c_i^2 with positive real c_i.
Then sum(d_i c_i^2)=0 and
a_i proportional to 1/(d_i^2 c_i^3). The vector d itself is
proportional to (c_3^2-c_2^2,c_1^2-c_3^2,c_2^2-c_1^2).
If any two c_i coincide all three coincide, by d_i nonzero.
In that case a_i*d_i^2 is constant, imposing two independent
constraints at fixed d in the coordinates (a,d,k), also when
k is solved by b_3=0. Thus that case cannot contain a mass
divisor. Otherwise this gives an irreducible rational
parametrization: two overall nonzero scale factors, the c_i,
and k (or the split fraction, with k=-d_3/a_3). Fixed common
scaling of the c_i can be absorbed by the two scale factors.
The positive branches are subsets of this single irreducible
parameter variety, on which the equations used below are
rational. Its image subject to the necessary detector has
dimension at most five. Any divisorial component it detects
is consequently dense in that image. Positivity is consistent
with both models: c_1>c_3>c_2 gives d_1,d_2>0>d_3; in three
rows k can be large, and in two rows k=-d_3/a_3 is positive
and fills both other rows. Nonzero distinct positions are
required throughout. Individual denominator zeros are not
asserted to be excluded by specialization.

Take z initially (0,-d_3,d_2) and subtract its a-weighted mean.
For the rational witnesses one can set the two scale factors
to 1. Rescale the u_i=d_i c_i^2 by the common factor mu so
that their force at row 0 is -d_0; the force at the other
two rows then agrees, since both force vectors are orthogonal
to 1 and z. The log mass normal is

    N_Ai=k*a_i*z_i/2-u_i,
    N_Bj=-m_j*z_(row j)/2,

where u_i now includes the common factor. Only the two
original triples, among nonempty proper subsets of the six
labels, have identically zero normal sum. The verifier uses
the rational formulas modulo a prime to test nonidentity
for all 60 other subsets, including the singletons. Thus at
generic mass points all six entries are nonzero, any five-mass
projection is dominant, and there is no opposite-equal pair.

## Rival strongest profiles

A purely auxiliary partition normal has more than two
nonempty proper zero-sum subsets (already the unions of
any one positive and one negative whole cell). Single
ordinary-triangle alternatives with fewer auxiliaries have
smaller support, an opposite pair, or would put all six
labels at the same nonzero w site in the O3+A5 one-class
case. The O3+A6 4+2 profile has an opposite pair, so the
only allowed single ordinary-triangle orientation is 3+3
and its partition is necessarily the original A and B,
although which triple is ordinary or how the rows are
matched need not stay fixed. K4+A4 and all smaller single
sourced K4 possibilities have insufficient support.
K4+A5/A6 has an opposite pair or the previously established
centre contradiction. The inherited purely large ordinary
and other mixed K4/O3 classification must still be checked
as part of the independent depth-shape audit. Smaller
mass support relations, including the five-label case of
O3--A4--O3, cannot be identities here.

For a pure split six-edge support, each triangle must be A
or B by its zero normal sum. In an exclusive unsourced
column the three cyclic differences are proportional to
ordinary edge residues, and their other-column differences
are proportional to the opposite squared edge masses divided
by the cubed residues. The necessary sum of the latter
three terms is nonzero in a witness from each rational
chart.

For O6+A6 split into two literal triangles, each of the same
two triples has its own z barycentre, and the prior geometry
requires at least two shared z rows. With three shared rows,
the two centroids give the z coordinates by cross product,
and eliminate the two necessary cyclic cube sums. Test all
six matchings. With exactly two shared rows, fix the shared
coordinates to 1,t. Use the two unmatched row forces, affine
in the common normal scale H, and their cubic resultant in t
together with the six cyclic identities (four nonduplicate
cubic differences), exactly as in the split rank-one audit.
The two-row detector has two matching patterns whose formal
resultants retain the collapsed original auxiliary-only
triangle. In that specialization the two shared rows are the
original rows 0,1; B's unique row collapses into its other
row 0. The scale solving both row forces is the original
one, since the A unmatched force is the original force and
all B ordinary degrees vanish there. Divide the first
resultant by this universal linear collision factor, whose
root is inadmissible for a literal triangle. The initial
degree three and reduced degree two are checked where used.
Test all 18 exactly-two-row matchings after this saturation.

For two different O3 depth groups connected through an
auxiliary group, the six-mass cubic, the cube equation of
the five-auxiliary path, and the shared-label six-auxiliary
path are checked against all 720 label assignments for
each detector chart. In the five-auxiliary path put X=x^2*T,
Y=v^2*S, and C=XY/((S+T)*d^2) as in the mixed-eleven
analysis. A necessary identity is (C-X-Y)^3=27XYC, from
cubing the sum of the two positive cube roots. The disjoint
six-auxiliary paths are still excluded by the two centres of
mass. The shared-label one-variable verifier uses the
previous exact system and removes one additional collision
factor in four assignments, only for the two-row detector.
In those assignments x is the original A vertex 0, E the
singleton B vertex in row 1, the two B duplicates are on one
triangle wing and the other two A labels on the other. With
the chart where A is the first wing, write r=z_1/z_0 and
k'=V/W. Then r=-b_0/m_E, k'=-sum(a)/sum(b), so
(r-1)(k'-1)=sum(all masses)/m_E as in the path equations.
The remaining coordinates are the original two centroids.
At this specialization the B wing collapses (k'=l), has
all its ordinary degrees zero, and both unmatched row
forces vanish (the other is the original A force). Thus
the cleared first force has the collision factor k'-l.
The reversed orientation gives r-s instead. These factors
are removed before checking the degree-preserving quotient.

## Cross-triple distances

At every matching strongest pole the two w sites have depth
-2*gamma, with different nonzero leading coefficients; both
triples are entirely auxiliary with all z sites of depth
gamma. An A--B distance in distinct z rows therefore has a
pole (squared distance of depth -gamma).

An A--B distance could vanish only for equal z rows, with
z difference depth alpha>2*gamma. The corresponding w force
has order (3*alpha-2*gamma)/2>2*gamma. Internal ordinary
A edges have both depths gamma and hence w force order
2*gamma. Edges meeting distinct z rows have w-depth at most
gamma (a deeper value would strengthen their ordinary
order), hence their w force is also at most 2*gamma.
If the matching B row contains one B label, the A endpoint
has no balancing term at the requisite order. If it has two
B labels, the two A--B z differences must have equal maximal
depth alpha to balance at A. Their mutual B--B z difference
has depth at least alpha, and their mutual w difference has
depth strictly greater than -2*gamma. That B--B force exceeds
both A--B terms and cannot balance at either B label. Thus
all cross-triple distances are nonzero at all matching
strongest poles. The argument is unchanged if B is the
ordinary triple at a second strongest pole.

On a complete fixed-mass physical curve any cross-triple
distance zero gives positive strongest order, hence just
such a matching pole and a contradiction. The cross-triple
distance functions would therefore all be constant, which
is impossible at the displayed distinct-row poles. This
gives the generic divisor exclusion conditional on the
strongest-pole classification just cited.
