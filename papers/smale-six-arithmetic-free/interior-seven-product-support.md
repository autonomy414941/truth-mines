# At least four seven-products vary on any hypothetical physical six-body arc

Author proof, independent audit not completed. This is a
route separate from fixed-distance profile enumeration:
it applies even if all fifteen individual distances
vary. It supplies a necessary union-of-poles target
for the exceptional-mass first-limit classification
of Chen--Tong, arXiv:2610.23329v1, whose abstract leaves
exceptional masses to Part II.

For each edge ij let X_ij=r_ij^2 and let P_ij be the
seven-product of X_ij with the six X-products on the
complementary four labels. In a Laurent valuation
write x_ij=v(X_ij), p_ij=v(P_ij), T=sum x_ij,
s_i=sum_{j!=i} x_ij, and P_i=sum_{j!=i}p_ij. Direct
counting gives
    p_ij=2*x_ij+T-s_i-s_j,
    sum p_ij=7*T,   P_i=3*T-2*s_i.
Thus
    28*x_ij = 14*p_ij+4*sum p_ij-7*(P_i+P_j).
These identities also hold as multiplicative monomial
identities after integer exponent clearing. In particular
if every P is fixed, the same is true of every distance.

Let S be the support of the nonconstant P functions on
the complete normalization. Every such label has a
negative valuation somewhere, since a nonconstant
meromorphic function has a pole. The planar
Cayley--Menger relations on all four-point subsets
require tropical balance: in each nonzero determinant
the minimum valuation among its distinct monomials
is attained at least twice. Substitute the linear
p-to-x formula above. The exact rational arrangement
check `verify-seven-product-sparse-support.py` shows:
* With one or two variable P labels, no negative
  coordinate of p is possible.
* With three variable labels, the nonmatching types
  are star, triangle, four-vertex path, and a
  two-edge path plus disjoint edge. The only negative
  direction permitted is (-1,-1,-1) on the star.
  (A three-edge matching is handled below without
  using this filter.)

The script explicitly constructs and collects equal
monomials of the four-point Cayley--Menger
determinants before substituting coefficients;
different monomials that project to identical
valuation forms still count separately. For two
coordinates it checks all breakpoints and intervals
in each p1=+/-1 chart and the vertical directions.
For three, fix any specified negative coordinate
to -1. The equality lines of all surviving forms,
their vertical lines and intersection x coordinates
partition the plane into slabs and boundary
verticals. For each take a representative x,
then all height breakpoints and intervening samples
in y. Order comparisons are constant in each
resulting cell, so this is a complete exact test.
For the star the unique passing negative sample
has both coordinates exactly on their grid
boundaries and is its own zero-dimensional cell.

## The remaining star direction contradicts a force row

Label the variable products AB,AC,AD, and the remaining
bodies E,F. Scale valuation units so the direction
p=(-1,-1,-1) produces the following integer x orders
by the 28x formula (i.e. multiply all x orders by
28): all distances squared within A,B,C,D have
order 2, AE and AF have order 9, pairs from
B,C,D to E,F have order -5, and EF has order -12.
Place A at zero by translation. Let N be the
largest pole order among either coordinate of
E,F (N>0 since EF diverges). Choose the pole
column z and, say, E attaining it; bounded other
choices of gauge are not required. E's strong
A force then has growth N+27/2. F cannot match
that order: if it had z pole order N too, both
w complementary orders would be N+9 and EF
squared would have order at least 9, impossible.
If no body among B,C,D has z pole order at least
N+21/2, then their z forces, with squared
A metrics of order 2, have growth strictly
below N+27/2, and the linear centre term
also has strictly lower growth. This leaves
the E force unmatched in the A row.

But such a body j in B,C,D with z pole order
N_j≥N+21/2 is impossible directly by metrics.
Its w coordinate has order N_j+2. Since EF
squared has order -12 while the z difference
of E,F has order at least -N, their w difference
has order at most N-12. At least one of E,F
then has a w coordinate of order at most N-12.
Against that point, j's z difference is
dominated by its own pole, and j's w difference
by the other point. Its squared distance thus
has order at most -(N+21/2)+N-12=-45/2,
contradicting the required -5. No star pole.

## A three-edge matching cannot be the support either

If p is supported on three pairwise disjoint
edges, the inverse identity forces their three
individual squared distances all proportional
on the physical arc, and within each pair of
two matched pairs the four cross squared
distances are proportional to each other.
Indeed the valuation coefficients in the formula
are identical within each such class. The
quotients have divisor zero globally, so the
constants of proportionality are strictly
positive from the physical arc.

For any two matched pairs A1,A2 and B1,B2,
consider a cross squared distance divided by
the first pair's squared distance. If nonconstant
it has a zero on the complete curve. Rescale
over a finite square-root cover so the first
pair's squared distance is always 1 and put
its points at (0,0),(1,1) in isotropic columns
(only ratios are used here). The second pair's
squared distance is a fixed positive constant,
while all four cross metrics tend to zero.
Subtracting the two equations for each B
position shows its coordinate sum tends to 1
and its product tends to zero; hence both
coordinates are bounded and its limit is
either (1,0) or (0,1). The relative squared
metric for the two B points tends to either
0 or -1, contradicting that fixed positive
constant. Thus the cross/internal ratio is
constant for each pair of matched pairs.
Then all fifteen squared distances are
positive constant multiples of one squared
distance on the physical arc. Constant
normalized inertia forces that common
factor constant as well. No matching arc.

It follows that at least four distinct seven-
product labels must have poles somewhere
on a hypothetical physical six-body curve.
Thus a fixed positive mass vector for which
the complete first-limit conditions permit
negative orders in at most three distinct P
labels cannot support any physical arc. This
does not say the fourth pole labels occur at
one place, nor does it establish the required
label bound over the full exceptional-mass
arrangement.

## What a label-level refinement must add to Part I

Chen--Tong [arXiv:2610.23329v1, §1 and §2](https://arxiv.org/html/2610.23329v1)
define a positive-point first limit to be any Puiseux
place on a signed algebraic curve through a physical
arc with some P pole; equation (3) is exactly the
product used here. Their §6 explicitly leaves the
exceptional positive masses open. The labels at
different pole places of a single curve are therefore
available to our global obstruction without choosing
any single preferred first limit.

The coarse stroke-path connectivity bound of their
Lemma 5.1 is too weak for the label-union exclusion.
I computed the potential negative label counts for
all 40 surviving diagrams using the
[Aquino--Michaels exact numbered matrices](https://github.com/no-way-labs/smale6-residual/blob/07f6c99/data/reference/paper_diagram_matrices.json)
and Chen--Tong's per-edge lower bounds 2,0,-1,-4.
The candidate count ranges from 11 to 15 in every
diagram: 3 diagrams have 11, 1 has 12, 4 have 13,
10 have 14, and 22 have 15. The standalone script
`verify-chen-tong-coarse-product-labels.py` reproduces
that screen when passed the pinned graph JSON.
Care is needed: these are conservative supersets,
not feasible labelled poles. This negative result
means no closure here follows from connectivity
alone.

A full next refinement needs (a) un-orbited positive
mass conditions for the original labelled matrices
(not just orbit products), (b) a certified list of
negative product labels on each refined order chart,
and (c) compatibility across charts at the *same*
six fixed masses. The ≥4 rule excludes any residual
mass stratum on which (a,b) supply a union of at
most three labels; when the union is bigger one can
also check whether their exact order vectors, plus
the nonnegative-place order vectors, can balance
coordinate by coordinate. This is stronger than
testing each chart separately or assuming every
strongest label is a varying distance, and does
not cover those larger unions without more work.

## Three four-product supports are also excluded by Lorentzian rank

The monomial inversion has a further real geometric consequence.
On a positive physical arc, form the symmetric zero-diagonal
matrix W with W_ij=sqrt(P_ij)>0 for i!=j. Write
K=prod_e P_e and K_i=prod_{e incident to i} P_e.
The exact multiplicative inversion formula is
    X_ij = W_ij * K^(1/7) * K_i^(-1/4)*K_j^(-1/4).
Thus W is positively diagonally congruent, up to a positive
scalar, to the squared-distance matrix X of six points in
the real plane. In particular W has rank at most four and
one positive eigenvalue, with all other nonzero eigenvalues
negative. This follows directly by factoring X as V H V^T,
with row V_i=(1,x_i,y_i,x_i^2+y_i^2) and bilinear form
H(u,v)=u_1*v_4+u_4*v_1-2*u_2*v_2-2*u_3*v_3 of
signature (1,3); positivity of an entry ensures a positive
eigenvalue. A four-point principal block is invertible
unless the four points lie on a generalized circle
(an ordinary circle or a line): independence of their
four lifted rows fails precisely when one nonzero linear
relation among 1,x,y,x^2+y^2 holds at all four. Every
three-point principal block is invertible, since its
determinant is twice the product of its three positive
off-diagonal entries.

Suppose four anchor labels J have all their W edges fixed,
and their block B is invertible at any point. Then B is
constant and invertible throughout, and away from J the
Schur complement of W is identically zero. Let v be the
column to any exterior point, restricted to J. It satisfies
v^T B^(-1) v=0. If exactly one entry of v were nonconstant,
it would take infinitely many values on the real arc;
the quadratic along the corresponding affine coordinate
line would therefore vanish identically. In a Lorentzian
form with one positive direction, two null vectors
orthogonal to each other are proportional: diagonalize
and apply equality in Real Cauchy--Schwarz. Consequently
every affine line contained in the null cone lies in one
ray through zero. The line for v cannot do so because
all its other entries are fixed and positive. This rules
out an invertible B whenever an exterior vertex has exactly
one varying W edge into J. If neither exterior point has
any varying edge into J, the off-diagonal Schur equation
fixes their mutual W as well, so a nontrivial support also
rules out an invertible B in this case.

As a result, each such four-set is on a generalized circle
throughout the physical arc. Any two such subsets with
three shared distinct positions lie on the same generalized
circle (three distinct collinear points uniquely determine
a line, and otherwise determine a circle). Once five
points are on a generalized circle, their W matrix has
rank at most three. If they have exactly one varying
W edge among them, choose a three-point block excluding
one endpoint and including the other. Its signature is
(1,2), and the same null-line argument forces the supposed
one varying entry fixed. This is a contradiction.

Using the exact support inventory
`verify-seven-product-lorentz-support.py`, three four-edge
supports force such a five-set:
    {01,02,03,12}, {01,02,03,14}, {01,02,03,45}.
These results use real positive distances but no Newtonian
force computation. The other six four-edge graphs are
not closed by this test. The four-product threshold has
therefore not been raised universally.

## Five more four-product profiles

A useful chart comes from inversion through any vertex
F. In the positive configurations apply ordinary
inversion about the position of F; its remaining
squared distances are X_ij/(X_iF*X_jF). A common
positive similarity scale, obtained from the diagonal
congruence above, thus makes their squared distances
exactly
    L_ij = W_ij/(W_iF*W_jF).
This chart extends algebraically to the complete
curve up to a finite square-root cover and direct
isometries. It can equivalently be checked directly
in isotropic coordinates by taking the reciprocal
of each coordinate difference from F and then
rescaling. The sign of the similarity is irrelevant
to squared distances. In particular, if F has no
varying product incident on it, the new five-point
squared distances vary precisely on the remaining
product support, and their orders are p_ij/2.

For a four-edge star, invert through the one unused
vertex. The four leaves of the star have all their
interdistances fixed, so fix their coordinates by
direct isometry; they are real and distinct, and
hence distinct in each isotropic column. The star
centre alone moves. At every product pole it has
a coordinate pole. If both columns pole, all four
p orders are equal and negative. If just one poles,
the other column's finite limit can match at most
one fixed leaf, so three negative orders agree
and the fourth is at least their common value.
The exact affine line screen in
`verify-seven-product-four-support.py` says the
only such negative valuation vector allowed by the
original six-point Cayley--Menger conditions is, up
to scale and permutation, (-1,-1,-1,0). But the
local star-three force contradiction above used
only that order vector at one place, not global
constancy of the fourth product. Thus no star-four.

For a four-cycle support, invert through one of the
two isolates. The other isolate has all four radial
distances to the cycle labels fixed, and the two
non-cycle edges are fixed opposite pairs. In each
pair the relative rotation around the isolate is
constant: its coordinates have fixed norms and
their mutual fixed squared distance fixes the two
possible relative phases. Choose the physical arc
continuously. Each pair has one common rotation
function; every cross squared metric then has the
form c0+c1*e+c2/e for the relative rotation e,
with c1,c2 nonzero (all pivot radii are nonzero).
Any pole of a cross metric forces e pole or zero,
and thus all four cross orders equal and negative.
The exact planar test rejects (-1,-1,-1,-1) on
this four-cycle.

For a triangle plus an edge, invert through the
isolate. The two labels on the edge are hubs with
three satellites of fixed positive radii to both.
At a pole of the hub squared distance take the
usual isotropic gauge A=(0,0),B=(d,d) where d is
unbounded. A satellite of squared radii a_i^2,b_i^2
has phase R or L: coefficients in R are
    z_i=d-b_i^2/d-a_i^2*b_i^2/d^3+O(d^-5),
    w_i=a_i^2/d+a_i^2*b_i^2/d^3+O(d^-5)
and L exchanges columns. Opposite-phase satellite
squared distances diverge at the same order as d^2.
Same-phase ones vanish at order 2 or 4 in units
v(1/d): if both squared radii differ, each
coordinate difference has order 1; if exactly
one agrees, that column has order 3 by the shown
expansion and the other order 1. If both radii
agree, equal-phase satellites coincide identically
as the same root of the quadratic, not allowed.
Thus with hub product order -1 after scaling,
the three other orders are either all in {1,2}
or two -1 and one in {1,2}. The exact filter
leaves just two -1 and one +1.

Call the hub labels 3,4, the same-phase satellites
0,1, the opposite-phase satellite 2, and the
isolate 5. In the *original* physical curve
28 times the squared-metric orders, in that
unit convention, gives x_34=-8, x_23=x_24=13,
x_i3=x_i4=-1 for i=0,1,5. In the original
hub gauge (0,0),(d,d) the pole order of d is
4, after scaling valuation units by 28.
The three bodies 0,1,5 have coordinates O(d):
their coordinate product has order -1 and
their sum is d+O(1/(d*t)) from their two
hub distances (here v(t)=1). Body 2 has
both its hub metrics tending to zero, hence
a crossed scaled phase, also O(d), with an
order-d difference from hub 3 in one column.
Its force in that column at hub 3 has growth
4+3*13/2, while every other force and the
centre term is at most order d. Contradiction.

For a five-vertex path 01,12,23,34 support,
invert through the isolate. In the transformed
five-point geometry 0,2,4 are a fixed triangle,
with two movers 1,3 forming a fixed bar between
fixed radial bars to 4,0 respectively. Choose
a pole of product 01 so mover 1 poles. Each mover
has only one possible pole column by its pivot
bar. If both pole, their mutual bar forces
the same column; their complementary limits
are distinct (the two pivots), so they have
the same leading pole, and all four variable
metrics have equal pole order. If only mover 1
poles, metrics 01,12 have equal poles of order N.
Mover 3 is finite, and its complementary
coordinate tends to the pivot 4's with difference
O(t^N) from the two fixed bars ST and 14
(where t is a uniformizer in that chart).
Thus 34 vanishes with order at least N;
23 has nonnegative order. This gives the
affine region (-1,-1,x,y) with x>=0,y>=1.
The exact filter rejects both regions.

For two two-edge paths 01,12 and 34,45, invert
through endpoint F=0; here the W_iF entries are
constant except at i=1. Choose a pole of P_01,
write nu>0 for the pole order of W_01, and
normalize valuations by 2*nu so p_01=-1.
In the inverted chart labels 2,3,5 form a
fixed triangle. Put 3=(0,0),5=(d,d) with
constant d>0, and fix 2's real position.
The metrics of mover 1 to 3,4,5 have exact
zero order nu (their W numerators are fixed).
The first and last force mover 1 to a crossed
limit, say (d,0) after column exchange, with
both coordinate deviations of exact order nu.
Because 2 is a distinct fixed real point,
neither of its coordinates matches the
appropriate coordinate of that crossed point;
therefore 12's inverted metric is a unit and
p_12=-1.

Label 4 has a fixed positive distance to 2.
Its inverted distance to 1 is tending to zero,
and those two centres have limiting differences
units in both columns. Consequently 4 is finite:
a pole in either column would, by its fixed bar
to 2, require the other column to match also
1's limit. Its distance to 1 vanishes by sharing
one or both crossed coordinates. If it shares
only one, then one of 34,45 is a unit and the
other vanishes with order at least nu, since
its vanishing coordinate differs by O(t^nu)
from the corresponding fixed anchor. If it
shares both, the fixed 24 bar gives equal
positive orders for 4's two deviations from
the crossed limit (both relative-to-2 coordinates
are units). To make 14's metric have exact order
nu while 1's own two deviations have order nu,
both deviations of 4 must have order nu/2.
Then 34 and 45 each vanish with order nu/2.
The original product vector must therefore
have its last two entries either (1/2,1/2)
or zero and a number at least 1 in either order.
The exact planar test excludes all these cases.

Combining with the three Lorentzian exclusions,
eight of the nine possible support graphs of
exactly four varying seven-products are excluded.
The remaining four-edge graph is a three-edge path
disjoint from a single edge. This is a precise
labelled obstruction applicable on a general
six-body curve, not a completion of the ≥5
product threshold or of the six-body problem.
