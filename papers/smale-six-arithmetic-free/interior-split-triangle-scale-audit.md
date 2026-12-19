# Same-depth split O6+A6 on an exterior-pair scale cylinder

Author argument. This excludes the rival consisting of two
literal ordinary triangles in an O6 group and two auxiliary
w classes of size three, generically on a divisor invariant
under joint scaling of specified two masses. It is distinct
from the O3--A6--O3 path at two different ordinary depths.

Use the established geometry: the two w classes are the two
disjoint ordinary triangles, they have separate z centroids,
and they share at least two z rows. With no shared row the
ordinary force sum on one triangle is nonzero. With just
one shared row at Z its force moment is a nonzero multiple
of Z, impossible since all auxiliary rows are far. In each
triangle exclusive ordinary balance and the metric identity
imply that the three quantities opposite its cyclic vertices,
squared edge masses divided by the directed z differences,
have cube roots summing to zero. We use the necessary
identity and cube-root comparison as proved in the
shared-label triangle path audit. A generic identity on
a scale cylinder must admit a complex Puiseux branch at
scale lambda=0; its base masses are positive. We never
assume that physical configurations persist under scaling.

## Three shared rows

Label both mass triples by the same rows; write them as
a_i,b_i and totals A,B. Common centroids make the cyclic
opposite differences proportional to d_i=B*a_i-A*b_i:
both vectors are orthogonal to 1 and z. If the two
mass vectors are proportional at all scales, proportional
positive triples already impose codimension two in the
ambient mass space and cannot contain a divisor. Otherwise
each d_i is nonzero as a function (distinct rows). The
q_i for the first triangle are proportional to
(a_j*a_k)^2/d_i with i,j,k cyclic.

* Scale two a masses, say a_1,a_2. At zero d_1,d_2 have
  strictly negative limits, d_3 a strictly positive limit.
  The first two q_i have order 2 with coefficients of the
  same sign, while the third has order 4. Cancellation
  between the two leading cube roots would force
  opposite leading q_i, impossible.
* Scale a_1,b_1 in the same matched row. Then d_1 is a
  nonzero linear monomial in lambda (its quadratic terms
  cancel), and d_2,d_3 are at most affine. The first
  q_i has order -1 while the others have order at
  least 1, so it uniquely dominates.
* Scale a_1,b_2 in different matched rows. Then d_1 has
  a strictly negative limit and d_2 a strictly positive
  limit; d_3 is at most affine. The first q_i has order
  zero, and the others have order at least 1. Again
  the first uniquely dominates.

The row and triangle permutations are exhaustive.

## Exactly two shared rows

Normalize the first shared row to 1, the second to t.
For a triangle of masses (x,y,h) at shared rows 1,t
and unmatched row s, put alpha=(s-1)/(t-1).
Its centroid gives

    (t-1)*(y+h*alpha)=-(x+y+h),
    rho=(y+h*alpha)/(x+y+h)=-1/(t-1).

The second triangle has the same rho. Each alpha is
one of the roots of the corresponding shape sextic;
q1=y^2*h^2/(1-alpha), q2=h^2*x^2/alpha, q3=-x^2*y^2.

If two masses scale within one triangle, the other
triangle has constant shape and rho. It follows that
alpha=(rho*(x+y+h)-y)/h is a rational function of scale.
If x,y scale, the shape audit proves that a finite alpha
has a nonzero correction of order 2/3 (and its base
finite limit is impossible when x=y). But the rational
expression is affine in lambda here and has no pole.
If x,h scale, the shape audit shows alpha bounded, so
the pole coefficient in the rational expression
forces rho=1. Its constant value (x+h)/h is strictly
greater than 1, impossible because the alpha limit is
0 or 1-h^2/x^2. If y,h scale, boundedness similarly
forces rho=0, which is impossible for a finite t not 1
in the generic leading chart.

It remains to scale one mass in each triangle. Denote
the other triangle by (u,v,j); the names x,y,h mean
unperturbed positive base values for the first, as do
u,v,j for the other. For a finite branch the constant
rho and its first coefficient are

    scaled x: rho_0=y/(y+h), rho_1=-y*x/(y+h)^2;
    scaled y: rho_0=h/(x+h), rho_1= x*y/(x+h)^2
    scaled h: rho_0=y/(x+y),
              rho_1= h*(alpha_0*(x+y)-y)/(x+y)^2,
                       alpha_0=0 or 1.

These follow by the one-mass shape expansions in the
shared-label path audit. In each case rho_0 depends
only on the two unscaled masses of the triangle, is
strictly between 0 and 1, and is a nonconstant function
of their ratio. The rho_1 is a nonzero multiple of the
scaled mass at fixed other masses, for either allowed
branch. Consequently equality of the constants and of
the first coefficients imposes two independent
relations (or is impossible by sign). In the base
positive mass coordinates the first relation involves
only unscaled masses, while the second fixes the ratio
of the two jointly scaled masses. No codimension-one
cylinder is contained in this locus.

A diverging rho requires scaling x or y, and one
triangle cannot diverge alone. For x scaling put
alpha=lambda^(-2)*D. After dividing q's by lambda^2,
the first two leading contributions to the cube-root
balance are q1'=-y^2*h^2/D and q3'=-x^2*y^2. Thus
D_0=-h^2/x^2. At this value the remaining q2' has
first term -lambda^2*x^4. For the vanishing sum of cube
roots, the derivative of the first root with respect
to D is -R_1/(3*D_0) with R_1^3=x^2*y^2. Therefore
D/D_0 has a first nonzero correction of order 2/3,
whose coefficient cubed is -27*x^2/y^2. Similarly when
y scales, D_0=h^2/y^2, the leading nonconstant root
comes from q2', and the relative correction coefficient
cubed is -27*y^2/x^2. These relative corrections also
apply to rho after removing its leading lambda^(-2)
term, since its denominator has only order-one changes.
The leading coefficients of rho in these two cases are
respectively -h^3/(x^2*(y+h)) and +h^3/(y^2*(x+h)).

It follows that opposite types (one x and one y)
cannot both diverge with equal rho: their leading
signs differ. If both type x, equality of the relative
correction forces x/y=u/v. Equality of the leading
coefficients then gives a second independent condition,
varying h with x,y,u,v,j fixed: h^3/(y+h) is strictly
increasing for h>0. If both type y, equality of the
relative correction gives y/x=v/u, and equality of
leading coefficients gives the independent condition
by strict increase of h^3/(x+h). The use of cubes of
relative corrections only gives necessary conditions,
which suffice; it does not assume the two cube-root
phases were equal.

This exhausts the partitions into the two triangles
and assignments of the scaled pair. The case of three
shared rows is impossible on the cylinder. The case
of two shared rows is impossible or imposes at least
two independent mass relations, so is excluded
generically on any positive-mass pair cylinder.

## Reduction of the remaining opposite-pair ambiguity

Suppose other competing (non-clique or smaller-clique)
profiles have been excluded on a fixed cylinder D, so that
only K4+A5/A6 remain, but possibly with several exterior
pairs. Make the graph G on the six labels whose edges
are the generic possible exterior pairs. Each edge ij has
N_i=-N_j nonzero. Thus any nontrivial connected component
is bipartite, with a single common absolute normal value
on it. A distance between labels p,q crosses the exterior
partition at every pole exactly when its two-element set
contains exactly one endpoint of every edge of G. The
cross-group proof already rules out zeros of that fixed
distance on a complete fibre. To obtain a pole as well,
one must ensure that the two labels do not share a z row
at every allowed strongest pole. That geometric requirement
must be checked separately; the combinatorial cover alone
does not guarantee a pole for the selected distance.

A two-element set as above can be chosen by taking one
entire colour side in each nontrivial component and, if
necessary, using an isolated vertex. If the sum of smaller
colour-side sizes is two this is automatic. If the sum
is one, the only failure would be a star on all six
vertices, with no isolated vertex; that is impossible
since the total log-normal sum vanishes, whereas a star
forces one value on its centre and the opposite on all
five leaves. Thus a failure of the two-element cover
requires no isolates and balanced colour sides in every
component (the sum of smaller sides is three). In this
exceptional combinatorial case the scale torus of D
contains joint scaling on three disjoint pairs. In
fact every edge gives the logarithmic direction ei+ej
by the clique-cylinder result. Along an alternating
path in a connected bipartite component their signed
sum gives ei+ej for any two vertices of opposite
colour. This supplies an arbitrary perfect pairing
between the equal-size colour sides, even when those
edges were not actual pole possibilities. Equivalently,
the pulled-back divisor in ratio coordinates depends
only on the three ratios of the chosen disjoint pairs,
not on their three common scales.

This reduces the combinatorial ambiguity to an explicit
additional scale-invariance test (or to finding another
distance invariant in the balanced case); it does not
exclude such a mass divisor. It also does not remove a
K4+A4 partner with five-label normal support.

One can enlarge G to every opposite-normal pair, even if
some are not pole possibilities. A tangency identity
N_i+N_j=0 implies scale invariance of the irreducible mass
divisor: for a Laurent-polynomial equation f of the
divisor, its Euler derivative (m_i d/dm_i+m_j d/dm_j)f
is divisible by f, hence the hypersurface is invariant
under the corresponding multiplicative action (or apply
the local tangent flow on its smooth locus and take
Zariski closure). Thus all extra edges introduced this way
are valid scale directions. This enlarged graph is a
disjoint union of complete bipartite blocks of equal
absolute normal value, and isolated labels.

If there is a two-label cover and at least one nontrivial
block, there are normally multiple covers. A block with
smaller side two and no other nontrivial block must be
balanced 2+2: an unbalanced block 2+3 would have one
remaining label, which by normal sum would join that
same block, making it 3+3; a 2+4 spanning block violates
normal sum. In the 2+2 case at either chosen actual pair,
both colour sides are covers, giving one of two distinct
W partners of the V labels, but these two candidate
distances could in principle both be matched. Moreover,
if the two outside normals are nonzero, they necessarily
make another opposite pair and the cover condition fails.
If the sum of smaller sides two comes from two star
blocks, either both are size two (then every combination
of one endpoint from each is a cover), or an unbalanced
block must be balanced by the other labels. A size-two
block has normal sum zero, so a size-three block plus
one isolate forces the isolate to join it; size-two plus
size-four cannot balance. Two size-three blocks can
balance only at equal absolute normal value, and then
merge into a 3+3 block. The case of two size-two blocks
and two isolated labels with a cover therefore has those
two isolated normal entries zero. At a fixed pole using
one of the pairs, an exterior label can be compared to
both labels of the other size-two block, and at most one
of those can be in its row for a clique pole.

If there is only one block and it is a star, two or more
isolates produce different covers with the same centre
and a varied W label, so at most one is matched at a
given clique pole. A unique cover is possible only for a
star of five labels and the remaining isolate: up to
scale and sign the normal entries are the centre 1,
four leaves -1, and isolate 3. This forces a binomial
mass divisor with those exponents, by the same scale
directions (or the logarithmic gradient). This specific
binomial and the possibly matched 2+2 cover need separate
treatment; neither is ruled out by the graph observation.

## Three shared rows as a primary detector: codimension at least two

The three-shared-row case does not in fact need a scale-cylinder
assumption to eliminate it generically. Normalize the three shared
rows by the same affine transformation to 0,1,alpha, with
alpha nonzero and not 1. Let x,y,h and u,v,j be the two mass
triples in the same row order, and choose ordinary edge ratios
(-1-theta,theta,1) and (-1-psi,psi,1). The exclusive triangle
cubes require

    h^2/x^2=(1-alpha)*(1+theta)^3,
    y^2/h^2=-1/(alpha*theta^3),

with the corresponding formulas for j^2/u^2 and v^2/j^2
using psi. The ordinary edge ratios are admissible only with
theta,psi nonzero and not -1. Thus all such leading data have
their masses in the image of the parameter space with
five free variables x,u,alpha,theta,psi and four square roots.
All four classes are independent: the valuations at theta=-1
and theta=0 distinguish h/x and y/h, and the valuations at
psi=-1 and psi=0 distinguish j/u and v/j. Hence this open
parameter space is irreducible over C.

For the two auxiliary centroids to vanish before that same
affine change of coordinates, the means in the normalized
shape must agree:

    (y+h*alpha)/(x+y+h)=(v+j*alpha)/(u+v+j).

This is not an identity on the above parameter space. The
automorphism changing only the sign of y/h fixes all other
context and the right side, while the left side changes
unless x+h*(1-alpha)=0. That last equality is not an identity
(e.g. the sign automorphism on h/x, composed if necessary
with the sign of y/h, changes the sign of its nonzero second
term without changing x). Thus the equality of means cuts
the parameter space to dimension at most four. Its image in
six masses also has dimension at most four. Consequently the
three-shared-row split profile cannot be the generic detector
of a mass divisor. This still leaves the split ordinary
triangles with exactly two shared rows.
