# Interior vertical-component audit

> **Second author correction: triangle source signs.** The ordinary force
> defect at the extremes of a real leading triangle is not generally
> opposite. At an incident endpoint the sign of a cyclic denominator can
> reverse while the undirected residue does not. All exclusions that used
> the contrary assertion, including the lower bound of nine edges on mixed
> partner poles, are withdrawn unless explicitly recovered in the final
> section. This is separate from the earlier orientation correction.


> **Author correction: direction and power.** Several historical exclusions
> below are invalid as written. The leading inverse-distance residue of an
> undirected edge does not reverse sign when an edge is oriented in the other
> coordinate column. Also a parallel projected side has constant directed
> coordinate difference and gives a squared-residue equation, not the
> cubic one for a singleton side of a projected cycle. See the last section for the corrected
> coarse-class argument, which takes priority over the historical grid
> and direction calculations. It excludes all partner supports of six
> or fewer edges over a purely auxiliary mass divisor.
> None of this note is an independently reviewed proof of the full problem.


Author reduction, not a finiteness theorem. This records what the
one-primary boundary does not address and a separate necessary condition
on a possible codimension-one family of bad physical fibres.

## Horizontal and vertical components

Normalize total mass to 1 and use any of the standard algebraic
noncollision shape charts (distance variables adjoined). Consider a
dominant irreducible incidence component X whose generic mass fibre
is finite. Its dimension is five. In a projective closure over the
mass space the component remains irreducible and five-dimensional.
The positive-dimensional fibre locus of its proper projection has
codimension at least two: otherwise over a generic point of a divisor
the inverse image has dimension at least 4+1=5, although the inverse
image of the divisor is a proper closed subset of X. Consequently
a codimension-one family of bad physical fibres cannot be attributed
to horizontal components alone. The argument does not exclude
components whose projection is not dominant.

The mass-boundary theorem does not rule out interior vertical
components by topology alone. For example, in an affine positive
mass simplex take a sufficiently small real sphere around an
interior centre. A disjoint incidence branch can impose the sphere
equation on a shape variable a, impose m=centre+a (linear in m),
and include an entirely free coordinate in RP^1. Add a separate
single-point branch over every mass. Fibres of this model are compact,
finite near each vertex and generically on every affine hyperplane,
but infinite on the interior sphere. This is only a counterexample
to a proposed inference, not a central-configuration example.

## A first-variation test for a vertical component

Use the physical multiplier normalization lambda=1. Let
U=sum_{i<j} m_i m_j/r_ij and I=sum_i m_i |q_i-c|^2, with
c the centre of mass, and put Phi=U+I/2. At central configurations
its position derivative vanishes. The mass gradient at fixed positions is
A_i=sum_{j!=i} m_j/r_ij+|q_i-c|^2/2: in differentiating I the
centre variation vanishes by its defining weighted mean identity.

On a smooth physical incidence branch mapping submersively onto a
smooth mass submanifold B, take local product coordinates (m,t).
For each fixed m the positions vary in a physical fibre; hence Phi
is independent of t because its position derivative is zero.
Differentiating in directions xi in T_m B gives that xi dot A is
independent of t. The virial identity U=I and constancy of Phi also
give m dot A=2U+I/2=5I/2 independent of t. Thus all differences of A
on this local fibre are orthogonal to T_m B and to m. These orthogonal
conditions are independent because mass tangent vectors have sum zero
and m has sum one. In particular for a mass divisor (dim B=4) the
image of A on the local physical fibre lies in an affine line.

In a fixed centre-of-mass gauge along the fibre the single derivative
can also be evaluated without a self-velocity term:
A_i' = sum_{j!=i} m_j (q_i-q_j) dot q_j'/r_ij^3.
This follows by cancelling the q_i' terms using the physical force
equation. It gives a concrete way to investigate noncollinearity
or pole behaviour of the mass-gradient vector.

A proof that a nonconstant physical curve cannot have such a
collinear mass-gradient image would rule out smooth physical
vertical divisor branches. It would not exclude vertical strata
of smaller mass dimension. Neither step is established here,
and this note does not change the status of the 1+5 proof candidate.

## Pole test for the affine-line constraint

On the normalization of a complex physical curve, the six A_i
are meromorphic with the same signed distances used for the
critical-value identity. An affine-line identity from a physical
arc continues to the entire curve. In particular every Laurent
coefficient of negative degree at every pole must be parallel to
the one mass-gradient direction n. Two nonparallel coefficients,
at one pole or at different poles, suffice to exclude the divisor
case. This criterion does not assume that the mass gradient has a
pole at every pole of the position variables.

In the centre-of-mass gauge, if the most singular part of A
comes only from inverse distances, one uniquely strongest edge is
impossible: its weighted contribution to m dot A is a nonzero
multiple of twice the product of its endpoint masses. If exactly
two edges ij and kl tie at the strongest order, constancy of
m dot A forces their coefficients after weighting by the endpoint
mass products to be opposite. The resulting strongest coefficient
vector is proportional to

    e_i/m_i + e_j/m_j - e_k/m_k - e_l/m_l.

Shared endpoints cancel exactly. Distinct nonparallel endpoint
vectors at two poles would therefore obstruct a vertical divisor.
The finding of such poles is not supplied by the boundary proof.

One can also write the physical first variation as
A' = L(q dot v) - q dot (L v), componentwise, with
(L f)_i = sum_{j != i} m_j(f_i-f_j)/r_ij^3 and v=q'.
This is another form of the displayed derivative, but no available
sign controls this commutator on the shape-Hessian kernel for
all positive masses. Thus neither this linear route nor the
pole route yet excludes vertical components of the six-body
incidence. Both specify testable obstructions.

## Subclass balances at two or three strongest edges

Apply the subclass and depth balances of
[Liu--Liu, Lemma 2](https://arxiv.org/html/2612.21783v1#S3.SS1),
with the ordinary order at the curve point. Use a pole where the
greatest pole order gamma of the ordinary or auxiliary edge weights
is positive. Auxiliary weights are -m_i z_i w_i.

Exactly two strongest ordinary edges and no auxiliary edge at that
order are impossible for positive masses. The depth balances force
the same z and w depths for both edges and opposite leading weights.
In each coordinate column the subclass balance forces the endpoints
of the two edges to join the same pair of subclasses (a subclass
incident to just one strongest edge cannot balance). Orient the
two edges to agree in the z-column. If they agree in the w-column
as well, a pair of matched, distinct labels has both coordinate
differences of strictly higher order, yielding a stronger ordinary
pole. If they disagree, the leading ratio of squared signed
distances is -1. But the opposite leading weights force the ratio
of signed distances to be the negative ratio of the two positive
mass products, whose square is positive. These cases also exhaust
shared endpoints: the shared label belongs to exactly one subclass
in each column. Thus the two-edge gradient observation above is
not a surviving physical pole case.

With exactly three strongest edges, both coordinate depths must
be equal for all three. Their ordinary depth sum is 2 gamma,
whereas the auxiliary one is -gamma. They therefore cannot mix.
If all three are auxiliary, all three noncentral endpoints must
belong to a single subclass in each column, since no subclass
can have just one incident edge. Their z and w leading coefficients
are common, so the three leading weights are one nonzero constant
times three positive masses and cannot balance. If the three are
ordinary, each column's subclass graph has no vertex of degree one,
so consists of three parallel edges or a triangle.

If the ordinary edges themselves are a triangle on labels i,j,k,
both column graphs are triangles. Orient the edges along the same
label cycle. The subclass equations force the leading U weights
to be proportional to the oriented coordinate differences, in
each column. Thus the fourth powers of the leading U weights are
proportional to the squares of their mass products. Their sum must
vanish. After a common complex scaling the three leading weights
lie on the real or imaginary axes; three nonzero terms cannot
balance with one term on either axis. Hence they all lie on one
axis and may be written as a shared factor times signed square roots
of the mass products. The necessary mass relation is
sum_i sigma_i/sqrt(m_i)=0, where sigma_i is the sign of the
opposite edge. In this case the strongest mass-gradient coefficient
is already parallel to the gradient of this resonance condition.
Subleading coefficients, additional pole types, or another idea
are necessary to proceed. No incidence component on this
resonance locus is constructed here.

## Three-edge divisor constraints beyond label triangles

If both column subclass graphs are parallel triples, each vertex
of a strongest edge has one of four pairs of subclass labels, and
no two distinct body vertices can have the same pair (their
distance would have a strictly stronger pole). Only the two
unordered diagonals can cross both partitions, contradiction.

If one column is parallel and the other triangular, after common
scaling the three leading u values satisfy
u_e^3 proportional to +/- (m_i m_j)^2. For the triangular column
use its cycle orientation: the differences are proportional to
u_e; the other column differences are one common value up to sign.
The directions of the u values thus lie on a 60 degree grid. If
they are noncollinear, a strictly positive balance of three
distinct rays requires all three cyclic gaps to be less than
180 degrees. On this grid the gaps must all equal 120 degrees,
and the three magnitudes are equal. This gives two independent
relations among the three mass products.

If both columns are triangular the same calculation gives
u_e^4 proportional to +/- (m_i m_j)^2. A noncollinear balance on
the 45 degree grid has cyclic gaps 90,135,135 degrees, so two
magnitudes are equal and the third is sqrt(2) times either.
This again gives two independent ratios of the mass products.
Independence holds since any three distinct edge-incidence vectors
in {0,1}^6 with weight two are affinely independent.

Thus a generic point on a possible mass divisor with exactly
three strongest ordinary edges must have collinear u and satisfy
a three-term resonance with exponent 2/3 (one parallel column)
or 1/2 (both triangular). It cannot admit two different such
resonance hypersurfaces. To see when they are identical, lift
homogeneously to logarithmic masses. The first hypersurface has
exp(p)+exp(q)=1 with independent edge-exponent differences p,q.
If a second equation agrees on an open subset, it agrees on the
connected first hypersurface by analyticity. Its linear exponents
must vanish on the common kernel of p,q, by positivity and
boundedness along each full line in that kernel, hence are linear
combinations of p,q. Put x=exp(p). Their equation becomes
x^a(1-x)^b+x^c(1-x)^d=1 for 0<x<1. Boundedness at both ends
makes the exponents nonnegative. At each end exactly one of the
corresponding two exponents is zero, and the same monomial cannot
be constant 1. Up to interchange, the equation is
(1-x)^b+x^c=1; first-order endpoint comparison yields b=c=1.
Thus the signed exponent differences must be identical, up to
interchange. In particular 2/3 and 1/2 cannot give the same divisor.

This still allows multiple poles of a fixed resonance type,
and says nothing about four or more strongest edges or a mixed
ordinary/auxiliary pole of that size. This is not an exclusion
of all vertical mass divisors.

## Four-edge mixed pole and purely auxiliary pole classification

Two ordinary and two auxiliary strongest edges are impossible.
A simple depth four-cycle would have one edge of each sign of
each type, so same-type edges are adjacent and their equal depth
sums identify the opposite vertices, contradiction. Since every
edge lies on a cycle, the two pairs are parallel in the depth
graph. They can share a depth in at most one column. If they share
neither, the two ordinary edges balance independently and the
earlier two-edge contradiction applies.

Suppose they share only the z-depth a. The ordinary w-depth
b=2 gamma-a exceeds the auxiliary w-depth -gamma-a. In the w
column the two auxiliary endpoints have the same leading
coordinate. The auxiliary weights are opposite, so their z
leading coordinates are negative positive-mass multiples of one
another and are distinct, nonzero. The three z subclasses (zero
and the two auxiliary endpoint subclasses) each have a nonzero
unbalanced auxiliary residue; at zero this follows because the
two opposite weights are divided by distinct nonzero leading
differences. The two ordinary edges must form a path over these
three classes--a fourth class would have a single incident
ordinary edge and no auxiliary balance. Their four endpoint
occurrences are in a single w coarse class of depth b. If the
middle path class uses two different labels, their z difference
has depth greater than a, and their w difference at least b,
giving a stronger ordinary edge. If it uses the same label,
the two other endpoints must share a w subclass (ordinary
two-edge balance in that column). Their w difference then has
depth greater than b and their z difference depth a, again
giving a stronger edge. Interchange z and w for the other case.

At a purely auxiliary strongest pole, a fixed depth group
connects the centre to its endpoint subclasses. Two or three
endpoints of that depth force common leading endpoint values in
both columns, making a positive weighted cancellation impossible.
Since auxiliary depth sums are all -gamma, distinct z-depth
groups cannot mix in a w group. With at most six labels there
can therefore be only one depth group. Partition endpoints by
their leading z and w classes. Each nonzero coordinate class
must see at least two distinct classes in the other column
(positive endpoint masses and nonzero coordinates). There are
two or three classes in each column. The two subclass equations
state that the cell mass matrix has nonzero left and right
kernel vectors.

In a 2x2 partition all cells are nonempty, and the sums of the
cell masses form a rank-one matrix. A 2x3 or 3x2 partition has
six nonempty cells, one label each, and rank one imposes at
least two independent equations. In a 3x3 partition each row and
column has two labels in distinct cells, so the support is a
simple six-cycle. Its two determinant terms have the same sign,
and the determinant is not zero. Thus only 2x2 applies
generically on a mass divisor, giving the homogeneous irreducible
equation L11 L22 - L12 L21 = 0 for four disjoint cell mass sums.
The positive and negative monomial support graphs recover both
diagonal cell partitions, so this fixed mass divisor determines
the cell partition up to square symmetries.

No generic vertical mass divisor can have only purely auxiliary
strongest poles on its physical curve. If one occurs, fix labels
i,j from opposite cells of its partition. Their z,w differences
both retain the common leading depths, so r_ij has a pole there.
It is nonconstant and has a zero elsewhere on the projective
curve. At a generic mass vector, any purely auxiliary strongest
pole would have to use the same cell partition and would again
make r_ij have a pole. This is incompatible with the zero just
chosen (where gamma>0). Thus an ordinary or mixed strongest
pole must occur. These deductions do not yet handle all ordinary
poles of four or more edges or all mixed poles of five or more.

## Some four-ordinary-edge divisor restrictions

If only four ordinary edges attain the greatest order, all four
must share a single depth pair; a separate size-two depth pair
would balance independently in both columns and give the earlier
contradiction. The two subclass graphs have minimum degree two.
Their types are a parallel quadruple, a path of two double edges,
a triangle with one doubled edge, a quadrilateral, or two disjoint
double edges. In particular two edges parallel in one subclass
graph cannot share a physical body: their other endpoints have
strictly higher depth in that column and at least the original
depth in the other.

A column of four parallel edges cannot coexist with a column
having a parallel pair incident to a degree-two class: opposite
leading weights would give the two-edge contradiction. Against a
quadrilateral, orient around the quadrilateral. Write its leading
differences as w_e proportional to u_e and the parallel differences
as z_e=eps_e z_*. Then sum u_e=sum eps_e u_e=0 and
u_e^3 is proportional to eps_e M_e^2, with M_e the endpoint
mass product. Mixed eps gives an impossible singleton sign group
or an opposite pair with equal cube sign. Constant eps gives
three 120-degree rays; the four terms split 2+1+1 and the two
singleton products must be equal. The sum of the remaining two
products raised to 2/3 equals the singleton power. This is a second
independent condition: on the logarithmic equality hyperplane,
the later exp-sum cannot identically equal one, since both
positive terms would have to be constant along every tangent
direction. The two nontrivial exponent differences of three
distinct edges cannot both be proportional to the hyperplane normal.

Against a doubled triangle, orient the undoubled triangle.
The two copies of its doubled side must have opposite eps (same
orientation in both columns would give a stronger edge). Each of
the sign groups then needs two terms, opposed in leading weight.
In each opposed pair the z signs and u squares are equal, hence
the leading w difference along the doubled side divided by
that on the other side is a positive mass-product square ratio.
The doubled-side difference is consequently positive-aligned
with each of the two other sides, contradicting their sum zero.

If both columns partition the edges into two parallel pairs,
equal pairings give the two-edge contradiction. With different
pairings the only pairs of edges allowed to share a physical
body are the two pairs left over. Four edges on at most six
labels need both these identifications, yielding two actual
two-edge paths. In each column their two middle labels lie in
the common subclass of the two parallel edge pairs. They would
give a strictly stronger ordinary edge. If the other column
is a quadrilateral instead, each parallel pair gives equality
of its mass products using u_e^3 z_e proportional to M_e^2.
The two resulting exponent differences are independent: each
has support four with signs +,+,-,- (no shared body), and
proportionality would repeat an unordered edge. Thus they
cannot hold generically on a mass divisor.

For two quadrilateral columns, use a common edge orientation
from the first cycle and compare signs eps_e in the second.
Then u_e^4 is proportional to eps_e M_e^2 and both the plain
and signed sums of u_e vanish. If eps is mixed, both groups
are opposite pairs. If eps is constant but the u values are
noncollinear, the fourth-root rays again force two opposite
pairs. Both alternatives give two product equalities. If one
pair shares a body it gives a positive mass-equality hyperplane,
which is generically finite by [Liu--Liu, Theorem 1](https://arxiv.org/abs/2612.21783).
Otherwise the two support-four exponent differences are
independent. Thus this type needs collinear u and retains a
four-term signed square-root mass-product resonance.

The remaining four-edge ordinary cases include doubled triangles
in both nonparallel columns, and the collinear quadrilateral
case. Mixed five-edge or larger poles are not classified. These
are constraints on a hypothetical bad vertical divisor, not
existence claims or a solution.

### Five strongest edges: two ordinary, three auxiliary

Each edge of the depth circulation lies on a simple cycle. With only five
edges, every such cycle has length two or four. A mixed four-cycle is
impossible by the two depth sums and alternating balance, so the two ordinary
edges form a parallel pair and the three auxiliary edges have one common
depth pair. The only new case shares one column, say z, of depth a. The w
depths are b_o and b_a with b_o - b_a = 3 gamma.

In the exclusive auxiliary w column, each nonzero subclass must contain at
least two auxiliary endpoints. Hence the three auxiliary endpoints have the
same nonzero leading w value W. For any nonzero auxiliary z subclass, the
z defect is proportional to W times the sum of its positive masses; the
origin subclass also has nonzero defect, proportional to the total auxiliary
mass. Total auxiliary residue zero requires at least two distinct nonzero
z subclasses, because their contributions are proportional to mass times zW.
The only way the two ordinary edges can balance at least three nonzero
defects is a path on exactly those three z subclasses. The ordinary edges
form a parallel pair in the exclusive w column. If the path-centre labels
differ they lie in the same z subclass and same coarse w class, giving a
strictly stronger ordinary edge. If they coincide, the opposite w subclass
is shared by the two peripheral labels, which also gives a strictly stronger
ordinary edge. This excludes this multiplicity, not the reverse one.

### Incompatibility of an auxiliary quadric and a three-term ordinary resonance

The positive locus of the auxiliary rank-one 2 by 2 mass-sum quadric is
connected: parameterize by positive rank-one cell totals, positive splits of
each total among the labels in its cell, and independent positive outside
masses, then normalize. An identity on any relative open set thus persists
throughout. If all cells are singletons the quadric is log-linear. Boundedness
of the two positive exponential terms of the ordinary resonance along all
directions in that log hyperplane forces them constant and, by approaching
the origin of log space, both equal to one, a contradiction.

Otherwise lower any constituent t of an aggregate cell to zero, compensating
with another constituent so the total is fixed. If that label occurs in
exactly two ordinary edges, the remaining term has a nonzero limit. If it
occurs in exactly one, that term has order t^beta (beta = 1/2 or 2/3), while
the other two terms are analytic at zero with integer order. Neither is
possible for an identity. Hence each aggregate-cell label occurs in zero
or all three ordinary edges. At most one label lies in all three distinct
edges; factor off its common power if so. All remaining variables actually
present in the alleged monomial identity are then singleton or outside
masses, freely varying on the unnormalized positive quadric by solving for
an aggregate-cell total. Distinct edge monomials cannot satisfy an identity
there. Thus a second pole forced by an auxiliary pole cannot be purely
auxiliary or purely ordinary with three strongest edges, at a generic
point of this quadric. The reverse mixed 3+2 profile remains open: sharing
one depth transfers a nonzero source to the ordinary column, and the
source-free triangle or parallel argument does not apply.

### Ordinary four: two distinct parallel pairs versus a doubled triangle

Use w-cycle directions AB, BC, CA. The two AB edges must belong to different
z pairs, since a common pair would give the two-edge contradiction already
proved. Thus the z pairs are (AB,BC) and (AB,CA). Each consists of four
different actual labels: shared literal endpoint would put the other two
labels in one z subclass and in a common coarse w class. At most six labels
forces the two pairs to share two labels, so they lie in one coarse z class
and share exactly one z subclass Z0 (their unordered subclass pairs differ).
The sets of the two w subclasses of their Z0 endpoints must agree. In the
first pair exactly one of the Z0 endpoints has w subclass B: if both do,
they repeat one grid cell, and if neither does, both opposite endpoints
repeat another grid cell. Similarly exactly one of the second pair's Z0
endpoints is in A. The common set must be {A,B}. For (AB,BC) the two
w-directed edges both go from Z0 to the other z subclass; for (AB,CA) they
both go toward Z0. In either pair, the z difference is therefore equal in
the displayed w orientations. Each pair has opposite residues, so the
squared-residue equation implies w_AB/w_BC and w_AB/w_CA are positive real
numbers. This contradicts w_AB + w_BC + w_CA = 0.

The reverse mixed (3 ordinary, 2 auxiliary) profile has the ordinary
column with an inhomogeneous source at the origin and two distinct far
subclasses. The source-free residue relations cannot constrain this column.
For the unresolved ordinary (doubled triangle, doubled triangle) and
(doubled triangle, quadrilateral) profiles one must instead propagate the
sum, not the individual residue, across the duplicated side.

If both ordinary column graphs are doubled triangles and their duplicate
edge sets agree, denote the repeated edges by 1,2 and orient the edges around
the z triangle. The orientation signs in the w cycle satisfy eps1=-eps2,
by the distinct-grid-cell condition. The two triangle sums now give
sum(u)=sum(eps*u)=0; after exchanging 3,4 if necessary, eps3=eps1,
eps4=eps2, u3=-u1, u4=-u2 (a singleton sign would have zero residue).
Write z_A for the repeated side and w_A for its w counterpart. Circulation
gives z_A=c(u1+u2), w_A=d eps1(u1-u2), and the single sides have product
c d eps_i u_i^2. With M_i the edge mass products, u2^2/u1^2=-M2^2/M1^2.
Using u_i^2 z_i w_i=M_i^2 therefore yields
M3^2=M1^4/(M1^2+M2^2), M4^2=M2^4/(M1^2+M2^2).
The implied log-linear hyperplane from their ratio is nontrivial: the
difference of two distinct 0/1 incidence vectors cannot be twice such
another difference. The first equation, an exponential sum equal to one,
cannot hold identically on this hyperplane (its log origin gives 2=1).
Thus this profile cannot occur generically on a mass divisor. This does
not cover different repeated edge sets.

### Complete-grid replacement: four ordinary edges cannot support a mass divisor

The preceding nonexhaustive classification can be replaced by the finite
grid check here. Work at a purely ordinary strongest pole with four edges.
All depth pairs are identical: different ordinary groups would necessarily
be two pairs, and either group already contradicts the two-edge argument.
In either coordinate column, the projected graph on subclasses has minimum
degree at least two by the projected force condition. A connected projected
graph lies in one coarse class of its coordinate because every selected
edge joins endpoints with the specified coordinate depth. If disconnected
it is two distinct double-edge components, each using four different
actual labels: within a parallel subclass pair a shared endpoint would
force the other endpoints to have greater depth in this column and at
least the selected depth in the opposite column. The two size-four label
sets would have to intersect on at most six labels, contradicting distinct
components. Thus occupied ordinary labels lie in one coarse class in each
column. Their subclass-pair cells are distinct (a repeated cell produces a
strictly stronger ordinary pole). Every pair of cells in different rows
and columns must now be a strongest ordinary edge: its depths are exactly
the common pair. This last completeness condition eliminates spurious
sparse four-edge graphs.

Each column has at most four subclasses and there are at most six occupied
cells, none isolated. Replay verify-interior-four-edge-grid.js to enumerate
all of them with four edges and both projected minimum degrees at least
two. Possible projected side multiplicities, up to swap, are (4,112),
(4,1111), (22,22), and (112,112). The first, second and third have been
handled above (the quadrilateral case gives at least two mass constraints).
For the fourth, both projected graphs are doubled triangles. Orient each
as a three-cycle. Of the four edge signs comparing the orientations, one
sign occurs exactly once for each of the 576 masks. Since both signed cycle
sums are zero, the solitary residue would have to vanish. Hence the fourth
is impossible regardless of the masses. This proves the strongest four
ordinary edges cannot occur at a generic point of a mass divisor. It does
not exclude larger or mixed strongest supports.

### Reverse mixed five: three ordinary and two auxiliary strongest edges

As for the other five-edge mixed case, each type has a single depth pair.
The shared column can be called z. The auxiliary-only w force balance
places the two auxiliary labels in one nonzero w subclass at depth b_a;
call their common leading value W. Their opposite residues put their z
values at A,B with m_A A + m_B B = 0. The ordinary z graph supplies
nonzero defects at three distinct source subclasses: A, B, and the
origin, all in one z coarse class. No ordinary edge can lie outside that
class, since outside needs at least two edges to balance and at least two
are needed to meet the three sources. The exclusive ordinary w graph has
minimum degree two and only three edges, hence is connected in one w
coarse class at depth b_o>b_a. Again the selected ordinary graph is the
complete nonattacking-cell graph on its occupied cells. There are at most
four z rows: the three source rows consume at least one incidence each,
and every additional row at least two. The mixed replay checks the only
(z degrees,w degrees) are (222,33), (1113,33), (222,222), with,
respectively, four, four, and three ordinary labels.

In the star (1113,33) every leaf must be a source, so its central row
is a nonzero fourth subclass. No extra auxiliary pole at that centre
implies w has depth strictly greater than b_a there and hence throughout
the ordinary coarse class. The four ordinary labels and two auxiliary
labels exhaust all six; the w centre of mass cannot vanish, because
the leading term from the auxiliary labels is W times their positive
mass sum.

With two ordinary w subclasses (222,33), if the ordinary coarse class
has w depth greater than b_a the same four-plus-two centre-of-mass
contradiction applies. Lesser depth is impossible at any far z row by
maximality. At exact depth b_a the two far ordinary rows must be the two
auxiliary labels and singleton rows, so the origin row contains the other
two ordinary labels O0,O1. Write z_A=a,z_B=-b in common real units; then
a/b=m_B/m_A. Orient all ordinary edges from the w subclass of O0 to that
of O1, and choose A in the column of O1. The three oriented z differences
have one sign. Therefore the three residues are positive multiples of
three cube-root directions up to one common factor; to sum to zero they
must have equal modulus. In terms of ordinary edge mass products M this
requires M_O0A^2/a=M_BO1^2/b=M_AB^2/(a+b). Thus
m_O0^2=m_B^3/(m_A+m_B) and m_O1^2=m_A^3/(m_A+m_B). Independent
variation of the two origin masses in unnormalized space shows this is
codimension two.

For the last profile (222,222) the literal ordinary graph is a
triangle. If ordinary w depth exceeds b_a the ordinary and auxiliary
labels are disjoint. The sixth label must cancel the leading w moment,
and have z depth greater than a to avoid another strongest auxiliary
edge. The z centre of mass, minus the auxiliary residue equation,
forces m_(ordinary A) m_(aux B)=m_(ordinary B) m_(aux A). The generic
normal in log masses on this quadric is supported on those four labels,
but the ordinary origin label has nonzero log-gradient residue:
its incident sum equals minus the opposite ordinary edge's residue.
This contradicts the normal condition.

Otherwise ordinary w depth equals b_a, and both far ordinary labels
are the auxiliary labels. Orient the ordinary edges along the z triangle;
the w cycle gives three sign comparisons. Since sum(u)=sum(eps*u)=0,
a sign of multiplicity one is impossible. Hence u_i^3 z_i / M_i^2
is constant. In common real z units the directed differences have two
of one sign and one of the other. Three nonzero real signed multiples
of cube-root directions, with that sign pattern, cannot sum to zero
unless all three directions coincide: two directions leave a singleton,
and three directions would require all coefficients equal with the same
sign. After one common complex rescaling, each u_i/z_i is therefore
positive. The ordinary z force defects at the two extremal z subclasses
have opposite signs, whereas the auxiliary defects there have the same
direction (W times a positive mass). They cannot both cancel.

Consequently the mixed with five strongest edges cannot be present at a
generic point of a vertical mass divisor. Six or more strongest edges
remain, as follows.

### All support sizes: the collapsed depth graph is a union of paths

At any vertex of a simple cycle of length at least four, two successive
edges of one type would have the same opposite vertex, since their depth
sums for that type are constant. Therefore every simple cycle of that
length would alternate ordinary and auxiliary types strictly. This is
incompatible with summing the edge depth sums with alternating signs:
one parity contributes only 2 gamma and the other only -gamma. Thus no
simple cycle of length at least four exists, regardless of support size.
With parallel edges collapsed there are at most two neighbours at any
vertex and no cycles, so each component is a path. The depth-sum
circulation, or leaf stripping on each path, makes the residue sum in
every parallel group zero, even at columns shared by two types. In
particular every group has size at least two. This does not split the
force balance at the finer subclasses of a shared column. At support
size six the new cases include a path of three size-two groups, or one
shared column with sizes (2,4), (4,2), or (3,3). The six-label bound
must be combined with the nonzero subclass defects across consecutive
groups; the global circulation identities alone cannot give that.

At mixed support size six, three groups must each have size two. If not
on one path an isolated pair is impossible (source-free ordinary pair
or positive-mass auxiliary pair). For ordinary--auxiliary--ordinary,
the two auxiliary labels cannot have equal leading coefficients in both
columns: the residues are opposite and masses positive. At a shared
column in which both values differ, the auxiliary source is nonzero on
three subclasses, including the origin. The fact that its other column
is also shared does not guarantee the origin defect is nonzero in
general: it equals a sum of the two opposite-column leading values
weighted by the masses. The origin defect vanishes only if those
opposite-column values are also different and weighted opposite.
In that case the auxiliary residue sum gives equal shared-column values,
contradiction. Thus the outer ordinary pair must form a path on those
three sourced subclasses. Its remaining column is exclusive, and the
stronger-collision contradiction for a path against a parallel pair
applies.

For auxiliary--ordinary--auxiliary with ordinary depth (a,b), the
auxiliary groups have depths (a,b-3 gamma) and (a-3 gamma,b). Each group
has an exclusive column forcing the two leading coefficients there equal.
It produces three nonzero defects in the shared column, hence the
ordinary endpoint paths in both columns lie in the respective coarse
classes of the origin. All ordinary labels have coordinate depths at
least (a,b). The four auxiliary labels are distinct and cannot belong
to that set (one coordinate depth is too small in each group). Two
different ordinary edges need at least three labels, beyond six total.
It follows that mixed size six, if any, consists of two groups meeting
in exactly one column. Their respective sizes are (2,4), (3,3), or
(4,2). In the first case the exclusive auxiliary column must have two
size-two far subclasses; if it has one, the same three-source proof as
for two ordinary and three auxiliary edges applies. Multiple far
subclasses allow cancellations or coincidence in the shared column,
so the simple count of three surviving defects no longer suffices.

### Mixed size six: the 2+4 profile is impossible

Work in the shared z column. If the four auxiliary labels lie in one
far w subclass, all their far z defects point in one direction and
the origin defect is opposite. Since each z edge carries defects of
opposite values at its endpoints, two ordinary edges cannot meet a
disjoint far-far source pair. Two distinct far rows are needed by the
vanishing sum of auxiliary residues. Thus the only possible coverage
is a path across the origin and two far rows, already excluded by the
exclusive w parallel pair. This sign argument also justifies the
corresponding coverage assertion for three auxiliary labels.

Otherwise their exclusive w column divides into two far subclasses of
size two. The ordinary two edges must use at least three labels, so at
least one is auxiliary. All ordinary endpoints lie in a single coarse
w class at b_o, which then fixes one of those two auxiliary leading w
coefficients. They also lie in the origin's coarse z class: an edge
outside cannot balance alone and two outside are an excluded
source-free pair. Within the ordinary coarse w class, any ordinary
endpoint in a nonzero z subclass is automatically auxiliary, and
belongs to the fixed size-two w subclass. This leaves at most three z
rows for the ordinary pair. Two z rows would give a parallel pair in
both directions, impossible by the two-edge argument. Three rows give
the path already excluded. (No condition on the individual defects
of the two auxiliary subclasses is needed.)

### Mixed size six: the 4+2 profile reduces to one grid

The ordinary w graph is in one coarse class: if projected disconnected,
it consists of two double-edge components, each on four distinct
labels, impossible with disjoint label sets on six labels. The shared
z sources are the origin and two far rows. If ordinary edges lie
outside the origin coarse z class, there must be two there forming a
source-free projected parallel pair (four distinct labels; if two
share a label, they have the same ordinary coarse w class), and two
at the three sources (at least three distinct labels). These sets are
disjoint, impossible. Thus all ordinary labels lie in the shared
origin coarse z class. There are at least four ordinary labels to
produce four distinct edges. If no overlap with the auxiliary pair,
the six labels are exhausted and the ordinary coarse w class has
w depth greater than b_a, by looking at any far z endpoint and using
maximality or absence of an extra auxiliary label. The w centre of
mass fails. Otherwise every ordinary far z endpoint is auxiliary,
because the ordinary coarse w class now has the auxiliary leading
value. Thus the far rows each have exactly one label, A and B, and all
remaining ordinary labels lie in the origin row.

Put A,B in real z units, of opposite signs. If they are in the same
w subclass, any origin label in another subclass contributes exactly
two edges to this exclusive w subclass, forcing opposite residues.
The squared-residue equations then require the squared edge mass
products to have ratio equal to the ratio of the two z differences
oriented from the origin label, which is negative. Impossible.
If A,B are in different w subclasses, one ordinary edge is AB; the
remaining three arise from origin labels, each adding one edge in an
occupied far column or two in a new column. Only one origin label
can be in each far column, so exactly one origin label shares a far
column and the other lies in a third column. This is the unresolved
doubled-triangle grid. If the origin label O0 shares A's w column,
orient edges AB, O0B, BO1, O1A around the w triangle. For residues
u1,...,u4 with S=u1+u2, projected w balance gives w differences
proportional to S,S,u3,u4. Squared-residue identities then give
u2/u1 real and (u3/S)^3, (u4/S)^3 negative real, with
u3/S + u4/S = -1. Both ratios are negative real (the two nonreal
cube-root directions have positive real part, and one nonreal ratio
cannot cancel its imaginary part against a real one). This reduces
the remaining resonance to one real equation, but does not rule it
out. The (3,3) profile also remains unclassified.

The remaining grid actually satisfies the displayed leading equations at
m_A=m_B=1, m_O0=1/sqrt(2), m_O1=1/2. Take z values 1,-1,0,0;
u=(1,1,-1,-1); and w directed differences
(1/2,1/2,-1/4,-1/4) on (AB,O0B,BO1,O1A).
The four values of u_i^2 z_i w_i are 1,1/2,1/4,1/4 as required.
The two nonzero z-row ordinary defects are both -1/2; the two
auxiliary labels share w leading value -1/2, so their auxiliary
defects are both +1/2. The origin defect then cancels through the
zero sum of all defects. The two remaining labels can carry the
opposite coarse w moment at z leading value zero, with their finer
differences left unspecified. This is only a test of the leading
necessary system. It is not a Laurent solution, not a proof of a
vertical component, and not a counterexample to finiteness. The
fixed mass-gradient normal and next-order constraints are needed.

### The 4+2 resonance is not an auxiliary rank-one mass divisor

In the surviving grid put a=m_B,b=m_A, so in common z units
z_A=a,z_B=-b. Let d=m_O0 and e=m_O1. The squared-residue formulas
on the two repeated sides give r=u2/u1=±d sqrt(a+b)/b^(3/2).
The two negative ratios u3/S,u4/S have absolute values with cubes
e^2(a+b)/(b^3(1+r)^2) and e^2(a+b)/(a^3(1+r)^2), respectively.
Their absolute values sum to one; consequently
e=|1+r|(ab)^(3/2)/(a+b)^2.
On any smooth branch at positive masses both intercept and slope
of the resulting affine relation in (d,e) at fixed a,b are nonzero.

The log-mass gradient residue at O1 is u3+u4=-S, not zero, and
its total support is included in these four labels. If the same
mass divisor admits an auxiliary-only pole, its auxiliary rank-one
quadric must have exactly those four labels as its four singleton
cells: its log normal is nonzero at each constituent of every cell.
At fixed a,b a singleton binomial gives either e proportional to d
or e proportional to 1/d. Neither agrees on an open interval with
a nonzero-slope, nonzero-intercept affine relation. Hence a divisor
arising from a purely auxiliary pole cannot use this six-edge mixed
pole as its second type. This does not eliminate 4+2 at unrelated
mass divisors.

### Mixed size six: the 3+3 profile

The three auxiliary labels share their leading w coefficient, by
the exclusive auxiliary w balance. Their projected z source has at
least two distinct nonzero values and a nonzero origin defect,
and each far defect is in the same direction. All ordinary labels
lie in the coarse z origin class: any outside edge needs at least
a second outside edge to accompany it, leaving too few for three
nonzero defects. Their w graph has either a triple side or three
sides of a triangle, so its labels lie in a single coarse w class.
The complete-grid replay, now allowing four source rows, gives
exactly the same three profiles as in the 3+2 case.

For (222,222) the ordinary labels are three in number. If the
ordinary w leading depth is greater than b_a, all six labels are
consumed and the auxiliary w moment cannot vanish. At depth b_a
the two nonzero ordinary rows are auxiliary rows; both must be
present by the source condition. They are opposite in sign in common
real z units, by the weighted auxiliary z moment. The cube-root
triangle argument used for 3+2 now excludes this case: the two
ordinary extreme defects are opposite and the auxiliary ones are
in the same direction.

For (222,33) there are four ordinary labels, so they meet the
three auxiliary labels, and all nonzero ordinary rows contain
auxiliary labels. If the repeated row is the origin, both far
ordinary rows are singleton. The same equal-modulus cube-root
argument as for (3 ordinary, 2 auxiliary) fixes the two origin
masses independently, with the role of the auxiliary a/b ratio
now given by the total auxiliary masses in the two rows. Those
two origin masses occur in none of the auxiliary sources, so this
is codimension two. If a far row is repeated, direct the ordinary
edges from one w column to the other: the three z differences have
two signs of one kind and one of the other. The cube-root sum
then forces the u/z ratios to share a positive ray. The ordinary
defects at the two far extremes are opposite, unlike the auxiliary
defects.

For the star (1113,33), all four rows are source rows (a nonzero
defect at every leaf and three distinct auxiliary far rows). They
are distinct literal labels by the grid. The three far labels are
the auxiliary labels, because four ordinary and three auxiliary
labels force overlap and the ordinary coarse w class is fixed.
Orient all edges out of the centre, let x_i be the z difference
to leaf i, and d_i the signed auxiliary leaf mass: d_i=m_i at a
far leaf and d_i=-(sum of auxiliary masses) at the origin leaf.
The leaf force condition gives u_i/x_i=k d_i, for common nonzero
k. The common w difference and the squared-residue formula imply
x_i^3 proportional to M_i^2/d_i^2. If the centre is the origin,
all three cubes coincide. The auxiliary first z moment then says
that the three distinct cube-root directions with positive
weights balance, forcing all three far masses equal (codimension
two). If the centre is far with mass a, and the two far leaves
have masses b,c, then x_b^3=x_c^3 and
x_0^3/x_b^3=m_0^2/(a+b+c)^2>0. The auxiliary z moment gives
(a+b+c)x_0=b x_b+c x_c. A positive mixture of two distinct
cube-root directions lies strictly inside their smaller cone,
which contains none of the three cube-root rays in its interior.
This contradicts the permitted direction of x_0.

The mixed 3+3 case consequently cannot occur generically along a
mass divisor. A divisor detected by a purely auxiliary pole must
now have a further pole either purely ordinary on at least five
edges or mixed on at least seven edges. For five ordinary edges the
unshared two-edge argument rules out two depth pairs (2+3). The
projected subclass graph cannot be disconnected, since its size-two
component requires four actual labels and its size-three component
requires at least three disjoint actual labels. Replay the complete
5 by 5 grid check for the three remaining ordinary five-edge profiles:
(5,11111), (122,113), (122,11111), and their transposes. Their mass
resonances are not classified here.

Of these, the (5,11111) profile is impossible. In the nonparallel
column the projected graph is K4 minus an edge, with degree-three
vertices P,Q and degree-two vertices X,Y. The grid replay confirms
that P has two labels, one in each opposite-column row, whereas Q
has one label, and X,Y lie in the row opposite Q. Along each path
P-X-Q and P-Y-Q use w-oriented residues and normalize w_P=0,w_Q=1.
At an intermediate vertex, u/(directed w difference) is constant
along the path. The z differences on that path have opposite signs.
Dividing the squared-residue identities therefore gives
[X/(1-X)]^3=[Y/(1-Y)]^3=-(m_(P in Q's row)/m_Q)^2.
Write the w-oriented sum over the five edges: it vanishes by the
w endpoint balances and summing w differences along each path.
Subtract the z-oriented zero sum: its sign choice flips only the
two initial edges P-X,P-Y, so their residues are opposite. Their
squared-residue formulas then give X/Y=m_X^2/m_Y^2>0.
But X,Y are distinct images under t -> t/(1+t) of two cube roots of
one negative real number (t=-1 cannot give a finite intermediate
coordinate). One is real and the other nonreal, or the two are
nonreal conjugates. Neither pair can have a positive real ratio.
The remaining pure-ordinary five-edge profiles are (122,113) and
(122,11111), with transposes.

### Both five-ordinary-edge profiles over a purely auxiliary divisor

For (122,11111), the four-label grid has two labels O1,O2 in one
z row and labels A,B in the other two. The graph is K4 minus O1O2.
On the w paths A->Oi->B let h_i=u/(directed w difference), constant
at Oi. Normalize w_A=0,w_B=1,w_Oi=x_i. At A/B the direct edge
has residue h1+h2. In the z cycle with directed differences
p=z_A-z_O, q=z_O-z_B, and -p-q, the side sums are proportional
to these three differences. With X=p/(p+q) this gives
h1 x1+h2 x2=(h1+h2)X. The log-mass normal supported on the
four labels has components -(h1), -(h2), (h1+h2)(1-X), and
(h1+h2)X, in order O1,O2,A,B. Over an auxiliary rank-one divisor
it must have four singleton cells, and all components are then
equal up to signs. Hence h1=h2 (the opposite case kills the direct
edge), then X=1/2. In particular p=q and x1+x2=1.
The squared-residue equations along the paths give
t_i^3=(m_A/m_B)^2 for t_i=x_i/(1-x_i); so t1 t2=1 implies
m_A=m_B. Distinct intermediates make t1,t2 the nonreal cube
roots of unity. Then x1^3=x2^3=-1; use h1=h2 in the two
A->Oi squared equations to get m_O1=m_O2. This is codimension
two; it cannot hold generically on the auxiliary divisor.

For (122,113), the five occupied cells, up to coordinate
permutation, are O0=(0,0),O1=(0,1),O2=(0,2),A=(1,0),B=(2,1).
Orient the ordinary edges around the z triangle, with residues
x on O1A, y on O2A, c on AB, d on BO0, and t on BO2.
The cyclic w side sums are c-x-d, t, and y; the z side sums are
x+y, c, d+t. Both total sums vanish, so d=-x and c=-y-t.
Write p,q,r for the cyclic z differences; p,r have positive real
ratio by the squared-residue equations for x,d (opposite residues,
equal directed w difference). Thus q/p is negative real.
The w directed differences are proportional to c,t,y; then the
squared-residue identities at y,t,c show y^3,t^3,(-c)^3 are on
the same positive complex ray. As y+t=-c, the strict positive cone
argument with cube-root rays makes y,t simultaneously positive
in common units. Now r/p=(t-x)/(x+y)>0, hence x is real and
-y<x<t. The normal in the order O0,O1,O2,A,B is
(-x,x,y+t,x-t,-x-y): five nonzero components, two positive and
three negative. A five-label auxiliary rank-one divisor has one
two-label cell and three singleton cells. The components x,-x
must both be singleton: opposite signs preclude sharing a cell,
and if one is in the aggregate its magnitude is strictly smaller
than that of every singleton. The aggregate must use two negative
labels, so O2 is also singleton. But y+t>|x|, contradicting the
equal singleton magnitudes. This eliminates the final ordinary
five-edge profile over that divisor.

Consequently a mass divisor with a purely auxiliary pole forces
some other pole which is purely ordinary on at least six edges,
or mixed on at least seven edges. A six-ordinary-edge pole over
this divisor has one depth pair: a separate size-two group is
impossible and two size-three groups give an incompatible ordinary
triple resonance or codimension two. In a disconnected projection
on one column the only remaining partition is 3+3 (2+4 needs at
least eight labels), and at most six labels then forces disjoint
literal triangles. The opposite column has one coarse class per
literal triangle. If those classes coincide, choose a cross pair
in distinct opposite subclasses (each triangle has different
subclasses along each edge); this pair has strictly lower depth
in the disconnected column and equal depth in the opposite column,
giving a stronger ordinary edge. If the classes differ, the
triangles are independent in both columns and the previous
three-edge exclusions apply. Thus any remaining ordinary six-edge
pole over the auxiliary divisor has a common coarse class in both
columns. Its larger grid profiles and the mixed supports of size
seven and above remain to be classified.

### The ordinary six-edge K4 over an auxiliary divisor

If all six strongest ordinary edges form K4 and each column has four
subclasses, the log-mass polar normal is supported on at most four
labels and nonzero. Thus an auxiliary rank-one quadric with the same
divisor has these four labels in four singleton cells. Relabel to make
its normal proportional to (1,1,-1,-1), so the quadric is
m1*m2=m3*m4. The equal signed degree sums imply
u13=u24=x, u14=u23=y; also P=u12 differs from Q=u34.
In either column normalize the four distinct coordinate values to
0,1,s,t. The force rows at labels 1 and 2 give
P=-x/s-y/t=-y/(1-s)-x/(1-t). Thus if s+t differs from one,
x/(s(1-t))+y/(t(1-s))=0. Substituting this in the first row gives
P=-x(s-t)/(s(1-t)). The third row gives
Q=-(s-t)(x/s+y/(s-1))=-x(s-t)/(s(1-t))=P,
a contradiction. So s+t=1 in each column. Opposite literal edge
differences now agree in absolute algebraic sign, in both columns,
and residues for 13/24 and 14/23 agree. Their squared identities
imply m1*m3=m2*m4 and m1*m4=m2*m3. Combined with the auxiliary
binomial these make all four masses equal. Thus the K4 cannot
occur generically on the auxiliary divisor.

The other coarse grids with six edges do not have this single
four-label 2+2 normal pattern. Distinguishing their split-cell
normals and the higher mixed poles is the next obstacle.

## Author correction: coordinate directions do not change the residue

In any orientation let u denote the leading coefficient of m_i*m_j/r_ij.
It is independent of choosing ij or ji. For subclass flow the direction is
instead in the denominator Delta=z_i-z_j (or w_i-w_j); u/Delta changes sign
upon exchanging the endpoints. The squared identity is
u^2 Delta_z Delta_w=(m_i*m_j)^2. In particular one cannot subtract the
two cyclic residue sums to obtain one with signs comparing z and w
directions. Their total residue sums always use the same unsigned u.

Consequences: the sign-based exclusion of ordinary four (112,112) is
withdrawn. The exclusions of ordinary five (122,113), and previously
announced ordinary six (6,222), are withdrawn; the enumerated grid
patterns themselves are unchanged. Arguments referring back to these
exclusions must not claim a minimum partner support of six ordinary
edges. Other historical ordinary four subcases using signed-sum
comparisons or a cubic formula on a parallel side have not been
revalidated and are also unsafe to cite as general exclusions.
The ordinary (122,11111) theta-grid argument over the auxiliary
divisor, and the ordinary six-label-pattern K4 with four literal
labels, use directed denominators but no oriented residue totals.
The elementary two-edge obstruction, collapsed depth path theorem,
and the pure auxiliary rank-one necessity are unaffected by this issue.

For (3,2) and (3,3) mixed (222,222), the three ordinary edges have
the same literal triangle in both columns. The two cyclic edge
orientations on a single literal triangle necessarily agree on all
edges after choosing a common cyclic order. Thus the common cubic
phase and opposite extreme defects in those profiles follow by
this geometric observation, not by a signed residue sum. For mixed
(222,33), the w difference is constant on all oriented parallel
edges. If the origin row is repeated, the three z differences in
that orientation have the same sign. The three real-collinear
residue magnitudes give, instead of the old codimension-two
argument, an affine equation
1 +/- c0*m_O0 +/- c1*m_O1=0.
Writing m_A,m_B for the two nonzero ordinary-row masses and
L_A,L_B for the auxiliary row totals, its slope magnitude is
(m_A/m_B)*sqrt(L_A/L_B), where L_A,L_B involve no origin masses.
The necessary relation is not the purely auxiliary rank-one
quadric: with other masses fixed, a quadric that contains this
line on an interval must have a rational slope in those other
masses (substitution forces its bilinear coefficient to vanish).
The two disjoint nonzero mass sums L_A,L_B are independent linear
factors, so their ratio is not a rational-function square. This
uses the local freedom of varying the other masses on the affine
resonance branch, and excludes coincidence as divisors, not the
branch over all unrelated masses. If a far row is repeated, two
z differences have one sign and the other has the opposite sign.
The squared equations then put one nonzero residue on a line
perpendicular to that of the other two, contradicting their zero
sum. The mixed star argument and the mixed (4,2) affine resonance
are unchanged. In particular the earlier blanket assertion on
generic mixed-five support over arbitrary mass divisors is
withdrawn; the exclusion restricted to a purely auxiliary
rank-one divisor uses the argument just given.

The parallel-theta ordinary profile (5,11111), and ordinary six
profiles (6,111111) and (6,11112), admit a different phase
argument at a real mass divisor. In these complete grids two
distinct w intermediates X,Y lie in the same z row and make
length-two paths between w endpoints P,Q in the opposite z row.
A singleton intermediate has log-normal coefficient
u_PX+u_XQ=-h_X, where h_X=u/(w difference) on that path with
w_P=0,w_Q=1. Hence h_X/h_Y is real, because the normal is real up
to a common scalar. The squared identities on the initial edges
give X^3/Y^3 positive. Along the paths the same identities give
t_X^3=t_Y^3 equal to the same negative real number, for
t_X=X/(1-X), t_Y=Y/(1-Y). Distinct intermediates mean distinct
roots. But X^3/Y^3 positive would require the arguments of 1+t_X
and 1+t_Y to differ by a multiple of 120 degrees. The nonreal
roots give arguments strictly between -60 and 60 degrees;
the single real root gives argument 0 or 180, and cannot pair
with a nonreal value in that range. The nonreal conjugate pair
also cannot differ by a positive multiple of 120. This replaces,
rather than uses, the invalid signed-total proof.

The ordinary six profile (6,222), with the full 2x3 occupancy,
also has a repair. Orient z uniformly between the two rows. In w
let u_i be the residue of the edge that moves forward on side i
of the w triangle, v_i the residue of the reverse edge.
Their quotient v_i/u_i is pure imaginary and nonzero by the
squared equations. The normal components are u_i+v_(i-1) and
v_i+u_(i-1). Realness of these after common rescaling forces
u_i=p_i+i*t, v_i=q_i-i*t, with real p_i,q_i and constant t,
using the three-cycle. Then p_i*q_i=t^2>0; t=0 would already
make the pure imaginary quotient impossible. The true directed
w side differences are proportional to S_i=u_i+v_i=p_i+q_i.
If S_i and S_j have the same sign, u_i/u_j is real by the squared
identities; their common nonzero imaginary part gives p_i=p_j.
For opposite signs the ratio is pure imaginary, and hence
p_i*p_j=-t^2, giving p_j=-q_i and S_j=-S_i.
Thus the three real nonzero S_i have equal absolute values.
They cannot sum to zero. This uses no equality of signed totals.

The (33,222) ordinary six profile is unaffected: the two centres
of the literal K2,3 share their w subclass, and each singleton
intermediate has two incident edges with equal directed w
difference away from it. Its w force row makes its two residues
opposite. All three intermediate log-normal entries vanish, so
the support is too small for an auxiliary rank-one divisor.

## Final replacement for small grid exclusions: coarse classes and cliques

At a fixed strongest ordinary depth pair (a,b), any z coarse class
and w coarse class have the following property. For distinct labels
in their intersection, both depths are at least a,b. Neither can
be strictly larger, since the corresponding ordinary pole would
be stronger than the global maximum. Hence the ordinary strongest
edges on the intersection are a complete literal graph, with no
two labels sharing a z subclass or w subclass. Prior complete-grid
counts allowed cells in the same row or column; they are
combinatorial overcounts, not realizable strongest-edge profiles
inside one pair of coarse classes. This simple observation replaces
all signed-cycle and interval-arithmetic attempts at small grids.

For purely ordinary four or five strongest edges, the depth
groups cannot split because any size-two group alone is excluded.
If a column splits into different coarse classes, each class has
at least two edges by force balance. A class with two edges must
be a projected parallel pair; it must use four literal labels:
if it shared a label, the two other labels would have depth greater
than the selected depth in that column, and at least the selected
depth in the other column because both attach to the same literal
label. The remaining class needs four literal labels for a second
pair or at least three for three different edges. Distinct coarse
classes are label-disjoint. This would exceed six labels. Thus the
edges all lie in one pair of coarse classes, and neither four nor
five is a complete-graph edge count.

For a mixed pole of at most six edges, all combinations except
3+2, 3+3, and 4+2 were excluded by the already proved shared-column
path counting (no directed-residue change used). In those
profiles there is exactly one ordinary and one auxiliary depth
group. The exclusive ordinary column is in one coarse class:
for three ordinary edges this follows from the minimum projected
degree; for four the only disconnected case would consist of
two pairs requiring eight labels. The shared ordinary column is
also in one coarse class, the one containing the origin. With
two or three auxiliary labels, the exclusive auxiliary column
forces all auxiliary leading coefficients there to agree; hence
the shared column has at least three nonzero sources at distinct
subclasses, including the origin. At least two ordinary edges
are needed there. Any separate ordinary class outside would need
at least two edges; for four total this means a disjoint pair of
four labels outside and at least three labels inside. Thus four
ordinary edges in this profile are impossible by the clique
observation. With three ordinary edges the literal graph must
be a triangle, and the surviving triangle arguments above apply:
the shared-column extremes have opposite ordinary defects but
the auxiliary defects have the same direction when the two
ordinary far labels are auxiliary. If the far ordinary labels
are not auxiliary, the ordinary exclusive-column depth is strictly
larger than the auxiliary one and the two label sets are disjoint.
With three auxiliary labels this contradicts the centre of mass
using all six labels; with two it yields the previously derived
two-product relation and the nonzero ordinary origin normal
component on its excluded fifth label. In particular the old
4+2 doubled-triangle model is not actually a strongest-edge
model: its repeated row produces a stronger edge.

For pure ordinary six edges, if depth pairs split, they are two
source-free groups of three; a three-edge resonance cannot hold
on the auxiliary quadric. If one depth pair but a column has
different coarse classes, only the partition 3+3 remains: 2+4
requires eight labels, and 2+2+2 also exceeds six. With two
three-edge classes and at most six labels, each is a literal
triangle, independently balanced in that column. This does
not imply distinct coarse classes in the opposite column.
Nevertheless the log-mass leading normal has all six components
nonzero, and their sum on either triangle vanishes (each triangle
has cyclic differences proportional to its three residues in the
isolated column). On a purely auxiliary rank-one divisor the
normal entries are cellwise signed mass fractions. Varying
fractions independently with each cell total fixed shows that
a zero-sum triangle must contain entire cells, exactly one
positive and one negative cell. Thus each triangle consists of a
singleton A and a two-label cell B,C of total mass L. The residues
on the opposite triangle edges are in the same proportions as
1,-m_B/L,-m_C/L, up to a common scalar and sign. In the isolated
column, directed differences in cyclic order are proportional
to residues; in the other column, the squared-residue identities
make the differences proportional to squared edge masses divided
by the cubed residues. Their cyclic sum therefore forces
1/m_A^2=L^3*(1/m_B^5+1/m_C^5). This is not an identity as the
positive B,C fractions vary with total L fixed on the quadric.
The final common-coarse six-edge case is a literal K4; use the
real singleton-normal calculation above to exclude it generically.

Thus, if a generic vertical mass divisor has a purely auxiliary
pole, its compulsory further pole must have at least seven
strongest edges. This statement addresses that special class of
divisors, not general all-positive masses or smaller-dimensional
exceptional sets. Mixed seven-edge support with four ordinary
and three auxiliary is likewise impossible: the same three-source
and coarse-class argument as in 4+2 forces all four ordinary
edges into a single pair of coarse classes. Other seven-edge
profiles remain open.

The purely ordinary alternative narrows further to exactly one
K5 or K6. In a source-free fixed depth group, each occupied coarse
class of either column has at least two edges and at least three
literal labels. With six labels, a splitting into multiple coarse
classes gives at most two triples and at most six edges. Any
group of at least seven edges therefore lies in one pair of coarse
classes and is complete, of size ten or fifteen. Smaller groups
have already been ruled out over the purely auxiliary divisor
(by the same arguments for each independent depth pair; depth
sums make the group total zero). Two size-at-least-ten groups
cannot fit in the fifteen available ordinary edges.

For mixed size seven with exactly two depth groups, (4,3) was
excluded above. In (2,5), (5,2), and (3,4), the ordinary
exclusive w projection has a single coarse class (with five
edges, a splitting into 2+3 would need at least 4+3 labels).
The minimal ordinary label count plus the auxiliary count
exceeds six, so some ordinary label is auxiliary. Its coarse
w class fixes the leading depth b_a and nonzero leading value.
Every ordinary endpoint has z depth at least a: any lesser
depth would produce an auxiliary pole stronger than gamma.
They therefore all lie in the same pair of coarse classes.
This immediately rules out two or five ordinary edges.

In the remaining (3,4) case the ordinary edges form a literal
triangle. If the four auxiliary labels share one far w subclass,
they have nonzero far source defects of one common phase. The
ordinary triangle can supply at most two far rows plus the source
at the origin. The two far leading values are opposite in real
units by the auxiliary moment; their ordinary extreme defects
are opposite (as in the literal triangle argument), impossible.
Otherwise auxiliary w classes split into two pairs. The two far
ordinary rows must be the two auxiliary labels in the pair
sharing the ordinary w leading value (any missing far source
would require another row; the origin row must be supplied unless
its source cancels, and if it cancels then the two distinct far
classes of the other pair have still to be supplied). More
directly, the ordinary w class can contain only its two nonzero
z auxiliary labels; if one is absent, the triangle would need
two ordinary labels in the origin row, contradicting the clique
property, unless the class has another auxiliary label, which it
does not. Each pair's far z values are distinct and opposite by
the pair residue sum. Any new z row of the other pair would have
a nonzero source unsupported by the triangle. The two pairs
therefore use the same two far rows. Each pair's two mass ratios
are fixed by the same two opposite z values. Consequently the
combined defects at the two far rows are either both zero, or
positive-real proportional to each other. The proportional
nonzero case is again the extreme-defect contradiction. If both
vanish, the origin defect vanishes too, and the ordinary
triangle is source-free in both columns. Its three-edge resonance
is incompatible with the purely auxiliary mass divisor. This
excludes every two-group mixed seven-edge partner; the partition
of seven into three groups of sizes (2,2,3) remains.

The remaining three-group mixed seven is impossible as well. An
ordinary group of size two cannot be a path endpoint: its exclusive
column has a common coarse class, and any auxiliary defects in
the one shared column are supported in the origin coarse class.
An outside singleton ordinary edge cannot balance, and if both
ordinary edges are outside that class they are a source-free pair.
Thus ordinary endpoints are in the common pair of coarse classes,
which is incompatible with exactly two edges. A three-group path
of sizes (2,2,3) must therefore be auxiliary--ordinary--auxiliary.
Both outside auxiliary groups have two or three labels and a
common far leading value in their exclusive columns. They give
nonzero forces at at least two far subclasses and the origin in
each shared column. The two or three ordinary edges all lie in
the origin's coarse class in both columns (a separate coarse class
would require at least two unsourced ordinary edges, leaving too
few for the three sources). The two outside groups are disjoint
by their different auxiliary depth pairs, and neither overlaps an
ordinary label, because one of its coordinate depths is too small
by 3 gamma. At least four auxiliary labels plus three ordinary
labels exceed six. A disconnected graph of three groups has an
isolated size-two group, or an isolated size-three group plus a
two-by-two component. An isolated size-two group is impossible;
an isolated auxiliary three-group alone cannot balance, an
isolated ordinary three-group requires the incompatible
three-edge resonance, and the two-by-two mixed component is
already excluded independently. This finishes mixed seven over
a purely auxiliary divisor.

The next necessary alternatives for a second pole are therefore
a pure ordinary K5 or K6, or a mixed support of at least eight.
This is an author argument about one class of candidate vertical
mass divisors, not an independent review of the boundary problem.

## Eight-edge mixed partners

In fact an ordinary group of exactly two is impossible even at an
internal depth vertex: in either column the two edges cannot lie
in different coarse classes, since the auxiliary sources, if
present, both lie in the origin's coarse class and a coarse class
containing one ordinary edge with no source cannot balance. Thus
both endpoints of all its edges lie in one pair of coarse classes,
where two is not a clique count.

First suppose mixed support eight consists of two groups. For
(ordinary,auxiliary) sizes (2,6), (4,4), and (5,3), the exclusive
ordinary w column has one coarse class (a disconnected four or five
requires at least seven literal labels). The two groups overlap:
ordinary label lower bounds provided by the edge counts suffice.
This fixes the ordinary w depth at the auxiliary value b_a, so
every ordinary label has z depth at least a to avoid a stronger
auxiliary pole. The ordinary graph would be complete, impossible
with these sizes.

For (6,2), one ordinary coarse w class with overlap forces a
literal K4 as above. Its distinct z rows need at least three far
auxiliary labels, not two. Without overlap the six ordinary
edges must already be the complete graph on the four remaining
labels; it needs the origin z coarse class to meet the nonzero
sources of the auxiliary pair. Its w depth exceeds b_a (at least
one endpoint is far in z), and the w centre of mass cannot cancel
the two auxiliary labels' common w coefficient. If the ordinary
w projection splits, it is two disjoint literal triangles,
using all six labels, with at least one of them containing an
auxiliary label. That triangle has ordinary w leading value
equal to the common auxiliary one, so its z values lie in the
origin coarse class and at least two are far. Hence it contains
both auxiliary labels. If the other triangle lies in the same
z coarse class, its far rows and the lack of any extra auxiliary
label force its w depth to exceed b_a; again the w centre of mass
cannot vanish. Otherwise the other triangle is source-free in
both columns and requires the incompatible three-edge resonance.

For (3,5), the exclusive ordinary w class is unique, and its
overlap with the five auxiliary labels fixes the w leading
value, so the ordinary graph is a literal triangle and far z
rows in it are auxiliary. The exclusive auxiliary w column has
either one far subclass or two, of sizes two and three. One
subclass forces the origin source nonzero and all far sources
of common direction. Thus the ordinary triangle has the origin
and two far z values on opposite real rays; its ordinary extreme
defects have opposite directions, impossible to cancel the two
same-direction sources. Now let the auxiliary groups have w
values W and V, with W belonging to the ordinary triangle.

If the ordinary triangle contains the origin row and the two far
rows A,B, it uses exactly two auxiliary labels. If neither aux
group has any other far row, both auxiliary moments force the
two combined far sources positively proportional (or both zero).
The nonzero case contradicts the triangle extreme defects; for
zero the triangle is source-free and has an incompatible
three-edge resonance. If a new far row occurs, its source must
cancel between the two groups, so the W group has three labels
at A,B,H and the V group has two at H and, say, A. Denote their
masses a,b,h and h',a', and the ordinary origin mass o. The
six labels are exhausted. New-row cancellation gives V/W=-h/h';
the w centre of mass gives ha'/h'=a+b+o. Both auxiliary z
moments then give B/A=1+o/b. In real units the ordinary extremes
are now the origin and B, whose net auxiliary sources are
proportional to Wo and Wb. They have the same direction, unlike
the ordinary extreme defects.

If the triangle does not contain the origin row, all three of
its labels are the W group's auxiliary labels at distinct far
rows. The V pair must use two of those rows, since its distinct
values at a new row would give an unmatched source. The V pair's
positive masses put its two values on opposite real rays, and the
W group's moment puts the third value on that real line too.
The vanishing origin source means that the three far sources
have zero total; the auxiliary residue sum also makes their
z-weighted total zero. They are not all zero because the third
row belongs to W only. On three distinct real coordinates the
nonzero common-phase weights with zero total and first moment
have equal signs at their two extremes. The ordinary extreme
defects have opposite directions. This excludes (3,5).

For three or more groups, the only size partitions are
(2,2,4), (2,3,3), or (2,2,2,2). Ordinary groups of size two
are impossible; isolated ordinary size three and isolated
auxiliary size two or three are already excluded over the
auxiliary divisor. The four-size-two profile therefore cannot
be mixed. A disconnected three-group profile has one of the
excluded isolated groups, or an isolated size-four group
and a two-by-two component, which would need an ordinary
size-two group or two consecutive auxiliary groups. These are
impossible. The remaining connected paths are either A--O--A
or O3--A2--O3. In A--O--A both auxiliary endpoints have
size two or three, generating three sources each in the
ordinary shared columns. The same small-size argument as
before puts the ordinary labels in both origin coarse classes,
so four ordinary edges are impossible. With three ordinary
edges the two auxiliary groups and ordinary triangle have
disjoint labels (by the depths separated by 3 gamma), exceeding
six.

For O3--A2--O3, if a shared column has zero auxiliary
force defects its ordinary group is a source-free triangle
requiring the incompatible three-edge resonance. Otherwise
each shared column has three sources (origin and both far
subclasses): the two auxiliary labels have distinct leading
coefficients in both coordinates. Each adjacent ordinary
triangle uses those three shared classes. If it contained an
auxiliary label, all its endpoints would share that label's
nonzero leading value in its exclusive column. Both far
ordinary labels would then be auxiliary, impossible because
the auxiliary leading values in the exclusive coordinate
are distinct. Thus both ordinary triangles avoid both
auxiliary labels. The triangles share at most one label:
the exclusive coarse class of one fixes a leading value at
the other triangle's less-deep shared coordinate, where that
other triangle occupies three distinct subclasses. Hence
there are at least five ordinary labels plus two auxiliary
labels, again impossible.

At a generic mass divisor supporting a purely auxiliary pole,
a necessary further pole is now either a pure ordinary K5 or
K6, or mixed with at least nine strongest edges. The above
is not a classification of such higher supports and relies on
the existence of the initial purely auxiliary pole.

## Nine-edge mixed partners: one literal K4 with three auxiliaries remains

For two groups, possible (ordinary,auxiliary) counts are
(3,6),(4,5),(5,4),(6,3),(7,2). With 4,5,7 ordinary edges the
exclusive ordinary projection has a single coarse class (a
splitting with seven needs 2+5 or 3+4 edges, each impossible on
disjoint label sets of total size six). The two groups necessarily
overlap in labels; hence the ordinary exclusive-coordinate leading
value is that of the auxiliary label they meet. Every ordinary
endpoint must then lie in the shared coordinate's origin coarse
class (else it produces a stronger auxiliary pole). Ordinary
edges are a clique, excluding counts 4,5,7.

For (3,6) all six labels are auxiliary. The ordinary three form a
literal triangle in a pair of coarse classes because the ordinary
exclusive w projection is connected and overlaps the auxiliary
labels. Its three nonzero z values join the same far w subclass.
Thus the auxiliary w partition has at most two far classes (each
other class needs at least two labels). One class is impossible
by the w centre of mass; with two, their leading w coefficients
have negative real ratio by that same centre-of-mass equation.
The shared-column source at the origin vanishes by w centre
of mass. The only surviving far source rows are those of the
triangle. Their defects, after one common rescaling, are real
and have zero sum and zero z first moment. For three noncollinear
positions they vanish; that gives a source-free triangle and an
incompatible three-edge resonance. For three collinear distinct
positions, nonzero such defects at the two extremes have equal
sign, contradicting the opposite extreme ordinary defects. This
proves the exclusion in either case.

For (6,3), the three auxiliary labels have one common leading
w value W in their exclusive w column. In a disconnected ordinary
w projection the ordinary edges must be two disjoint literal
triangles, exhausting six labels. Any triangle meeting auxiliary
labels then has the same far w value W and z depths at least a;
among its distinct z subclasses at least two are far, so it
includes at least two auxiliary labels. Thus just one triangle
contains all three auxiliary labels and it has no origin row.
The other triangle must reach the origin's z coarse class for its
nonzero source. It has nonzero far z rows but no auxiliary labels,
so its w depth exceeds b_a. Since these six labels exhaust the
system the leading w moment of the first triangle cannot vanish.
Hence the ordinary w projection has a common coarse class; it
overlaps auxiliary labels, so a common origin coarse z class
is forced. The six ordinary edges form K4, and at least three
of its four distinct z rows are nonzero, hence auxiliary. This
is the one surviving two-group model: ordinary K4 on four labels,
three of those labels auxiliary, all with common auxiliary w
leading value, and the fourth in the origin z row. The normal
support is at most four, so a matching purely auxiliary mass
divisor must have four singleton cells. The simultaneous force
system with this normal remains unresolved.

For three groups the size partitions are (2,2,5), (2,3,4),
and (3,3,3). Four groups have (2,2,2,3). Ordinary size two
is impossible. Disconnected paths have an isolated group or
split into pairs; isolated ordinary size three/four/five is
incompatible, and isolated auxiliary size two/three is
impossible. An isolated auxiliary size four with a mixed
component of size five is already excluded by the smaller
mixed-pole arguments. Four groups with sums (2,2,2,3) have
only one possible ordinary group, so at least one auxiliary
size-two group would be isolated. Thus it suffices to examine
three-group paths.

For A--O--A, a size-four auxiliary end and size-two other end
can arise only with a middle ordinary group of size three.
The size-two aux end supplies three shared-column sources, so
all ordinary labels lie in the origin's coarse class in that
column. Its z or w depth is higher by 3 gamma than that
coordinate's depth on the remote four auxiliary labels,
requiring at least 3+4 distinct labels. When both auxiliary
ends have at most three edges, each generates the three sources
in its shared column, so ordinary endpoints lie in both origin
coarse classes. Ordinary counts four or five are not clique
counts; count three has at least three labels disjoint from
all auxiliary ends, also exceeding six.

For O--A--O, either an ordinary count four with auxiliary
count two is present (and is excluded by the size-four argument
with nonzero source or by source-free balance), or all three
counts are three. Call the ordinary triangle adjoining the
shared z column T_z, and similarly T_w. If either shared
column lacks auxiliary sources, that ordinary group is
source-free in both coordinates and gives the incompatible
three-edge resonance. If it has sources, its ordinary labels
all lie in the origin's coarse class in the shared column:
a separate class containing two ordinary edges would require
four distinct labels (the opposite, exclusive, ordinary
column has only one coarse class), disjoint from the three
auxiliary labels. A class with one unsourced edge is
impossible. Hence both ordinary groups are literal triangles,
sharing at most one actual label since each triangle is in a
higher-depth coarse class in the opposite coordinate.

A triangle touching the auxiliary set must contain at least
two auxiliary labels, because its opposite coarse class
inherits a nonzero auxiliary leading coordinate, and at least
two of its distinct shared-column rows are nonzero. If both
triangles touch, they each contain exactly two auxiliary
labels, sharing one. The three auxiliary labels form the
leading grid X=(Z1,W1), Y=(Z2,W1), Z=(Z1,W2). The remaining
triangle labels have leading pairs U=(0,W1), V=(Z1,0),
respectively. The sixth label has at least one coordinate of
higher depth (a vanishing leading coefficient in these units),
or it would give a fourth auxiliary edge. If its z leading
coefficient vanishes, combining z centre of mass and the
auxiliary residual sum gives W2/W1=1+m_V/m_Z>1. The w
extremes of T_w are therefore the origin and W2. Their
auxiliary sources have the same direction: they are m_V Z1
and m_Z Z1 up to a common sign. The ordinary extreme defects
have opposite directions. The case of vanishing w leading
coefficient is symmetric. Thus both triangles cannot touch.

If just T_z touches two auxiliary labels, the count of six
requires the triangles to share their nonauxiliary label,
which is the z origin row in T_z. Then all T_w labels have
vanishing leading z coefficient at the shared z depth.
The z centre-of-mass and auxiliary residual sums imply that
the third auxiliary label has the same leading w value W as
the first two: their difference gives
(V-W)m_E*z_E=0 for third aux label E. Their aggregate
w-column source is therefore zero by the z centre of mass.
If T_z contains all three aux labels instead, their identical
leading w and the auxiliary residual sum likewise give zero
w source. In both subcases T_w is an excluded source-free
triangle. Neither triangle touching would require at least
eight labels. This rules out the three-group alternative.

The next concrete remaining systems over a purely auxiliary
rank-one divisor are ordinary complete K5/K6, and the mixed
K4 plus three auxiliary labels above (or mixed support at
least ten). In the ordinary singleton-normal case, multiplying
the force rows by the squared coordinate and summing shows
sum(N_i z_i)=sum(N_i w_i)=0. Thus the four supported labels
have the same opposite sums in both columns, an exact
parallelogram condition to incorporate in the next audit.

## Second correction: recover the small mixed cases via the real normal

For a literal ordinary triangle with a real z line, let
F_i=sum_j u_ij/(z_i-z_j) be its ordinary defects. They satisfy
sum F_i=0 and sum z_i F_i=sum_edges u=0. Thus for the increasing
real coordinates (z_1<z_2<z_3), a nonzero common-line defect
vector has its two extreme entries in the *same* direction,
not opposite as previously asserted. The previously claimed
opposite sign came from forgetting that at one incident edge the
denominator has the opposite orientation to the cyclic choice.
This invalidates the cited mixed (3,2), (3,3), (3,4), (3,5),
(3,6), and some O3--A3--O3 sign-based arguments. The group/coarse
classification, and conclusions not using that sign claim, are
unaffected. In particular pure ordinary partners over a purely
auxiliary rank-one divisor still require K5 or K6, and a
source-bearing mixed group of exactly two ordinary edges is
still impossible. The full nine-edge mixed threshold is withdrawn.

Here is the replacement in the cases where the ordinary triangle's
shared z values consist of the origin and two opposite far values
a,-b, with a,b>0 after common scaling. If its w projection is
the literal source-free triangle then the cyclic differences are
proportional to its respective residues. Thus the cubic equations
have two real-sign classes; the vanishing sum and the three
cube-root rays force common collinearity with the appropriate
sign pattern. Orient the z cycle O->A->B->O; write its residues
as (-theta*U,U,-(1-theta)*U) with 0<theta<1. The nonauxiliary
origin label has log-normal component -U, nonzero. For a
common auxiliary w leading value W and group total L_A at A,
the local force balance gives
`|W L_A a/U|=|a/(a+b)-theta|<1` (the sign convention for F_i
does not affect this bound). Similarly at B. Hence every
auxiliary-only label E in a far row has absolute normal
component less than `|U|/2` times its mass fraction in that
row. The sum of absolute normal components from any collection
of auxiliary-only labels in the same far row is also strictly
less than `|U|/2`. Labels in opposite far rows have opposite
normal signs.

For (3 ordinary,2 auxiliary) the common-coarse reduction leaves
the ordinary literal triangle. If it meets the auxiliary labels,
both far ordinary labels are those auxiliary labels and the
entire support of the log-normal has only three labels, too
small for a purely auxiliary rank-one divisor. If it does not
meet them, the earlier w-centre-of-mass/independent three-edge
argument gives a four-label forced binomial with an excluded
fifth normal component at the ordinary origin. That argument
does not use signs of the extremes.

For (3 ordinary,3 auxiliary) no overlap is impossible by the
w centre of mass and six-label count. With overlap, common
leading w forces two far ordinary labels to be auxiliary; the
ordinary triangle must supply three nonzero source rows, the
origin and exactly two far rows. The third auxiliary label
is in one of those far rows. Its log-normal entry is nonzero
and has magnitude strictly less than |U|/2. The support is at
most four, so an auxiliary rank-one divisor matching it would
have exactly four singleton cells, with all normal entries
equal in absolute value, contrary to the origin entry.

For (3 ordinary,4 auxiliary), if the auxiliary w class is
single, the origin and two far rows are again all the sources.
There are two auxiliary-only labels with nonzero normal entries.
Neither can be singleton: its magnitude is strictly less than
the origin component, whereas singleton magnitude is maximal.
If the normal is supported on fewer than five labels there
is no space for both to be nonsingletons. With all five labels,
there is one aggregate cell of two labels; both must be its
constituents. They cannot have opposite signs, and if both are
in the same far row their combined normal magnitude is smaller
than |U|/2, too small for a whole cell. If the auxiliary w
classes are two pairs, the ordinary triangle is in the w class
of one pair. It must include both labels of that pair and one
in the origin row (three distinct z rows, only two auxiliary
labels available for nonzero z there). The other auxiliary pair
must use the same two far rows: a new third row gets an
unmatched defect. The pairwise auxiliary residue sums force
m_A*m_B'=m_B*m_A'. If this occurs generically along the
auxiliary mass divisor, that divisor must be precisely this
binomial, whose normal is supported on the four auxiliary
labels. This contradicts the necessarily nonzero entry at O.

The same single-W argument covers (3 ordinary,5 auxiliary)
when the auxiliary exclusive column has only one far subclass.
Here the three auxiliary-only labels are nonsingletons. With
at most six active labels on four cells, some aggregate cell
must consist entirely of auxiliary-only labels: an aggregate
of three consumes all three, or the two aggregates of two
must include a pair of them. Either that cell mixes far-row
signs, or its total absolute normal magnitude is strictly
less than |U|/2, impossible. The two-W (2+3) subclass case is
not excluded by this bound, since source cancellation changes
the effective W at a populated row.

Taken together with the unaffected coarse and path arguments,
all mixed supports with at most seven edges remain excluded
on a purely auxiliary mass divisor. The mixed-eight (3,5)
two-W branch and mixed-nine branches subject to the invalid
extreme-sign argument must be reopened. The older signed-difference
exclusions are superseded, not strengthened, by this correction.

For the mixed-nine sourced K4 from the unaffected coarse
reduction, use labels 0,A,B,C, three auxiliary, and normal
N=lambda*(+,+,-,-) up to permutation on its four literal
labels (the pure auxiliary quadric would have four singleton
cells). Let D_i=sum_j u_ij denote the ordinary degree sums.
Then z_i=2(N_i-D_i)/(W*m_i) at every far label and z_0=0,
N_0=D_0. The exclusive w force system can be built in:
orient all six edges in increasing label order, and set their
flows f=u/(w_i-w_j) to
(p,q,-p-q,r,p-r,q+r). This imposes the four w balances.
After fixing the two end w coordinates to 0 and 1 and
normalizing the nonzero lambda, the remaining squared
identities are six explicit equations in the two remaining
w coordinates, three flows (with D_0 fixed), and one common
scale W, as well as the shared z force constraints. Their
generic infeasibility on the associated mass binomial is
unproved. An affine finite-field specialization with no
solutions alone would not prove generic infeasibility,
because solutions could escape to infinity in that
specialization; use a projective or saturated elimination.

### Recovery of the mixed-eight (3,5) two-W profile

The exclusive ordinary w triangle must overlap the five auxiliary
labels. With two exclusive auxiliary w values, their groups are
2+3. The ordinary triangle lies in one leading w subclass; none
of its far z labels can escape being auxiliary. If the triangle
contains the origin and the two auxiliary groups share precisely
its two far rows, their separate z moments require equality of
the products of opposite aggregate cell totals. This is the
rank-one mass quadric on those auxiliary labels only; at a
generic point on it the normal cannot also have a nonzero
ordinary origin entry. The latter equals the negative opposite
ordinary residue.

If the triangle contains the origin and there is a new far row H,
use the earlier coarse classification and notation: group W
contains (A:a,B:b,H:h) and the other group V contains
(A:a',H:h'); the ordinary origin label has mass o. Cancellation
at H and centre of mass in w require V/W=-h/h' and
h*a'=h'*(a+b+o). This last relation is itself an irreducible
rank-one binomial with cells h,a',h', and a+b+o, so a generic
mass divisor that supports this branch must equal that quadric.
It fixes the log-normal component at the ordinary origin, not
merely its sign. Write T=a+b+o, z_A=s, z_B=k*s with k=1+o/b>1
from the two auxiliary z moments. The auxiliary-only labels h,a'
have log-normal components -T*W*s/2 and h' has the opposite,
so N_O=o*W*s/2. The cyclic ordinary residues (O->A->B->O)
are (-theta*U,-(1-theta)*U,U) with 0<theta<1 by the cubic
ray rule. Their origin entry is N_O=(1-theta)*U, and the
shared z force at O is (`theta-1/k`)*U/s=Wo (the auxiliary
origin defect is -Wo by w centre of mass, including the
ordinary origin mass). Thus theta=(2+1/k)/3. The cubic squared
identity gives theta^3=k*(a/b)^2. This cannot be an identity
on the quadric because a,b,o vary independently there.

If the triangle contains no origin, the ordinary labels A,B,C
are the entire three-label W auxiliary group. The other pair
must occupy two of those three rows A,B; any further row
would create an unmatched defect. Rescale to W=1 and
z=(1,-r,t), with r=a'/b'>0 from the other auxiliary pair.
The leading w coordinate of the sixth label vanishes:
the auxiliary origin defect vanishes by assumption and
the w centre of mass then accounts for the same five
labels. Hence V=-T/(a'+b') with T=a+b+c. The two auxiliary-only
normal entries are opposite with common magnitude
K=Tr/[2(1+r)]. The normal has at most five support labels
(the sixth is not in the strongest support). Therefore they
are both singleton cells, since opposite signs preclude
sharing a cell and there is at most one aggregate cell.
For the remaining two cells write L_+,L_- for the ordinary
positive and negative mass sums, in the same normalization.
The rank-one quadric now reads r=L_+/L_-.
The ordinary degree sums are
D_i=(m_i/2)*(lambda_i-z_i), with lambda_+=T/(L_++L_-),
lambda_-=-r*lambda_+, and lambda_i=0 for a label outside
the normal support. The three necessary rational expressions
D_i^3*(z_j-z_k)/(m_j^2*m_k^2) (cyclic indices) are equal:
the opposite edge has residue -D_i, and its w difference is
proportional to that residue.

If all three triangle labels occur in the support, lambda_+=1.
A must be in the negative cell and B in the positive cell,
since the other possibilities make the corresponding D zero.
If C is positive, at the specialization a=b one has t=1,
D_C=0, and the expression for A is nonzero. If C is negative,
at a=b one has t=-r,D_C=0, and the expression for B is nonzero.
If one triangle label is outside the support, the other two
are singletons. At a=b=c=1, the rational equations specialize
to r=1,z=(1,-1,0), and lambda is a permutation of
(3/2,-3/2,0). If C is outside the support its expression is
zero while A's is not; otherwise the absolute magnitudes of
the first two expressions are 1/8 and either 125/64 or 1/64.
In all cases these are tests of rational identities on the
entire rank-one quadric, not assumptions of a physical pole
at the specialized masses. The identities fail. This
reinstates the mixed-eight exclusion over the auxiliary
divisor without the invalid extreme-force sign assertion.

At mixed size nine, the (3,6) branch and the both-touch
O3--A3--O3 branch still need replacement proofs; their
previous opposite-extreme arguments are not valid. In the
O3--A3--O3 one-touch branch the z (or w) centre of mass
forces all three auxiliary labels to have the same leading
value in the exclusive column and makes the untouched
triangle source-free; this conclusion does not depend on
the disputed signs. The two-group (6,3) sourced K4 normal
system and pure ordinary K5/K6 remain open.

## Recovering the two disputed mixed-nine exclusions

For the both-touch O3--A3--O3 branch, retain the L-shaped auxiliary
grid and the two origin labels U,V of the preceding classification.
The sixth label cannot have nonzero leading values in both
coordinates without being an extra auxiliary edge. If its leading
z value vanishes, the z centre of mass and the auxiliary residual
sum yield W2/W1=k=1+m_V/m_Z. Thus the ordinary T_w triangle has
w leading positions (0,1,k) on V,X,Z, after scaling. In its
exclusive z column, literal triangle balance gives each directed
z difference proportional to the corresponding ordinary residue.
The squared-residue laws consequently make the cubes of ordinary
residues proportional to squared edge masses divided by their
oriented w differences. The real-line cubic-ray argument yields

    (m_V^2 m_X^2)^(1/3)
      + (m_X^2 m_Z^2/(k-1))^(1/3)
      = (m_Z^2 m_V^2/k)^(1/3).

Substituting k gives m_X^2*(m_V+m_Z)^4=m_Z^3*m_V^3.
Any rank-one auxiliary mass quadric has four nonempty disjoint
cells; at least one cell contains a label not among V,X,Z.
Its nonzero mass derivative lets one solve locally for that
other mass while freely varying the three displayed masses
in unnormalized space. The last equality is not an identity
on the quadric. The vanishing-w-coefficient case is symmetric.
This replacement uses a residue magnitude equation, not a
claim of opposite extreme force defects.

For (3,6), in the two-group case the ordinary triangle is all
auxiliary labels with the same leading exclusive w value W,
so its auxiliary w group has at least three labels. The w
centre of mass demands exactly one other far group V, with
negative real ratio to W. The partitions are 3+3 and 4+2.
Outside the three ordinary rows all combined z force defects
must vanish. The source at the origin also vanishes by the w
centre of mass (all six labels are already auxiliary).

For 3+3, the three labels belonging to V are auxiliary-only.
Their normal entries are nonzero and sum to zero, because their
weighted z sum vanishes (exclusive auxiliary group). On a
generic auxiliary divisor, the sum over any subset of normal
entries can vanish only if the subset includes whole cells:
holding cell totals fixed and varying the positive mass split
would detect any partial cell. It must contain equal numbers
of positive and negative cells. Hence V labels are one
positive and one negative whole cell, sizes one and two.
Within each cell V*z_i/2 is common, so those are two distinct
z rows, and both must occur among the ordinary rows. Taking
their cell totals for a',b' makes the equations identical to
the no-origin mixed-eight profile already excluded by rational
nonidentity tests. The third label in a two-label exterior
cell does not affect that argument, which used only cell totals
and the rank-one quadric.

For 4+2 let E be the fourth label of W, outside the ordinary
triangle. If E lies in a new row H, the V pair must occupy H
and one ordinary row A to cancel it. Write h=m_E, h' for the
V label at H, a' for the V label at A, and a,b,c for the
ordinary masses. Cancellation and w centre of mass give
V/W=-h/h' and h*a'=h'*(a+b+c). The last binomial fixes a
purely auxiliary divisor with singleton cells h,a',h' and
one aggregate cell a+b+c. With z_A=s, the two h and a'
normal entries are -(a+b+c)*W*s/2, that of h' opposite.
Thus the ordinary normal at A is a*W*s/2. Its ordinary
degree sum is zero after subtracting the auxiliary
contribution, contrary to the nonzero opposite edge residue.

Otherwise E shares an ordinary row. Let z_A=1,z_B=-r be the
two V rows; take W=1. The V labels form a zero-sum subset of
the log-normal, so each is a whole singleton cell by the same
independent mass-split argument. Write L_+,L_- for the two
remaining cell totals and S=L_++L_-, T=a+b+c+e for the W
mass total. The auxiliary binomial requires r=L_+/L_-.
As in the mixed-eight no-origin case, ordinary degree sums
are D_i=m_i*(lambda_i-z_i)/2, where lambda_+=T/S,
lambda_-=-r*T/S, and lambda=0 for unsupported labels.
E has D_E=0, so its z value equals its assigned lambda.

If E shares A's or B's row, then S=T because z_E=1 or -r.
By relabeling assume E shares A. The ordinary A must be in
the negative cell and B in the positive one, or their degree
sum vanishes. According to C's sign, r=(b+c+e)/a or
r=(b+e)/(a+c). At a=b the first gives z_C=1, the second
z_C=-r, by the weighted z moment of the W group. In either
case D_C=0 but one of the other two cyclic expressions
D_i^3*(z_j-z_k)/(m_j^2*m_k^2) is nonzero. Thus their
necessary equality is not a rational identity on the
quadric; degeneracy of the specialization is harmless for
testing this identity. Finally, if E shares C's row, S=T
would make z_C=z_A or z_B immediately. If S<T, specializing
a=b=c=e=1 gives r in {1/2,1,2} and S in {2,3}.
The weighted z moment 1-r+2*lambda_E=0 fails for either
lambda_E=4/S or lambda_E=-4r/S (with the requisite sign).
This excludes 4+2 and completes the repaired (3,6) analysis.

## Rational two-variable sourced K4 system

The only mixed-nine profile remaining over an auxiliary
rank-one divisor is again the sourced K4 (6,3). Normalize the
origin label's N_0 to 1, and W=1 (coordinate and residue
scales may be chosen within the leading equations). Then
N_A=1, N_B=N_C=-1 after relabeling, and the matching mass
quadric is m_0*m_A=m_B*m_C. Set z_0=0. The z force vector
equals (-m_A-m_B-m_C,m_A,m_B,m_C).
The identities obtained by multiplying force rows by 1,z,z^2
give, respectively, zero total, the barycentre condition, and

    sum N_i*z_i = (3/2)*sum m_i*z_i^2.

Put t=z_B/z_A and r=-(m_A+m_B*t)/m_C. Then

    z_A=2*(1-t-r)/(3*(m_A+m_B*t^2+m_C*r^2)),
    z_B=t*z_A, z_C=r*z_A.

The real affine numerator is not identically zero at
positive masses, and any finite root of it is real, where
the denominator is positive. Thus there is no omitted
finite common-zero branch. An admissible far row has z_A
nonzero, so finite t suffices. The boundary t=infinity
must still be controlled in any elimination certificate.

With D_i=N_i-m_i*z_i/2, put p=u_0A and q=u_0B.
The total at the origin and the other degree equations give

    u_0C=1-p-q, u_AB=-D_C-p-q,
    u_AC=D_A+D_C+q, u_BC=D_B+D_C+p.

The origin's z force fixes q via

    p*(1/z_C-1/z_A)+q*(1/z_C-1/z_B)
          = 1/z_C-(m_A+m_B+m_C).

For distinct leading z values this is nondegenerate. The
three moments of the difference of actual and prescribed
z force vanish, as does its origin entry; the Vandermonde
matrix on the other three distinct values forces all its
entries zero. Thus no z equations remain to be imposed.
Every allowed w difference is then recovered as
m_i^2*m_j^2/(u_ij^2*(z_i-z_j)). Its three cycle sums and its
source-free w forces give explicit rational conditions in
(p,t) and masses on the binomial. A saturated elimination
certificate for this two-variable system is not yet known;
in particular neither impossibility nor existence is claimed.

## Saturated certificate excluding the sourced K4 over the auxiliary divisor

In the preceding rational system set
D=3*(a+b*t^2+c*r^2), L=2*(1-t-r), K=t-r, H=D*K,
where a,b,c are the far masses and m_0=bc/a. The leading
z coordinates are (L/D)*(0,1,t,r). Write a tilde for
multiplication by H, so the six edge residues in increasing
label order have numerators

    X=p*H, Y=t*D-(a+b+c)*t*r*L-p*t*D*(1-r),
    H-X-Y, -G_C-X-Y, G_A+G_C+Y, G_B+G_C+X,

where G_i=(N_i*D-m_i*s_i*L/2)*K, with
s=(0,1,t,r). Define F_i(p,t) by adding the terms
U_ij^3*(s_i-s_j)/(m_i*m_j)^2 over all incident edges,
using the same unsigned numerator U_ij at both endpoints.
These are just the exclusive w force equations after multiplying
by the common H^3*D/L. Any admissible pole requires all four
F_i to vanish, with H nonzero. Only these necessary equations
are used; the separate w difference cycle sums are unnecessary.

Each F_i has p-degree at most three, and the coefficient of
p^j has t-degree at most 10+j: the residue constant terms
have degree at most three and p coefficients degree at most
four, and s_i-s_j has degree at most one. For
R_i=Res_p(F_0,F_i) the 6 by 6 Sylvester determinant therefore
has t-degree at most 69. Every determinant term has sum nine
of its six indexed p-degrees (subtract the row shifts
0,1,2,0,1,2 from the selected column indices, with reversed
coefficient order), giving baseline 60 plus nine.

Over the field of rational functions in the three far masses,
every R_i is divisible by H^9. First, substitute x=D*p into
the F_i coefficient expression: all p coefficients of the
edge numerators are divisible by D, so each F_i is a
polynomial in D*p. The cubic resultant scaling factor is
D^9. Second, work in the localization at K, with
Y=A+B*p, B=-t*D*(1-r) a unit there. Indeed K=0 gives
t=r=-a/(b+c), and D and the other factors are nonzero
generically. Make the affine substitution p=(K*x-A)/B.
The transformed six edge numerators are all divisible by K
because H, G_i, X, and the transformed Y all are. The two
cubic polynomials thus each have factor K^3, so their
resultant is divisible by K^18. Under the affine substitution
the resultant acquires a factor (K/B)^9, giving K^9
divisibility for the original resultant. Finally D and K
are coprime (at their real K-root D>0 for positive masses).
This proves the H^9 factor. It uses formal cubic Sylvester
resultants; the actual degree three is witnessed by the
specialization below.

The reduced resultants R_i/H^9 have degree at most 42.
The standalone finite-field replay verify-interior-sourced-k4.py
specializes (a,b,c)=(2,3,5) over F_1009, computes each
finite-field Sylvester determinant and interpolates it at
70 distinct t-values using the proved degree bound.
It checks that H has degree three, all R_i have degree 69,
and all three reduced polynomials have degree 42 and are
pairwise coprime. The same values were checked with a separate
author calculation using exact polynomial resultants rather
than interpolation. Division by H^9 specializes legitimately:
polynomial long division requires only powers of H's leading
coefficient as denominators beyond the already allowed mass
denominators, and that leading coefficient is nonzero at the
chosen specialization.

Consequently the degree-42 Sylvester resultant of the first two
reduced polynomials is nonzero over the universal mass field:
it specializes to a nonzero finite-field determinant, with
no degree drop. This establishes generic coprimeness, not
merely an affine specialty with no roots. For any mass outside
the proper exceptional zero set of that determinant, an
admissible common (t,p) would make both R_i zero at its t
and, since H does not vanish there, would contradict their
coprimeness. This excludes the sourced K4 generically on
the singleton auxiliary mass binomial. There are only finitely
many label/sign choices and each is covered by relabeling.

Thus all mixed partner poles through nine strongest edges
are excluded at generic points of purely auxiliary rank-one
vertical divisors, using the repaired proofs above. The
remaining alternatives are pure ordinary K5/K6 or mixed
supports of at least ten. The certificate for this branch
does not imply the general all-positive-mass theorem or
independent review of Draft #526.

## A two-group mixed-ten subcase: four auxiliaries with one w value

Suppose the ordinary group is a literal K4, and the four auxiliary
labels have only one common leading w coefficient W. Overlap is
forced by label count. Thus the ordinary vertices lie in the
shared z origin coarse class and each far vertex is auxiliary.
The nonzero origin auxiliary source forces one ordinary vertex
in the origin row, so three are far, and the fourth auxiliary E
is not an ordinary vertex. E's source could not be canceled in
a new far row, hence E is in one of the existing rows, say A's.
There are five support labels (origin, A,B,C,E). The log-normal
need not have all five entries nonzero, but must include E and
at least three others to match the auxiliary rank-one quadric.
All possible cell assignments are therefore either four
singletons including E, with one other label excluded, or
all five with one two-label cell and three singletons. Each
partition has three choices of two positive cells up to a
common sign. There are respectively 12 and 30 assignments.

Normalize W=1 and set the common normal scale to 1 with the
two free leading unit changes, as in the sourced K4. Write
L_A=m_A+m_E, L_B=m_B, L_C=m_C, and M=L_A+L_B+L_C.
The extra auxiliary entry fixes z_A=2*N_E/m_E, and the
auxiliary barycentre fixes z_C=-(L_A*z_A+L_B*t)/L_C for
t=z_B. The ordinary degree sums are D_i=N_i-m_i*z_i/2
(in particular D_0=N_0). The z force is -M at the origin
and L_i at each corresponding far ordinary vertex, so the
quadratic Q(t)=sum(D_i*z_i-L_i*z_i^2) must vanish. For
p=u_0A, the six edge numerator formulas from the sourced
K4 are unchanged except H=z_A*(t-z_C),
X=p*H, Y=D_0*z_A*t-M*z_A*t*z_C-p*t*(z_A-z_C),
G_i=D_i*H, and u_0C numerator G_0-X-Y. For example Y/H
comes directly from the origin's force equation. Every
admissible solution has H nonzero and requires all w force
cubics. Their coefficient t-degree is at most seven:
each U numerator has t-degree at most two, and each
difference has degree at most one. The Sylvester
determinants have t-degree at most 42.

Run verify-interior-four-aux-k4.py for the modular witnesses.
It independently interpolates the exact formal Sylvester
determinants at 43 field elements, and checks all 42
assignments at mass values obtained from (2,3,5,7,11) by
adjusting one cell's constituent to enforce its rank-one
quadric over F_1009. In each case Q has degree two and the
remainders of the three determinant polynomials and their
t multiples span its two-dimensional quotient space. An
exact author cross-check using polynomial gcds with Q also
returned one in all cases. This rank transfers to the
generic mass field, since row reduction modulo Q only
divides by its nonzero leading coefficient, present at
the specialization. Thus the unit is in the ideal of the
three resultants modulo Q; a common root is impossible at
a generic point of each auxiliary mass divisor. There is
no assumption that a general affine-specialization
failure is enough. This proves only the single-w-class K4
subcase of mixed ten. Multiple w leading classes among
four auxiliary labels, splits of ordinary coarse classes,
and multi-group paths remain.

### All two-group mixed-ten supports

The only possible two-group counts are (4,6), (5,5), (6,4),
(7,3), and (8,2), since ordinary size two and over six
auxiliary labels are impossible. In the exclusive ordinary
column, at least two edges occur in each occupied coarse
class; a two-edge coarse class takes four labels, and a
class of three edges requires at least three labels, or
at least four for four through six edges. Thus for 4,5,7,8
edges this column cannot split on six labels. The ordinary
and auxiliary labels overlap by their counts; hence as
before they share a nonzero exclusive-coordinate leading
value and all ordinary labels lie in the origin's shared
coarse class. Their clique cannot have 4,5,7,8 edges.

For (6,4), if the exclusive ordinary w column is connected
at coarse level, this gives a literal K4 with at least three
far z auxiliary vertices in one auxiliary w leading class.
An auxiliary split can only be 2+2 (each class needs two)
and is incompatible with this count. The one-class case
is the four-auxiliary certificate above.

If the exclusive ordinary w column is not in one coarse
class, the only edge partition is two disjoint literal
triangles, exhausting six labels; a 2+4 split requires at
least eight. In any triangle meeting an auxiliary label,
every ordinary z label lies in the origin coarse class and
at least two are far, so it meets two or more auxiliary labels.
Both triangles must meet the auxiliary labels, since one
triangle has only three literal labels. There are four
auxiliary labels, requiring exactly two in each triangle,
and each triangle's third label is in the origin z row.
The one-common-W case now contradicts w centre of mass,
because all six labels have that same nonzero leading value.
In the two-pair case, both triangles inherit distinct
auxiliary w values and each has one entire auxiliary pair.
The z positions of its two far labels have opposite real
ratio fixed by their positive masses by the pair residual
sum. In its exclusive column, triangle circulation makes
the coordinate differences proportional to the residues.
As before the three cyclic inverse-distance residues have
cubes proportional to squared edge masses divided by
directed z differences. The signed cube-root rays and
sum zero give the magnitude equation

    (m_O^2 m_A^2/m_B)^(1/3)
      + (m_O^2 m_B^2/m_A)^(1/3)
      = (m_A^2 m_B^2/(m_A+m_B))^(1/3),

or m_O=(m_A*m_B)^(3/2)/(m_A+m_B)^2.
This is not an identity on the auxiliary rank-one divisor:
some constituent of its four nonempty cells is not one
of O,A,B, and can be adjusted locally so those three masses
vary independently. This proof does not require the triangles'
far rows to be disjoint or a sign assertion for their shared
column force defects. Hence all two-group mixed-ten partners
are excluded over an auxiliary mass divisor. Three or more
groups at ten, larger mixed supports, and ordinary K5/K6
remain unresolved.

## Mixed ten: three-or-more depth groups

Call an auxiliary endpoint of size two or three small. In its
exclusive column all its labels have one common leading value,
so in the shared column it puts nonzero sources at the origin
and at least two far rows. We repeatedly use two facts. First,
an unsourced two-edge coarse class requires four distinct
actual labels: the two projected sides are parallel, and a
shared actual endpoint would make the other two labels have
strictly higher depth in this column and at least the selected
depth in the other. Second, a literal triangle with one
unsourced column and with the other column's three positions
consisting of the origin and a complete opposite positive
auxiliary pair forces the three-mass resonance calculated
in the two-group ten discussion. That resonance is not an
identity on an auxiliary rank-one mass quadric, irrespective
of other poles or sources.

### Three groups

For a connected A--O--A path, if one auxiliary end has at
least four edges then the other is small and the ordinary
group has three or four edges. All its labels lie in the
small end's shared origin coarse class: with three sources
at least two edges must lie there, and an outside two-edge
class would require four distinct labels disjoint from at
least three inside labels. The remote auxiliary group's
coordinate depth in this same column is lower by 3 gamma,
so all its four or more labels are distinct from the
ordinary group's at least three labels. This is impossible.

With both auxiliary ends small the ordinary group has four,
five, or six edges, and at least two in each column belong
to the origin coarse class. Four cannot split by the same
label argument and is not a complete-graph count. A split
with five or six requires all six labels, in exactly two
classes of three. If only one column splits, the other is
in its common origin coarse class, and the auxiliary end
whose corresponding depth is too shallow cannot use any
of those six labels. If both split, for five ordinary edges
the actual graph consists of a triangle and a two-edge
path, both on three labels. The partition is necessarily
the same in both columns since actual components cannot
split between coarse classes. The unsourced outside class
must be the triangle in both columns: a two-edge path on
three labels cannot be unsourced. The isolated triangle
therefore gives an incompatible three-edge resonance.
For six ordinary edges the corresponding literal graphs
are two triangles. If one triangle is outside the origin
coarse class in both columns, it gives the same resonance.
Otherwise each is outside in one column and contains the
three sources in the other. Each small end now has size
two; its two far labels must occur in that latter triangle
because all six labels are already used by the triangles.
Its far positions are an opposite auxiliary pair, giving
the same incompatible three-mass resonance.

For O--A--O, an end of four or five ordinary edges has one
coarse class in its exclusive column (a split would need
at least four plus three labels). The possible triples of
group sizes other than O3--A4--O3 are
O3--A2--O5, O4--A2--O4, and O3--A3--O4 up to reversal.
For A2 a nonzero shared-column source has three nonzero
rows (if the two far leading values coincide its defects
in that column all vanish). An ordinary group at a
source-free endpoint is excluded by the isolated results.
An O4 end adjoining A2 thus cannot split in its shared
column and cannot be a clique. An O5 adjoining A2, if
split, has three outside and two inside edges, requiring
all six labels. Both auxiliary labels are inside, hence
are in the common exclusive O5 coarse class and have
the same leading value in that column. This makes their
sources in that column zero for the other O3 end. If
O5 does not split, it is not a clique count. An O4 end
adjoining A3 with nonzero sources can only split as an
outside literal triangle and one inside edge, since inside
two and outside two would require at least seven labels.
The three auxiliary labels all belong to the origin
coarse class and cannot be among the three outside labels,
so the inner edge uses auxiliary labels. The ordinary
exclusive coarse class then inherits their nonzero
auxiliary leading value, and any outside ordinary label
would give an auxiliary pole stronger than gamma.
This excludes the O4 end here also.

In O3--A4--O3, either ordinary group is unsourced (already
excluded), or has one coarse class in each column. Indeed
an outside two-edge class in a shared column would take
four labels disjoint from the four auxiliary labels.
Thus both ordinary groups are triangles, sharing at most
one literal label as in the eight- and nine-edge proofs.
Each must meet the aux set since four auxiliaries plus
three ordinary labels exceed six. Whenever it meets that
set it contains at least two auxiliaries and inherits
their leading nonzero value in its exclusive column.

If the triangles are label-disjoint, each contains two
auxiliaries and one origin. Write their leading fixed
exclusive values W,Z, so the auxiliary leading pairs are
(A,W),(B,W),(Z,C),(Z,D). If the individual pairs have
zero shared-coordinate mass moment, either triangle
satisfies the three-mass resonance. If either individual
moment is nonzero, both are nonzero by total auxiliary
residual zero, and the shared sources require Z among
A,B and W among C,D. Relabeling makes two distinct labels
have leading pair (Z,W). Let those masses be x,u, and
the remaining aux leading pairs (A',W),(Z,B') have
masses y,v. The origin labels have leading values
(0,W) and (Z,0). By z and w centre of mass, the sum of
auxiliary products m*z*w is then minus Z*W times the
total six masses, not zero. Impossible.

If the triangles share a label, it is auxiliary with
leading pair (Z,W). If each triangle has exactly two
auxiliaries, name the shared mass x, other masses y,v
at (rZ,W),(Z,sW), and origin masses o,d at (0,W),(Z,0).
The sixth label is the fourth auxiliary, with mass h.
Unmatched source rows cannot occur, so its pair is one
of the four cells formed by Z,rZ and W,sW. If its
normalized leading pair is (r_E,s_E), the two centre
of mass equations and the auxiliary product identity give
h*(r_E*s_E-r_E-s_E)=x+y+v+o+d. If either r_E or s_E
equals one this is impossible. In the fourth cell the
same equations imply, with T=x+y+v+h+o+d,

    T*(h*x-y*v)+h*o*d=0.

This cubic is irreducible: as a polynomial in x it is
primitive, since h and h*(T-x)-y*v are relatively prime,
and its discriminant is
(h*(T-x)+y*v)^2-4*h^2*o*d.
As a polynomial in o over the rational-function field of
the other masses, this discriminant is quadratic with
two distinct roots: writing H=h*(y+v+h+d)+y*v gives
discriminant in o equal to 16*h^3*d*(h*d-H), nonzero.
It is not a rational square, so the original primitive
quadratic in x is irreducible by Gauss's lemma. The
cubic cannot contain an auxiliary rank-one quadric.

The remaining shared-label case has one full auxiliary
triangle, with masses x,y,h and shared label mass x.
Its leading w value is W. The other triangle contains
the shared label (Z,W), a fourth auxiliary (Z,C) of
mass v, and its w-origin label of mass d. Because the
first triangle has no origin in its shared z column,
the auxiliary z origin source vanishes. Thus
C/W=-T/v where T=x+y+h. The ordinary triangle on
w coordinates 0,1,-T/v has a source-free z column.
Its cubic magnitude equation now requires

    d^2 = x^2*v^3*T /
          ((T+v)*(v+(x^2*T)^(1/3))^3).

This is not an identity on an auxiliary rank-one quadric.
If d lies outside its cells it is free. Otherwise it can
be solved rationally in the other masses. But over the
function field of those masses q^3=x^2*T is irreducible
(the irreducible factor T has valuation one), and
(v+q)^3=x^2*T+v^3+3*v^2*q+3*v*q^2 is nonrational.
This completes the connected three-group cases.

A disconnected three-group case has an isolated group.
An isolated ordinary group has size at most five when
the remaining component is mixed (which needs size
at least five); the isolated ordinary exclusions apply.
If the remaining groups are both auxiliary then both
are isolated and need at least four labels apiece, too
many. An isolated auxiliary group of size two or three
is impossible. An isolated auxiliary group of size
four leaves a mixed component O3+A3 or O4+A2. The
first needs seven distinct auxiliary labels; in the
second the ordinary four-edge group is impossible:
its exclusive coarse class is common, and an outside
pair in the shared column would need four labels
besides at least three labels at the three auxiliary
sources. Both coarse classes are then common, contrary
to the edge count four. An isolated auxiliary group
of size five leaves O3+A2 and again needs seven distinct
auxiliary labels. An isolated auxiliary group of size
six leaves too few edges to have a mixed component.
This excludes the disconnected three-group cases.

### Four or more groups

Five size-two groups cannot have any ordinary edge.
Four groups must have sizes (2,2,2,4) or (2,2,3,3).
With only one ordinary group an isolated auxiliary
size-two group is unavoidable. The only connected
four-group pattern is O3--A2--O3--A2. Assign the
inner A depths (a,b); the ordinary neighbors have
(a,b+3 gamma),(a+3 gamma,b), and the final A has
(a+3 gamma,b-3 gamma). The first ordinary triangle
needs nonzero sources (else it is source-free), so
its z rows include the origin and both far sources.
It cannot overlap a final A label: its exclusive w
coarse class would have depth b-3 gamma and each
far z row with depth a would give a stronger
auxiliary pole. If the inner A has nonzero w
defects, the second ordinary triangle has both
origin coarse classes at depths (a+3 gamma,b),
disjoint from both pairs of auxiliary labels, so
three plus four exceeds six. If those defects
are zero, the inner A's w values agree and its
far z values are opposite. The first triangle
either meets that pair and gives the incompatible
three-mass resonance, or is disjoint from both
auxiliary pairs, again too many labels.

For two disconnected mixed two-group paths their
four auxiliary labels are disjoint. Each ordinary
triangle avoids its own pair (overlap would have
an opposite auxiliary-pair moment, giving the
three-mass resonance), so each triangle must
meet the other pair by total label count. Choose
the first ordinary depths (a,b) and shared z
column; its auxiliary depths are (a,b-3 gamma).
If the other ordinary depths are (c,d) and share
z, the overlaps give a<=c<=a (both ordinary
triangles lie in the origin's shared coarse class),
contradicting distinct groups. If it shares w,
the overlaps give c-3 gamma>=a and
b-3 gamma>=d. Equality makes the auxiliary
depth pairs coincide. Otherwise d<b-3 gamma;
through the overlap with the second auxiliary
pair, the first ordinary triangle inherits this
leading w depth. Its far z labels then produce
a stronger auxiliary pole (a+d<-gamma).
An isolated size-two auxiliary cannot occur, and
an isolated ordinary size-three group requires
the incompatible three-edge resonance. This
finishes four groups. Thus every mixed partner pole with
at most ten strongest edges is excluded on a generic
purely auxiliary rank-one divisor. The remaining partner
alternatives are pure ordinary K5/K6 and mixed at least
eleven; the argument does not exclude those.

## Mixed eleven over the auxiliary mass divisor

For two groups, ordinary counts 5,7,8,9 give a single exclusive
coarse class (a split with at least two edges per class would
take too many labels or give at most six edges). They overlap
auxiliaries, forcing a complete ordinary graph with the wrong
edge count. This leaves (6,5). If the ordinary exclusive w
projection splits, two literal triangles exhaust all six labels.
Each must touch auxiliaries and then contain at least two, with
common leading w. One common auxiliary w class would give all
six that value, impossible by centre of mass. Thus the triangles
have respectively the auxiliary w groups of size two and three.
The first has origin plus its own opposite auxiliary pair,
and its exclusive-column balance gives the already incompatible
three-mass resonance. In the connected case, the K4 contains
the three-label w auxiliary group plus its origin O. A single
w class for all five auxiliaries would again violate centre of
mass. The other auxiliary pair must occupy two of the three
ordinary far z rows, say A,B, because an unsupported new far row
has nonzero source.

Write ordinary masses d,a,b,c in O,A,B,C order and
T=d+a+b+c. Rescale to z=(0,1,-r,(r*b-a)/c), where r=m_E/m_F
for the two exterior auxiliary labels at A,B. Their normal
components sum to zero and are nonzero, so on a generic
auxiliary mass quadric they must be whole singleton cells
(independent splits within cells). With L_+,L_- the remaining
ordinary cell totals (one positive, one negative) we get
r=L_+/L_-. The w centre of mass determines the second
auxiliary w value as -T/(m_E+m_F) when the first is one.
Hence the magnitudes of the exterior normal entries are
K=Tr/(2*(1+r)), and the ordinary entries are
N_i=m_i*lambda_i/2 with lambda_+=T/(L_++L_-),
lambda_-=-r*lambda_+, and zero for unsupported labels.
The ordinary z forces at A,B,C are respectively
a-Tr/(1+r), b-T/(1+r), and c. The origin value is immaterial
in the second moment. In a fixed normal convention
D_i=N_i-m_i*z_i/2. Thus the usual force moment requires

    sum(N_i*z_i) = (3/2)*sum(m_i*z_i^2) - T*r.

The four ordinary masses can vary independently (solve for
the exterior pair ratio on the quadric). The exact
Fraction replay verify-interior-mixed-eleven-moment.py tests
(2,3,5,7) and finds this identity fails for every one of
the 50 positive/negative/unsupported assignments on four
labels with both cells nonempty. This excludes the other
two-group case.

For three connected groups, first consider A--O--A. If
there is a large auxiliary end, the only possible sizes
are ordinary five with auxiliary two and four. The small
end has three nonzero sources. If its ordinary shared
coarse class includes all ordinary labels, the four remote
auxiliaries are disjoint by coordinate depths, too many.
If it splits, the only partition is three outside edges on
a literal triangle and two inside; all six ordinary labels
are used. The remote four auxiliaries cannot fit in the
three outside labels (their coordinate depth excludes the
inside labels). When the auxiliary ends are both small,
the ordinary size is five, six or seven. For five the same
proof as mixed ten (two small ends) applies unchanged.
For six the ends have size two and three. No splitting
would leave all ordinary labels disjoint from both
auxiliary ends; a split uses all six, so both columns must
split (the nonsplit shared origin class would miss the
remote auxiliaries). The ordinary edges then consist of
two literal triangles. If one is outside both origin
classes it is source-free. Otherwise the triangle meeting
the size-three auxiliary end in its shared column must
contain three auxiliaries and an origin label, more than
three. For seven the exclusive/ordinary group cannot
split in either column: each coarse class has at least
two edges except possible sources in the origin class,
and that class needs at least two edges for its three
sources too. Two such classes on at most six labels
have at most six edges (or a two-edge class needs four
labels). Seven is not a clique size.

Next O--A--O. An ordinary four end with auxiliary two or
three was excluded in the mixed-ten proof. With auxiliary
four the same argument is even stronger: an outside
unsourced ordinary pair needs four labels, disjoint from
the four auxiliary labels, and an outside triangle
also uses at least three labels. Thus a four-edge end
is impossible. A five-edge ordinary end touching A3
has a common exclusive coarse class and would need a
split in the shared column. Any outside coarse class
must be disjoint from the three auxiliaries. With five
edges and nonzero source there, this leaves only the
split outside literal triangle plus two inside; an
outside four-edge graph already needs four outside
labels, an outside pair likewise. Both the three
auxiliaries and all six ordinary labels must then fit
in the same six sites, so the common exclusive coarse
class inherits their nonzero auxiliary leading value.
This gives too strong an auxiliary edge on any outside
label. A source-free five-edge group is impossible.

The O3--A2--O6 alternative has depths (a,b+3 gamma),
(a,b), and (a+3 gamma,b) if the triangle shares z;
interchange columns if necessary. The ordinary triangle
is source-free or has the three auxiliary source rows;
the source-free case is excluded. If the A2's w
coefficients agree and the triangle touches the pair, it
contains the full opposite auxiliary pair and gives the
three-mass resonance. If the w coefficients are distinct,
touching either auxiliary label fixes the common leading
w for all its labels and would require both far labels
to be auxiliaries with the same w coefficient, impossible.
Thus the triangle avoids the aux pair. For the six-edge
ordinary end, if it overlaps the aux pair in any one
coarse class of its exclusive z column, its labels in
that class inherit the nonzero leading z at depth a,
and have w depth at least b. If its exclusive column
is split then it consists of two literal triangles and
one of them overlaps an aux label. Its two or more far
w rows would require both aux labels with the same
leading z. If the shared w sources are nonzero, the
aux leading z values are distinct and this is impossible.
If those sources vanish, the aux w values must coincide
and the z values are distinct as well (interchange the
earlier source-zero test). Thus the same contradiction
holds. If the exclusive column is in one coarse class
and there is overlap, the ordinary vertices lie in the
shared w origin class by that inherited z, so they
form K4 with at least three far aux labels, impossible.
Hence the six-edge group avoids the auxiliary pair.
On the four remaining labels it must be K4. The
ordinary triangle and K4 share at most one because
one group's higher z coarse class intersects at most
one of the other's distinct z subclasses at depth a.
This cannot fit in four labels.

It remains O3--A5--O3. Each ordinary end is a literal
triangle with nonzero shared-column source. A split
outside pair would require four labels disjoint from five
auxiliary labels. Each triangle meets at least two aux
labels, and they share at most one actual label. The
six-label count forces at least one triangle to consist
entirely of auxiliary labels. Let the leading exclusive
values be W for T_z and Z for T_w. If both triangles
consist entirely of auxiliaries, their shared label is
(Z,W), and the vanishing origin sources give zero
leading z and w weighted moments over the auxiliary
labels. Substituting these in the auxiliary product
sum gives -ZW times the total auxiliary mass, impossible.
Similarly if just T_z has three aux labels and the
triangles are disjoint: the other triangle has two
auxiliaries and its w-origin label, so the z centre
of mass and vanishing z-origin auxiliary source give
- ZW times the total six mass in the product sum.

If T_z has three aux labels and T_w two, sharing one
label, the sixth site E is the fifth auxiliary. Its
shared z row and w column must already occur among the
ordinary far rows or it supplies an unmatched defect.
Put the shared label mass x at (Z,W), the other T_z
mass y,h at (rZ,W),(sZ,W), the other T_w auxiliary v
at (Z,kW), and T_w origin d at (Z,0). The ordinary
triangles have no common label other than x. By
rescaling, the coordinates at the sixth label are
(r_E*Z,k_E*W). As in the mixed-ten calculation, the
z centre of mass, vanishing auxiliary z-origin
source, and auxiliary product sum imply
m_E*(r_E*k_E-r_E-k_E)=x+y+h+v+d. Thus r_E and k_E
both differ from one, so k_E=k. Put e=m_E,
T=x+y+h and S=v+e. The vanishing auxiliary origin
source now gives k=-T/S. In the T_w triangle,
w positions are 0,1,-T/S and its z column is
source-free; the signed cubic magnitude equation is

    d^2 = x^2*v^2*S*T /
      ((S+T)*((v^2*S)^(1/3)+(x^2*T)^(1/3))^3).

This is not an identity on the auxiliary quadric: d is
free if unsupported and otherwise rational in the other
masses, whereas the right hand side is not rational.
Indeed q^3=x^2*T/(v^2*S) is irreducible by valuation
at T, and (1+q)^3 is nonrational by the 1,q,q^2 basis.
This completes three-group paths.

In a disconnected three-group profile an isolated
auxiliary group must have at least four labels. Only
A4 with O5+A2 avoids more than six auxiliary labels.
Its O5 split with nonzero origin/other sources would
require three outside plus two inside edges and all
six ordinary labels, with the auxiliary pair in the
common exclusive ordinary coarse class. Thus an
outside label gives a stronger auxiliary pole.
Without splitting the O5 count is not a clique.
An isolated ordinary group of size three, four, or
five is already impossible; a group larger than six
leaves too few for a mixed pair. For isolated O6 with
(O3,A2), write (a,b) for the ordinary triangle depths
and assume it shares z, so its two auxiliary labels
have opposite leading z values at depth a and common
leading w at b-3 gamma. The triangle avoids these
two labels, or it gives the incompatible three-mass
resonance. Write (c,d) for the distinct ordinary
six-edge depth pair. If O6 is K4, the two ordinary
groups intersect in at most one label (one column
has strictly higher depth and the other group has
distinct subclasses there), so O6 contains both
auxiliary labels. If c>a, the two opposite z values
cannot be in that coarse class. If c<a, d>b, and
the K4 w coarse class inherits the common aux
leading depth b-3 gamma, forcing all its z depths
at least a, impossible. If O6 splits at coarse
level it consists of two literal triangles,
exhausting six labels. The c<a argument still
applies in any triangle touching one auxiliary.
For c>a each triangle contains one aux and all
its labels share that auxiliary nonzero leading
z at a. Differences at w-depth d below b-3 gamma
would force a stronger auxiliary pole. At equality
each triangle has two or more nonzero leading w
values and hence two aux labels. At greater d it
has a common nonzero leading w at b-3 gamma,
so all its labels are auxiliary. All are impossible.

For four groups the only connected patterns with
ordinary sizes at least three are the alternating
paths with ordinary 3,4 and auxiliaries 2,2, or
ordinary 3,3 and auxiliaries 2,3. A four-edge
ordinary group adjoining only auxiliary pairs has
at most three nonzero sources per shared column:
if a source is nonzero it has three rows, so two
outside edges would need four labels disjoint
from at least three inside. A source-free split
2+2 needs eight labels. Thus the ordinary four
has both coarse classes common and is impossible.
For the remaining path write O3--A_j--O3--A_k,
where {j,k}={2,3}. The preceding mixed-ten height
argument applies: the last aux gives three origin
sources at z-depth a+3 gamma, the first triangle
cannot touch the last aux (its far z-depth a would
then give a stronger auxiliary pole). If inner w
sources are nonzero, the second triangle has w
depth at least b and avoids both aux sets, too many.
To see its common w origin coarse class, an
outside two-edge class would take four labels
disjoint from the inner aux labels; if the inner
set has two, its three nonzero source rows already
prevent two ordinary edges from lying outside. If
inner w sources vanish, all inner aux w values
agree (there can be only one subclass of size
at least two). The first triangle must touch that
inner set in at least two labels, since it cannot
touch the outer set and only one label is not an
auxiliary. For inner size two this gives the
three-mass resonance. For inner size three it
contains two aux and an origin (all three shared
ordinary rows must include the origin source
from a common nonzero w value). The second
triangle has z depth higher than the inner group,
so can only touch outer auxiliaries; it must touch
them to fit in six, and inherits a different w
leading depth from the first triangle. The
triangles are label-disjoint and leave one
unused third inner aux, a seventh label.

For two disconnected mixed paths with four
groups there must be O3+A2 and O3+A3, or a
four-edge ordinary component with pair sources
already excluded. The triangle in O3+A2 avoids
its own pair, hence overlaps the other set of
three aux in at least two labels. In its shared
column it has exactly one origin label, so the
other aux shared-coordinate depth must equal the
ordinary shared depth (strictly lower forbids
overlap, and higher permits only that one origin
label). For the same shared column this forces
the ordinary depth pairs equal, and for opposite
shared columns it forces the two aux depth pairs
equal. Both contradict separate groups. An
isolated auxiliary group of size two or three is
impossible and an isolated O3/O4 demands an
incompatible source-free system. Finally five
groups in size eleven have only one possible
ordinary group (size three), with multiple
isolated size-two aux groups.

This completes all mixed supports through eleven at
a generic purely auxiliary rank-one divisor. Ordinary
partners still require K5/K6. The first unresolved
two-group mixed twelve case is (ordinary,auxiliary)
=(6,6): four plus two auxiliary leading classes if
the ordinary graph is K4, or three plus three if it
splits into two ordinary triangles. This classification
is not a general physical finiteness proof.

## Two-group mixed twelve

The only possible two-group pattern is (ordinary, auxiliary)=(6,6).
Indeed the ordinary counts 7,8,9,10 force one exclusive coarse
class by the six-label count; overlap with auxiliaries forces a
common shared origin coarse class as well. The first three counts
are not clique sizes. The ten-edge K5 would need at least four
auxiliary labels in a common opposite leading class, but there
would only be two. In the (6,6) case every label is auxiliary.
The ordinary exclusive w projection either lies in one coarse
class, forcing literal K4 with at least four auxiliary labels
having the same w leading value, or splits into two triangles.
The auxiliary w centre of mass excludes one leading value for
all six. Every far auxiliary w subclass in the exclusive column
must have at least two labels, so the two cases give auxiliary w
partitions 4+2 or 3+3, respectively.

### Two literal triangles (3+3)

Their two exclusive w leading coefficients are W and V, with
V/W=-T/S for positive triangle mass totals T,S. Each triangle
has zero z mass moment by the exclusive auxiliary balance.
Its ordinary residues sum to zero, so the sum of its log-normal
entries, including its own auxiliary contribution, vanishes.
On a generic rank-one mass quadric this forces its support
subset to be a union of whole cells, one positive and one
negative per triangle. Indeed varying an individual cell
split independently would otherwise change its contribution.
There are 12 signed assignments on a triangle (each label
positive, negative or outside support, with both signs
present), hence 144 pairs.

Both triangles need at least two shared z rows. If none are
shared, the sum of the ordinary forces in one triangle would
be W times its positive mass total. If just one row at Z is
shared, the sum of that triangle's forces fixes the force in
the shared row to be minus the other two forces. Its weighted
force moment equals -W*T*Z (using its auxiliary z barycentre),
and must vanish. But every auxiliary z leading value is
nonzero, so Z cannot vanish.

With three shared rows the two mass triples may be assumed
linearly independent generically (proportionality imposes two
independent mass-ratio equations in the unnormalized positive
space). Their two auxiliary barycentres make the three z
positions proportional to the cross product of the two mass
vectors. On either triangle let q_i denote the corresponding
squared edge mass product divided by its directed cyclic z
difference. Exclusive w triangle force makes the cubes of
ordinary residues proportional to q_i. Their sum is zero, so
necessarily (sum q_i)^3=27*prod q_i. The exact modular
specialization in verify-interior-mixed-twelve.py shows that
at least one such equality fails as a rational identity in
132 of the 144 signed auxiliary cell assignments. For each
of the remaining 12 assignments the signs in the other
triangle are exactly opposite label by label in these matched
rows. If the assigned triplets have one two-label cell, the
rank-one equation fixes the ratio of singleton mass to the
two-label total to be the same in both triangles. Subtracting
their z barycentres then forces the two z rows of the aggregate
cell to coincide, unless the triples are proportional. If a
row is unsupported in both, the two supported mass ratios
agree and the same subtraction forces the unsupported z
value to be zero (again apart from proportionality).
All these are inadmissible generically.

With two shared rows, write z=(1,t,z_C) and (1,t,z_D) in
the two triangles, with z_C,z_D determined by their separate
mass barycentres. At W=1,V=-T/S, the degree sums are
D_i=h*n_i-W*m_i*z_i/2, where n_i is the signed mass fraction
inside a cell, h is the normal scale, and W is replaced by
V on the second triangle. The cyclic cube identities compare
C_i=D_i^3*(z_j-z_k)/(m_j*m_k)^2, for cyclic indices in each
triangle. If Z is a triangle's unmatched row and Y=1,t
its other rows, its ordinary force at Z cancels exactly its
own auxiliary source. Clearing the two denominators yields

    -D_B*(Z-t)-D_A*(Z-1) - W*m_Z*(Z-1)*(Z-t) = 0.

This is affine in h, say A_i(t)*h+B_i(t)=0 for the two
triangles. Set R=A_0*B_1-A_1*B_0. Each A_i has degree
at most one and B_i at most two, so R has degree at most
three. If the first shared row is a singleton and the
other two rows form the opposite cell in both triangles,
the leading t coefficient of each A_i cancels:
n_B*(m_B+m_Z)+n_A*m_B=0. The upper bound is then two.
For each cubic difference C and each affine force row,
use the formal (affine,cubic) resultant
A_i^3*C(-B_i/A_i) with denominators expanded out. These
are necessary regardless of whether A_i vanishes.

A universal boundary factor needs removal in patterns where
both triangles have a two-label cell comprising the
unique row and one shared row, with opposite cell signs
for the row at 1 in the two triangles. On their joint
two-row collapse the rank-one equation identifies the
ratio of total masses in row 1 and in the other row,
so their linear collision factor rho(t) is the same.
Both affine force coefficients are units in the
localization at rho, and each force solve gives
h=h0 modulo rho: indeed all D_i vanish simultaneously
for the common h0. For example at t=-alpha/beta
the triangle with W=1, row masses alpha,beta, has scale
h0=alpha/2 if row 1 is positive, and its negative if
row 1 is negative. The other triangle has opposite
row sign and W replaced by V=-T/S= -alpha/alpha',
giving the same h0. Thus the substituted D_i vanish
to first order at rho in either triangle, so all the
affine/cubic resultants are divisible by rho^3.
Remove these factors; admissible distinct rows do not
annul rho.

The replay verifies all 144 patterns over F_1009 with
the six source masses obtained from (2,3,5,7,11,13)
by adjusting one positive-cell mass to satisfy the
rank-one equation. R has degree matching the stated
upper bound (140 cubics, four quadratics); in each
case it has gcd one with the reduced necessary cubic
resultants taken together. Equivalently their multiples
span the quotient by R. Full rank lifts to the universal
mass function field because division by R and rho
uses leading coefficients nonzero in the reduction,
and the degrees are bounded universally as above.
This excludes both-triangle supports.

### Connected K4 (4+2)

The ordinary four labels are exactly the W auxiliary
class and their z rows are all far and distinct.
The V auxiliary pair occupies two of those rows, because
any unsupported far row would have a nonzero z defect.
In the normal its two entries sum to zero, so they are
both singleton cells. Write ordinary masses a,b,c,d in
A,B,C,D order and T their sum. Use W=1 and
z=(1,-r,t,-(a-r*b+c*t)/d), where r is the ratio of the
exterior pair masses and also L_+/L_- for the remaining
positive and negative ordinary cells. With
lambda_+=T/(L_++L_-), lambda_-=-r*lambda_+, and zero
lambda for unsupported labels, the ordinary normal is
N_i=m_i*lambda_i/2. The ordinary degree sums are
D_i=N_i-m_i*z_i/2; w centre of mass gives the required
shared z forces

    f=(a-T*r/(1+r), b-T/(1+r), c, d).

The moment gives a quadratic in t, Q=sum_i(D_i*z_i-f_i*z_i^2).
Parametrize the residues by p=u_AB and q=u_AC as in the
earlier sourced K4, using the row at A. With
delta_j=z_A-z_j, the common denominator is
H=delta_B*(delta_D-delta_C), and the edge AB and AC
numerators are p*H and
delta_B*delta_C*(f_A*delta_D-D_A)-p*delta_C*(delta_D-delta_B).
The other four follow from the row sums, and the exclusive
w force cubics are necessary regardless of the other z
equations. Their formal resultants in p must vanish.

Two signed cell patterns place A positive, B negative, and
C,D in the same cell (either sign), with no unsupported
label. Then the two C,D offsets from their own row value
(1 or -r) have weighted sum zero by the z barycentre.
The second moment forces their weighted variance to be
zero. For two offsets with that weighted sum the
variance is a nonzero mass multiple of the square of
one offset, so both collapse to the existing row
even over the complex numbers. If A positive and B
negative, and C,D of opposite signs, write x for the
negative label's offset from -r, and mu for the ratio
of negative and positive offset masses. Their offsets
are x and -mu*x. The same second moment factors as
x*(5*(1+r)-3*(1+mu)*x) up to a nonzero scalar.
Discard the x=0 collision factor and use the remaining
linear factor of Q.

The replay checks quadratic quotient rank for the other
46 assignments and linear quotient rank for the two
just-described assignments after collision division.
In every case at least one of two finite-field mass
specializations has a full-degree moment polynomial
and gcd one with the three w force resultants taken
together. The fixed-cubic-degree check makes the
specialized Sylvester resultants the reductions of
the universal ones. This proves generic exclusion over
the corresponding auxiliary quadric, exactly as in the
four-auxiliary K4. In total all two-group mixed-twelve
cases are excluded. Mixed twelve with at least three
groups, larger supports and pure ordinary K5/K6
remain outside this certificate.

### Next three-group reductions for mixed twelve

For A--O--A the possible ordinary group counts are 6,7,8,
since there are at most six auxiliary labels across both
ends. For seven or eight both ends are small and each
ordinary shared column has three sources in its origin
class, so splitting ordinary coarse classes cannot give
more than six edges (each class contains at least two
edges, and hence at least three labels; an unsourced
pair requires four). A common pair of coarse classes then
gives a clique count, excluding seven and eight. For six
ordinary with two size-three auxiliary ends, if either
column does not split the depth gap already forbids the
opposite auxiliary labels to overlap its ordinary class.
A nonsplitting column with the other splitting is
impossible because the split uses all six ordinary
labels. If both split, each gives two literal triangles;
the triangle at either source origin class contains the
three corresponding auxiliary labels, yet also needs
an origin-row label. If neither splits, the four ordinary
labels already exceed six when added to the disjoint
auxiliary ends. With auxiliary sizes two and four just
use the short end's shared column. If it does not split,
its ordinary labels are disjoint from the remote four.
If it splits, the outside literal triangle contains at
most three labels while the remote four auxiliaries
cannot occur in the inside origin class by their depths.
Thus all A--O--A patterns are excluded.

For O--A--O an ordinary endpoint of size four or five
has one exclusive coarse class. With at least three
auxiliary labels it necessarily touches this group if
it has at least four ordinary labels. All its endpoints
then lie in the shared origin coarse class to avoid a
stronger auxiliary pole, so four or five is impossible.
With a middle auxiliary pair, an ordinary four cannot
split in its shared column when the sources are nonzero
(three sources, so four labels outside plus at least
three inside). Ordinary five could split, but that
would use all six ordinary labels, causing overlap
with the auxiliary pair and hence the stronger-pole
contradiction. When the shared sources vanish, pure
ordinary four/five are already impossible without a
normal condition. An ordinary size-seven endpoint
necessarily shares one exclusive coarse class and
overlaps its group, again an impossible clique count.
This leaves O3--A3--O6 or O3--A6--O3.

For O3--A6--O3 both literal triangles use auxiliary
labels exclusively and share at most one actual label.
Disjoint triangles exhaust all six auxiliary labels:
one triangle has common w leading W, the other common
z leading Z. The z and w centre-of-mass moments
then give auxiliary product sum -Z*W times the total
mass, contradiction. Thus they share one label and
leave one auxiliary-only E. If the shared label is
(Z,W), normalize it to (1,1) and write the E values
as (r_E,k_E). Each of E's rows must occur already in
the ordinary triangle taking the corresponding shared
column, or its unique defect is unmatched. The two
centre-of-mass conditions and the auxiliary sum give
m_E*(r_E-1)*(k_E-1)= total mass. In particular E occupies
a missing off-central cell. Its possible mass-normal
assignments and the O3--A3--O6 branch remain open,
as do disconnected or longer paths at twelve.

## Closing all mixed-twelve partners

### Connected three groups

The remaining O3--A3--O6 is impossible by heights alone. If
the six-edge ordinary exclusive z column has a common coarse
class, its at least four labels touch the three auxiliary
labels. All six ordinary edges then lie in the shared w
origin coarse class (a lower w depth would make a stronger
auxiliary pole). Its literal K4 has at least three far
vertices, all auxiliary with the same leading z value.
If the exclusive z column instead splits, it consists of
two literal triangles exhausting six labels. Each triangle
touching an auxiliary has the same leading z throughout,
must have its w labels in the origin coarse class and
hence has at least two auxiliary labels in its far rows.
Only one triangle can touch the three auxiliaries, and
it contains all three. Thus in either case all auxiliary
labels have the same leading z value. Their total residue
sum forces their shared z source identically zero, so the
other O3 is source-free and imposes the incompatible
three-edge resonance.

For shared-label O3--A6--O3 use actual labels
X,Y,H,V,J,E with masses x,y,h,v,j,e. Normalize the shared
X=(1,1), and write the leading positions
Y=(r,1), H=(s,1), V=(1,k), J=(1,l), E=(r,k).
The last position follows after permuting the two
nonshared labels of each triangle: E needs a supported
row in both columns and cannot be in the central row or
column by the product/centre-of-mass relation. If T
denotes the total six mass, the latter relation and the
two centres of mass give

    k=1+T/(e*(r-1)),
    s=-(x+v+j+(y+e)*r)/h,
    l=-(x+y+h+(v+e)*k)/j.

E's nonzero normal entry fixes the normal scale:
write n_i for the signed mass fraction of label i in its
cell or zero outside the normal support. Then N=lambda*n
with lambda=e*r*k/(2*n_E), because E has no ordinary
edges. For the four nonshared ordinary labels put
D_i=lambda*n_i-m_i*z_i*w_i/2. On each triangle its
share of the degree sum at X is minus the sum of its two
other D's. Thus its ordinary residues on opposite
edges are the negatives of these three D's.

For each triangle impose the actual force at its unique
far row (s in z or l in w). For shared-column leading
positions (1,R,S) and degree sums (D_X,D_R,D_S), the
force condition is
-D_R*(S-R)-D_X*(S-1)-m_S*(S-1)*(S-R)=0
after clearing differences; the auxiliary leading value
in the other column is one. Also require equality of
the three cyclic expressions
D_i^3*(z_j-z_k)/(m_j*m_k)^2
using the corresponding shared coordinates of that
triangle. These give six univariate rational equations
in r. Clearing powers (r-1)^(1,3,3,2,4,4) in the
displayed order (each force then its two differences)
gives polynomials, the first of degree at most three.

The independent finite-field replay in
verify-interior-o3a6o3.py enumerates all 375 sign/cell
assignments: choose supported labels including E,
partition into four cells, then choose the two positive
cells up to overall reversal. It uses mass seeds
(2,3,5,7,11,13) and adjusts one constituent rationally
to enforce the binomial over F_1009. For 371 assignments
the first polynomial has degree three and gcd of the
six is one. Four patterns have one universal excluded
boundary factor. They are exactly the assignments with
E a singleton and same sign as the cell containing X
and possibly H and/or J; Y with H if not in X, and
V with J if not in X are the two opposite cells.
Let P,Y0,V0,e be those four cell totals. The binomial
is P*e=Y0*V0. At r=-V0/e and k=-Y0/e, H and J join
their respective chosen rows, the resolved s,l follow
from the centres of mass, and every ordinary D_i is
zero: the auxiliary product normal has magnitude P/2
per cell and the correct signed mass fractions.
Thus all six polynomials have the common universal
factor r+V0/e, which is an inadmissible coordinate
collision. Its denominators are nonzero here because
r<0 and all masses are positive. After division, the
first polynomial has degree two at the specialization
and the remaining gcd is one in each of the four
assignments. The quotient rank therefore lifts to the
universal mass fields as before, excluding the last
connected three-group alternative.

### Disconnected three groups

An isolated auxiliary group must have at least four
labels; distinct aux depth pairs are label-disjoint.
If isolated size four, the only possible remaining
mixed pair with auxiliary size at most two is O6+A2.
Its two-group six-plus-two geometric exclusion above
applies: the argument uses centre of mass of all six
labels when needed and the three-mass resonance, not
the normal of the pair alone. In particular the
isolated aux labels cannot replace a missing low-depth
ordinary w moment, since all six labels were already
accounted for in that argument. Isolated auxiliary
size five or six leaves no room for another size-two
auxiliary group. If the isolated group is ordinary,
counts three, four, five and seven are impossible
independently of its normal elsewhere (a source-free
ordinary seven would require one coarse class in both
columns, hence a clique). Larger ordinary counts
leave too few edges for a mixed pair.

The remaining possibility isolated O6 together with
O3+A3: the ordinary triangle touches its own auxiliary
group, as otherwise its three labels plus the three
auxiliaries exhaust six and the ordinary w leading
depth is higher than the common nonzero aux w depth,
contradicting centre of mass. Thus the triangle consists
of origin and two far auxiliary labels. The third
auxiliary lies in one of the two far rows, since in
a distinct row its defect would be nonzero and
unsupported. Write (a,b) for the triangle's ordinary
depths, assuming shared z; the aux depths are
(a,b-3 gamma), with common leading w. The isolated
ordinary depths (c,d) are distinct and cannot share
a depth vertex. If O6 is K4 its labels intersect the
ordinary triangle in at most one (one column is higher
depth for one group), so its four labels include the
extra auxiliary. For c<a it inherits the common
auxiliary w leading depth (d>b), making all its z
depths at least a, contradiction. For c>a it inherits
the extra auxiliary's nonzero leading z at a. If
d<b-3 gamma some endpoint necessarily creates a
stronger auxiliary pole; if d>b-3 gamma every label
inherits the same aux w coefficient, so all four
would be auxiliary. Equality shares the w depth with
the aux group, impossible. If O6 splits into two
literal triangles they exhaust six labels. Apply the
same depth argument to either triangle touching the
aux group: c<a or d<b-3 gamma is impossible, and
c>a,d>b-3 gamma would use all three auxiliaries in
that triangle, with the same leading z value.
But their aux leading z support has two distinct
nonzero rows. This excludes the disconnected case.

### Four or more groups

For four connected groups the path alternates two
ordinary and two auxiliary groups. If an ordinary
group of size four or five is an endpoint, its
exclusive coarse class is common. With at least
three aux labels its overlap with them forces a pure
ordinary clique count, and with two the same follows
unless a shared-column split (ruled out in the
connected three-group discussion). For an interior
size-four ordinary group, its terminal auxiliary
neighbor is small (two or three) and supplies three
sources. All ordinary labels belong to that shared
origin coarse class (an outside pair and inside
two edges need at least seven labels). The inner
auxiliary group is shallower in this same coordinate
and cannot overlap. If it has size three this already
exceeds six. If size two, only four ordinary labels
are available, so splitting in the other column is
impossible (an outside unsourced class with at least
two edges plus at least one inside edge would need
at least five labels). Thus it is a clique of the
wrong count. An interior size-five ordinary group
has two auxiliary neighbors of size two. If it
does not split in the terminal shared column it is
disjoint from the inner aux, leaving at most four
ordinary labels and no possible split in the
remaining column. If it splits there, it uses all
six labels with outside triangle and inside
two-edge path (the terminal three sources require
two inside edges). Both inner aux labels are in
the outside triangle and have the same leading
value in that shared coordinate, at the inner
auxiliary depth. That makes the inner A's source
in this coordinate zero for the other O3, forcing
its incompatible source-free resonance.

Otherwise both ordinary groups are size three
and the auxiliary sizes sum to six; every label
is auxiliary. With notation O3--A_j--O3--A_k,
if k<=3 the terminal sources have three rows,
including the origin at the terminal shared depth.
But that depth is 3 gamma greater than the same
coordinate depth of the inner auxiliary group,
and no label has a leading value of higher depth
than the outer pair in that coordinate. Thus
there is no eligible origin label. If k=4 then
j=2; the first ordinary triangle cannot touch a
terminal aux label because that fixes its shallow
exclusive leading value, making its far row give
a stronger auxiliary pole (as in the mixed-ten
path). It cannot be formed using only the two
inner auxiliary labels.

For disconnected four groups, an isolated ordinary
size three, four or five is impossible on the
auxiliary divisor. An isolated O6 leaves three
size-two auxiliaries, at least one of which is
isolated. Isolated auxiliary size two/three is
impossible; if an isolated auxiliary has size
four, with the remaining three groups on at
most eight edges and at most two auxiliary
labels, the only possibility is O3--A2--O3
plus the isolated group. The height/count
contradiction of the eight-edge path applies
unchanged (or a source-free triangle).
Larger isolated auxiliary groups leave too few
auxiliary labels for a mixed component. For
two disconnected mixed paths, eliminating
ordinary sizes four/five as above leaves two
O3 with either A2+A4 or A3+A3. All six labels
are auxiliary. An O3 in a path with small aux
must touch its own aux: if it used only the
other aux group, all three vertices would
have the same shared depth, whereas its
origin and far rows have different depths.
Thus O3+A2 gives the incompatible own-pair
resonance. For two O3+A3 paths each ordinary
origin label belongs to the other aux group.
With the same shared column the two origins
require opposite strict depth inequalities.
With opposite shared columns, depths (a,b)
and (c,d) and first shared z, the first origin
requires c-3 gamma>a, hence d<b-3 gamma.
But its ordinary triangle touches its own
aux group and has common w depth b-3 gamma,
so cannot take that other origin label. This
excludes all disconnected four-group cases.

For five groups the only possible sizes with
at least two ordinary groups are A2,A2,A2 and
O3,O3, so all six labels are auxiliary. A
connected path is A2--O3--A2--O3--A2. The
terminal shared column requires an ordinary
origin label of higher depth than that
terminal aux, but the other two auxiliary
groups have shallower depths in this column.
Thus no label is eligible. A disconnected
path without isolated groups must include
A2--O3--A2; its ordinary triangle avoids
both of those pairs by height in the two
shared origin coarse classes. Only one
other pair remains, too few labels. Six
groups all have size two, so there is no
ordinary group. This proves the conditional
exclusion through mixed support size twelve.
Pure ordinary K5/K6 and mixed size at least
thirteen remain unresolved.

## Mixed thirteen

Two groups would require ordinary size 7 through 11. The
exclusive coarse class is common (with at least two
ordinary edges per class a split cannot yield seven
or more edges). The overlap with auxiliary labels
forces a common shared origin coarse class. Counts
7,8,9,11 are not clique counts, and a K5 would need
at least four far aux labels, not three.

For a connected A--O--A path, the ordinary group has
at least seven edges, and one auxiliary end is small
(total at most six). In its shared coordinate the three
nonzero source rows need at least two ordinary edges
in the origin coarse class, so a split would partition
the six available labels into at most two groups of
three (or more if an outside pair needs four labels).
There would then be at most six edges. Consequently
all ordinary labels are in the origin coarse class
in that column and have higher depth than all labels
of the remote auxiliary end. At least five ordinary
labels plus at least two remote auxiliaries exceed six.

For O--A--O, ordinary size four, five, seven or eight
at an endpoint is excluded by the preceding endpoint
arguments (exclusive class common and overlap, except
potential disjoint O4/O5 with A2, handled by its three
source rows). In particular a five-edge endpoint that
splits in its shared column must use all six labels:
any outside pair needs four, any outside triangle
three, any outside four-edge graph at least four;
the complementary origin class then brings the total
to six or more. This yields overlap and a common
leading exclusive value, so it cannot have any
outside vertex. If its shared sources vanish the
source-free O5 count was already impossible.

Thus the only O--A--O case is O3--A4--O6. Set the aux
depths (a,b), the left O3 at (a,b+3 gamma), and the
right O6 at (a+3 gamma,b). O3 cannot be source-free,
and with four aux labels it cannot have a separate
outside two-edge coarse class in its shared z
column (four labels disjoint from the four aux).
It is a literal triangle and touches the aux set.
If O6's exclusive z has a common coarse class,
there is overlap and hence a common shared w
origin class and a literal K4. At least three aux
have the same nonzero leading z value Z. They
cannot all have this value or the z source for O3
would vanish by auxiliary residual sum. The fourth
auxiliary E has a different leading z value R.
O3 must support E's unmatched z source, and its
common exclusive w value W is nonzero by overlap.
Both z far rows in O3 can only be the auxiliary
with value R and one with value Z in that w class;
the remaining triangle label O lies in the origin
row. The six labels are exactly these ordinary
triangles' union. The K4 has its own w-origin
label and three far labels, one shared with O3.
Let x be the shared mass, e the mass of E and o
the mass of O. Summing the w centre of mass over
the six and the auxiliary z*w product sum gives
R/Z=1+o/e. The cyclic cubic magnitude condition
on O3's ordinary triangle at positions
(0,1,1+o/e) gives x^2*(o+e)^4=e^3*o^3 (substitute
ordinary masses o,x,e as in the mixed-nine L case).
This nonidentity depends only on three freely
variable masses on any auxiliary rank-one quadric.
If O6 splits, its two literal triangles exhaust
six labels, both touching the four auxiliaries.
Each then shares a nonzero z leading value at a.
There is no origin-row label for O3. To consist
entirely of far labels O3 would require three
auxiliaries with the same leading w value, but
each O6 triangle contains distinct w subclasses
at b, so can supply at most one. Impossible.

For disconnected three groups, an isolated A4
leaves O7+A2 as the only mixed pair not exceeding
six aux labels; isolated A5 or A6 cannot accompany
another auxiliary group. Isolated ordinary counts
3,4,5,7,8 are already impossible and greater
ones leave too few for a mixed partner. The
remaining isolated O6 with O3+A4 is independent
in both depths. Write (c,d) for the O6 depths,
and (a,b-3 gamma) for the aux depths in the other
component (assuming its triple shares z). O6
must touch the aux set. If c<a then d>b and any
ordinary clique with overlap inherits its
nonzero shallow aux w value; the whole clique
would have z depth at least a, impossible. If
c>a, any such clique inherits the nonzero aux
z value of depth a. For d<b-3 gamma the clique
makes a stronger auxiliary edge, and equality
shares a depth vertex, impossible. With
d>b-3 gamma all labels of that clique have
the same leading z,w values and all are aux
in the very same depth group. In a literal
K4 this would be all four aux with equal
nonzero z,w values, so their residue sum
cannot vanish. If O6 splits into two literal
triangles exhausting six labels, both must
touch the four aux; then all six would be aux.
This excludes disconnected three groups.

For a connected four-group path the two ordinary
sizes and two auxiliary sizes are among
(3,6;2,2),(4,5;2,2),(3,5;2,3),(4,4;2,3),
(3,4;2,4),(3,4;3,3).
Ordinary endpoints of size four or five are
impossible by the earlier endpoint argument.
With O3 and O6, consider first O6 as endpoint.
Its auxiliary pair has distinct leading values
in the exclusive O6 column because the other
O3 shares that column and needs a nonzero
source. Any overlap of an O6 clique with
the pair would force a common leading value
there and at least two aux far labels, a
contradiction. (In a common coarse class the
clique would be K4 and need at least three.)
Thus O6 avoids the inner pair and uses four
ordinary labels. The other O3, attached to the
small terminal pair, also avoids the inner
pair by height in that terminal shared
origin column. The two ordinary groups then
cannot fit in four labels, since their
different depths allow at most one shared
actual label. If O6 is interior, either it
is all in the terminal shared origin coarse
class and avoids the inner pair by height, or
it splits in that column into two triangles
and uses all six labels. In the latter case
the outside triangle contains both inner aux
labels, forcing equal leading values in that
coordinate at the inner aux depth. The other
O3 is then source-free. In the former case the
other O3 avoids both inner aux labels (else
its opposite aux pair gives a three-mass
resonance), again too few available labels.

An interior O5 with terminal small auxiliary
has three source rows in that column. If O5
splits there it uses all six labels, with an
outside literal triangle containing the
entire inner aux group: their shallower
leading coordinate is consequently common,
zeroing the sources for the other O3. If
it does not split, it avoids all inner aux
labels by height. At most four ordinary
labels remain, insufficient for a split
in the other column (an outside pair plus
an inner edge needs six, an outside
triangle plus an inner edge at least five).
The wrong clique count follows. For interior
O4 with terminal size at most three, its
shared terminal column does not split (three
sources), and the inner aux group of size
at least three is disjoint by height. The
only remaining O4 interior has terminal
A4 and inner A2. All six labels are then
auxiliary. In its terminal shared column,
any outside unsourced ordinary coarse class
can use only the two inner labels, too few.
Thus all its labels are among the terminal
four aux. Their exclusive aux column splits
at its leading depth into one subclass or
two pairs. Two pairs allow at most two
ordinary edges (each ordinary edge needs
higher depth in that column). One subclass
has a nonzero leading value at the aux
depth, strictly shallower than the middle
ordinary depth. It cannot serve the
inner aux group's origin sources in that
column. The ordinary column is then source-free
and cannot split 2+2 on four labels. Both
ordinary coarse classes are common and
four edges impossible.

For disconnected four groups, two mixed
pairs have to be O6+A2 and O3+A2 (the only
sizes not already impossible by the
endpoint clique/count constraints and
the six-aux cap), and the former is excluded.
With an isolated A4 the only possible
remaining three groups are O3--A2--O4,
already excluded at the O4 endpoint.
A bigger isolated auxiliary is incompatible
with the aux cap. With isolated O6 there
remain A2--O3--A2, whose ordinary triangle
avoids both aux ends by height in its two
origin coarse classes, too many labels.
Other isolated ordinary counts either are
incompatible or leave insufficient support
for any such mixture.

For five groups the only possible ordinary
and auxiliary multisets are (3,3,3;2,2) or
(3,4;2,2,2). In a connected path of the
first kind, place the middle ordinary
depths at (a,b), with aux depths
(a,b-3 gamma),(a-3 gamma,b) and the left
endpoint ordinary depths (a+3 gamma,b-3 gamma).
This endpoint triangle avoids its own
aux pair by the three-mass resonance
whenever it touches. If it touched the
other pair its high z coarse class
would acquire a nonzero leading value
at a-3 gamma, and each far shared w
vertex at b-3 gamma would produce a
stronger auxiliary pole. Hence its three
labels and the four auxiliary labels
are disjoint, impossible. In the second
multiset all six labels are auxiliary.
The terminal shared column of the
connected A--O--A--O--A path has a
nonzero origin source from its terminal
pair. That pair's shared-coordinate
depth is strictly higher than in both
other auxiliary groups, so none of the
six labels can be a required origin-row
vertex. For disconnected paths without
isolated groups, the first multiset
requires O3--A2--O3 plus O3--A2, and
the second A2--O3--A2 plus O4--A2
(or swapping O3/O4). Three-group
O3--A2--O3 or O4+A2 is already impossible;
the A2--O4--A2 case likewise has both
origin coarse classes common and wrong
clique count. Six groups at thirteen
violate the auxiliary label cap. This
finishes the mixed-thirteen exclusion
at a generic auxiliary rank-one divisor.

The remaining partner alternatives are pure ordinary K5/K6
or a mixed support with at least fourteen strongest edges.
The work above does not exclude these or mass-exceptional
strata without a purely auxiliary pole.

## Mixed fourteen: only the two-group sourced K5 remains

First, an ordinary depth group of size at least eight
must lie in a single pair of coarse classes. In any
column there is at most one sourced coarse class (the
origin class), and an unsourced class needs at least two
edges and three labels. If there are multiple classes,
either two have at least three labels each, or one of
them, possibly sourced, has two labels and the other
has at most four. In either case at most seven edges
fit. The size-at-least-eight group therefore is a
literal K5 or K6. In a mixed component it must touch
any neighbouring auxiliary group by the label count.
The ordinary exclusive leading value inherited from
that group forces all ordinary endpoints into the
shared origin coarse class and every far ordinary
endpoint to be auxiliary in that group. Thus there
are at least four (respectively five) aux labels in
the neighbouring group. A second neighbouring group
has depth lower by 3 gamma in the shared coordinate
of the first, and is disjoint from the five or six
ordinary labels, impossible. K6 touching an auxiliary
group gives the same nonzero leading value on all
six ordinary labels in the shared-pole opposite
coordinate, contradicting the centre of mass.

With two groups at fourteen, ordinary sizes 8,9,11,12
are not cliques and the only remaining sizes are
ordinary 10 with auxiliary 4. The latter are the four
far labels of a literal K5 with one origin. All five
ordinary labels have the same nonzero leading w
value. The sixth label must balance their w centre
of mass at the same leading w depth, so it has
strictly higher z depth than the aux labels; otherwise
it creates an extra or stronger auxiliary pole.
This is the sourced K5 to analyze below.

A connected A--O--A path at fourteen needs a K5 or K6
(ordinary count at least eight), already excluded by
the two-neighbour argument. For O--A--O, ordinary size
at least eight would add at least four adjacent aux
and the other ordinary group, exceeding fourteen,
while ordinary endpoints of size 4,5,7 are excluded
as before. Thus the only paths are O3--A5--O6 and
O6--A2--O6. For the first, if O6 has one exclusive z
coarse class, it touches auxiliaries, hence is a K4
with common nonzero leading z value Z. O3 is a literal
triangle (its shared column cannot split since an
outside pair uses four labels disjoint from all five
aux labels), and touches the aux set, so has common
nonzero leading w value W. The two ordinary groups
share precisely one label (higher depth in one
coordinate allows at most one), and their union uses
all six labels. Their intersection has the pair
(Z,W) and is auxiliary. The unique nonauxiliary
label must be either the z origin in O3 or the w
origin in O6. Inserting both centre-of-mass
identities into the auxiliary product sum therefore
gives -ZW times the total mass (include that origin
label at product zero), impossible. If O6 splits,
both literal triangles touch auxiliaries (there
are five auxiliaries and all six ordinary labels).
Each triangle then has a nonzero common leading z
value. Thus O3 cannot include a z origin label, and
would consist of three aux with a common leading w,
at most one from each O6 triangle (distinct w
subclasses there). Impossible.

For O6--A2--O6, if both shared columns are sourced
the two auxiliary labels have distinct leading
values in both coordinates. No ordinary clique
touches an aux: its common opposite leading value
would require at least two far aux with that same
value (or three in a K4). Here each group of six
ordinary edges is a literal K4 or consists of two
literal triangles, by the exclusive-column coarse
classification; overlap puts all labels of the
touching clique in the shared origin class.
Therefore both ordinary groups would have to be
K4 on the same remaining four labels, impossible.
If one shared source is zero, the opposite
ordinary group has the active source; its
exclusive leading values of the two aux labels
agree, and their shared leading values are
distinct. Overlap in a K4 would need three aux;
if it splits into two triangles, the one
touching contains both aux, and the other
triangle is either source-free in both columns
or has strictly higher opposite leading depth.
The former forces the excluded three-mass
resonance, the latter contradicts w (or z)
centre of mass because the six labels are
exhausted. The inactive-source O6 cannot touch
an aux at all because their leading values in
its exclusive column are distinct. Thus again
both groups would be K4 on the same four labels.

### More than three groups at fourteen

With four connected groups, two are ordinary and
the possible (ordinary;auxiliary) sizes are
(3,7;2,2),(4,6;2,2),(5,5;2,2),(3,6;2,3),
(4,5;2,3),(3,5;2,4),(4,4;2,4),(3,5;3,3),
(4,4;3,3).
Ordinary endpoints of size four, five and seven
are impossible by the prior endpoint arguments.
An interior O7 facing a terminal small aux has
the shared origin coarse class and avoids the
inner pair by height, so at least five plus two
labels. An interior O4 with a terminal small
aux of size two can have only one shared origin
class there (three distinct source rows). This
excludes the inner pair by depth, so there are
at most four ordinary labels and no split in
the other column (an outside unsourced pair
already needs four, or, with no sources, any
split needs at least two such pairs). Both
ordinary columns common gives the wrong clique
count. This applies to (4,6;2,2).

For (3,6;2,3) with O6 interior and the terminal
small aux, splitting its terminal shared
column would give two literal triangles
using all six labels. Every inner aux
label is shallower there and belongs to
the outside triangle. Their leading
values in that column must then agree,
making the opposite O3 source-free.
Without splitting, O6 avoids the inner
aux by height; if the inner count is
three it cannot fit, while with inner
size two it is K4 on the other four
labels. O3 avoids that same inner pair
(overlap gives conditional three-mass
resonance); both ordinary groups cannot
fit in four labels with at most one
intersection. With O6 at the endpoint,
overlap with the inner auxiliary group
forces either three same-leading aux in
K4, or two same-leading aux in an
exhaustive split of two triangles. In the
split, at most one triangle can touch the
inner group (at most three labels), so all
members of that group go in the one
triangle. In either case every inner
aux has common leading value in the
exclusive O6 column; its source for the
other O3 vanishes by the aux residue sum.
Thus O6 must avoid the inner group. Size
three exceeds the label cap, and size two
again implies literal K4 on the other four
labels; the interior O3 avoids the pair
by height in its terminal shared column.

For (3,5;2,4) and (3,5;3,3) there are six
auxiliary labels, so every ordinary label
is auxiliary. If the terminal aux size is
at most three, its nonzero origin source
in the adjacent O5 column has no possible
label of strictly higher depth: all aux
labels of the other group are shallower,
and the terminal labels themselves have
exactly the source depth. If terminal
size four and inner size two, the O3
endpoint touches its own pair or would
use only terminal aux labels. Those
terminal aux have strictly higher z
depth in the O3 shared z column and can
therefore furnish at most its origin
label. The O3 must use both own aux
labels, fixing its common exclusive w
leading depth at the inner auxiliary
depth; it cannot also take the terminal
origin label of lower w depth. This
finishes connected four-group paths.

For disconnected four groups consisting
of two mixed pairs, ordinary count and
aux cap leave O6/A2 plus O3/A3, or
O6/A3 plus O3/A2. The first has the
already excluded geometric O6/A2. In
the second the O3 avoids its own aux
pair (three-mass resonance), hence
intersects at least two other auxiliary
labels. Their shared z depth relative
to the triangle must be exactly its
source depth, since at lower depth no
overlap is possible and at higher
depth only the one origin label can
overlap. This equates the two auxiliary
depth pairs, whether the paths' shared
columns are the same or opposite.
For a disconnected three-group component
plus isolated group, isolated aux must
have size four (else none are available
to mix), leaving O3--A2--O5 or
O4--A2--O4, both excluded at an
ordinary endpoint. Isolated O6 leaves
two ordinary threes and one auxiliary
pair, or one ordinary four/two pairs,
or one ordinary three with aux two and
three. These are earlier geometric
O3--A2--O3, A2--O4--A2 and A2--O3--A3
exclusions. Other isolated ordinary
counts either are source-free impossible
or leave too few edges.

For five groups with three ordinary
and two aux groups, the possible sizes
are O3,O3,O3 with A2,A3, or O3,O3,O4
with A2,A2. The connected path is
O--A--O--A--O. With O4 in the second
multiset it is either an impossible
endpoint or the middle group; there
each shared column receives from a
size-two aux either no source or three
sources, both enough to force the
common coarse class (a split would
require two disjoint pairs or a pair
plus three source labels). Four edges
are impossible. In the first multiset
the endpoint triangles cannot touch
the remote auxiliary set (inheritance
of its shallower opposite leading
value gives a stronger aux pole in
a far row), as in mixed thirteen.
With five aux labels they therefore
must touch their own aux set, and
the A2 end gives the three-mass
resonance. For five groups with two
ordinary and three aux, all six
labels are aux. A connected
A--O--A--O--A path has a nonzero
origin source from a terminal pair
in the highest shared-coordinate
depth, with no aux label of higher
depth. Disconnected paths contain
one of the geometric/source-free
three- or two-group exclusions:
O3--A2--O3, O3--A3--O3,
O4/A2, O5/A2, A2--O4--A2,
or A2--O5--A2 (the last two
are excluded by the shared origins
and disjoint heights as before).
Six or more groups need at least
eight auxiliary labels. Thus all
mixed fourteen except the two-group
sourced K5 are excluded.

### Sourced K5 algebra and the boundary still to resolve

Normalize W and the nonzero normal scale to one as before.
Let z_0=0 and let the four far coordinate values be z_i.
The degree sums are D_i=N_i-m_i*z_i/2 (with D_0=N_0).
The weighted z barycentre and second moment constrain z
by sum_far m_i*z_i=0 and
sum_i N_i*z_i=(3/2)*sum_far m_i*z_i^2.
Given D and pairwise distinct z, the space of undirected
residues with these five degree sums has dimension five.
The z force map on its translation space takes values in
the two-dimensional kernel of the 0,1,2 moment rows.
It has exactly rank two: take zero-degree variations
supported on K4s (0,1,2,3) and (0,1,2,4).
For any four distinct z, the force image of such a K4
variation is its Vandermonde kernel line, with all four
entries nonzero. Indeed the kernel of the four degree
sums includes the two independent weights on opposite
edge pairs, and the row at 0 of their force cannot vanish
identically (difference of reciprocals of distinct gaps).
These two lines are independent by their exclusive
coordinate supports. The prescribed z force therefore
leaves exactly three linearly free residue variables.
The remaining equations require the candidate
w differences m_i^2*m_j^2/(u_ij^2*(z_i-z_j))
to satisfy all cycle sums and their exclusive cubic force
system. They are saturated algebraic equations in the
two-dimensional z quadric and three residue parameters.

For ratios z_j/z_1, solving the moment quadratic for the
scale z_1 would divide by a homogeneous quadratic Q.
Unlike the sourced K4 one-parameter case, the ratio
plane can have common complex roots of Q and the
linear normal form L. At those roots the scale is free
and must be handled separately (or use the projective
quadric without dividing by Q). The identities and
finite certificates above do not settle this K5 system.
It is the concrete remaining mixed-fourteen obstacle,
in addition to the pure ordinary K5/K6 and larger
mixed supports.

## Global reduction of all larger mixed supports

The preceding case-by-case cutoffs can be closed at all
larger supports. This section uses the same fixed maximum
pole order and geometry of occupied coarse classes. It does
not rule out the sourced K5 system isolated above.

First, in any shared coordinate column a nonzero auxiliary
source has at least three nonzero subclass entries. Indeed
its entries (including the origin class) sum to zero and
their coordinate-weighted sum equals the sum of residues in
its auxiliary depth group, also zero. Subclasses have
distinct leading coordinate values; two nonzero entries
cannot have both sums zero. Thus a sourced origin coarse
class needs at least two ordinary edges; an unsourced coarse
class also needs at least two edges by the no-singleton
rule. This applies at any sizes and does not require the
auxiliary group to have an exclusive opposite column.

In either column, a split of an ordinary depth group
therefore uses at least two separate sets of three actual
labels, since each class has at least two edges. With only
six labels the split has at most three edges in each of
two classes. An outside two-edge class in particular needs
four distinct labels by the projected parallel-pair
argument. This extra count also applies to any separate
coarse class with no sources, even if it contains the
coordinate origin.

It follows that any ordinary group with seven or more
edges has a common coarse class in each column, and thus
is a complete literal clique, necessarily K5 or K6. Four
ordinary edges are also impossible: a split would need
2+2. If both are unsourced it needs eight labels, and if
one is sourced the other already uses four distinct labels
disjoint from at least three labels in the sourced class.
Without a split there is no four-edge clique. For five
ordinary edges, any split is 3+2, where the three-edge
component must be outside the origin source class and
is a literal triangle, and the inside consists of two
ordinary edges on three labels, hence a literal path.
This uses all six labels. If the other column has a
common coarse class, the ordinary labels touch the
auxiliary source group, forcing them to inherit its
nonzero leading value in that other column. The outside
ordinary labels would then give a stronger auxiliary
pole, because their coordinate depths in the split
column are lower than the source depth. If the other
column also splits, its coarse groups respect actual
connected components, so the two-edge path must be its
sourced inside class as well. The literal triangle is
source-free in both columns and gives an ordinary
three-edge mass resonance incompatible with a generic
auxiliary rank-one divisor. A nonsplitting ordinary
five is again not a clique.

Ordinary size three is a literal triangle (there are
too few edges to split coarse classes). Ordinary size
six is either a literal K4, or splits in a column into
two disjoint literal triangles occupying all six
labels. These reductions permit no ordinary group
sizes besides 3,6,10,15 over the generic auxiliary
divisor.

We next control how many different ordinary depth
groups can coexist. Any two literal cliques in
different ordinary depth pairs share at most one
label: in the column where one clique is at higher
depth, its coarse class contains at most one of the
distinct lower-depth subclasses used by the other.
If one ordinary group is a split six, its two
triangles partition the six labels. Any third
ordinary triangle or bigger clique from a different
depth group would share at most one with each, which
leaves at most two vertices. Thus a split six cannot
coexist with any other ordinary group. Two literal
K4s cannot coexist either (already need at least
seven labels), and any smaller ordinary clique
coexisting with K4 must contain its two external
labels; at most one different triangle can do so,
since otherwise two triangles would share that pair.
Finally three literal ordinary triangles on six
labels with distinct depth pairs and intersections
at most one would have to have pairwise intersections
of size one at three distinct labels. The z
valuations of the three edges joining those shared
labels are the three distinct z depths of those
triangles (distinct ordinary depth pairs have
distinct z depths). This contradicts the
ultrametric inequality that the least of three
difference valuations occurs at least twice.

If an ordinary group is K5, there is at most one
label off it. In the column where a different
depth group is at higher depth, each coarse class
can contain at most one K5 label. Any edge of the
other group must therefore meet the one external
label, and there can be at most one edge, already
excluded. For K6 this is immediate. Thus an
ordinary large clique cannot have another ordinary
group. As shown in the fourteen-edge section,
in a mixed pole K6 violates centre of mass,
and K5 meets just one adjacent auxiliary group,
which needs at least four labels (every far ordinary
vertex in the shared column is auxiliary). There
can be no other aux group disconnected from it:
any isolated aux group needs at least four labels,
disjoint from that adjacent group. Nor can K5 have
a second adjacent group, by the height gap. The
only possibilities are therefore K5 with four,
five, or six auxiliary labels. With five aux the
K5 has at least four in one leading class of the
exclusive aux column, so all five must be in
that class (an additional singleton cannot
balance). With six aux the K5 has all its five
labels auxiliary in the same exclusive leading
class, so again every aux label is in that class.
In either case the exclusive aux leading value
is common. There is a nonzero origin source in
the shared column, so K5 includes an origin
label that is not auxiliary. This immediately
excludes six auxiliaries. It also excludes five:
the K5's origin plus the five auxiliaries use
all six labels and have the same nonzero leading
value in the exclusive aux coordinate, violating
centre of mass. Only the earlier sourced K5 with
four auxiliaries survives.

Without K5/K6, there are at most nine ordinary
edges, attained only by a literal K4 and one
triangle with one shared label. Since there are
at most six aux labels, any mixed support of
size at least fifteen would have exactly nine
ordinary and six auxiliary edges. Its ordinary
graph is the connected union just described,
spanning every label, all auxiliary. If two
aux labels belong to different auxiliary depth
pairs, their two coordinate depths are
oppositely ordered (their sum is -gamma). Their
mutual edge then has the two strictly smaller
coordinate depths, with sum less than -gamma;
it cannot be a strongest ordinary edge. Thus
the connectivity forces all six auxiliary labels
to have one common depth pair (alpha,beta).
In these units every ordinary coordinate
difference has depth at least its auxiliary
coordinate depth. Write the ordinary K4 and
triangle depth pairs (a,b) and (c,d), and
interchange columns to assume a<c, b>d.
The triangle must have a neighbouring auxiliary
group or else it gives its source-free
three-edge resonance, incompatible with the
generic auxiliary mass divisor. Since
c>a>=alpha it must share d=beta. Its z leading
value Z is common. The K4's w leading value W
is common because b>d=beta. If a>alpha then
all K4 points have common z leading value Z
too, inherited from the shared label, contrary
to centre of mass of all six. Otherwise
a=alpha, and the K4 and triangle still have,
respectively, common w leading W and common
z leading Z, with shared label (Z,W). Both Z,W
are nonzero. Their auxiliary product sum can
be written

    W*sum_K4(m_i*z_i) + Z*sum_triangle(m_i*w_i) - m_X*Z*W.

Using both leading centres of mass, the first
two terms are minus Z*W times the mass of the
triangle outside K4 and of K4 outside the
triangle. The result is minus Z*W times the
positive total mass, contradiction.

In particular over a generic auxiliary-only rank-one
vertical divisor, every possible required partner is
now in exactly one of these three unresolved models:
pure ordinary K5, pure ordinary K6, or the sourced
K5 with four auxiliary far labels. This does not
rule out a vertical divisor lacking a purely auxiliary
pole, or smaller-dimensional mass exceptions.
