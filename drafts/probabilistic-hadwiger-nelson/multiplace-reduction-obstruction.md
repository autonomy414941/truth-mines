# A multi-place obstruction to residue-only six-colourings

This is a restriction on one upper-bound strategy for Hadwiger–Nelson, not
a lower bound of seven on the real plane. Real-closed-field transfer
reduces the six-colour upper bound to the plane over the real algebraic
numbers. The following test shows that a plan based on choosing finitely
many nonarchimedean places where all unit directions are integral and
then colouring from a finite number of digits at those places cannot
work over every real number field, even over real quadratic fields.

## A local graph bound, uniform in precision

Let O be the ring of integers of a nonarchimedean local field of odd
residue characteristic, with maximal ideal (π) and residue field of size
q. On (O/π^m)^2 join two points when their difference has x²+y²=1.
Write d=q−χ_q(−1), with χ_q the quadratic character of the residue field.
The graph is d q^(m−1)-regular by smooth lifting: a solution at one
level has q lifts at the next because its nonzero reduction gives a
nonzero gradient. For every m≥1 its normalized adjacency eigenvalues
are at least −2√q/d.

For m=1 the field eigenvalue bound is the standard finite Euclidean
graph calculation of [Medrano–Myers–Stark–Terras](https://www.sciencedirect.com/science/article/pii/0377042795002618).
For completeness, inserting an additive-character constraint for
x²+y²=1 and completing the square gives, at a nonzero Fourier vector ξ,
χ_q(−1) times the sum over t≠0 of ψ(−t−(ξ₁²+ξ₂²)/(4t)).
The Weil bound is 2√q in the nondegenerate case; when the second
coefficient is zero the sum is −1.

For m≥2 use an additive character of O/π^m nontrivial on the top ideal.
Scaling this character parametrizes all additive characters: for any
nonzero scalar the corresponding principal ideal contains the top
ideal, so the parametrization is injective and the finite groups have
the same size. A nontrivial Fourier vector whose two coordinates are
divisible by π factors through a lower level. Its normalized eigenvalue
is unchanged by passing to that lower level, since every unit vector
lifts with the same multiplicity. For a primitive Fourier vector ξ,
sum over the last-digit fiber of every vector u at level m−1. The fiber
is a translate of the q-element tangent line ū·h=0, where ū denotes
the reduction of u. The character
sum vanishes unless the reduction of ξ is parallel to ū; in fact the
top-ideal additive character is nontrivial on the residue field and a
nonzero residue-field linear functional on this line is surjective.
There are at most two unit vectors ū parallel to a given nonzero
residue vector. Each has at most q^(m−2) representatives at level m−1,
and each surviving fiber contributes at most q. Thus the primitive
normalized eigenvalue has absolute value at most 2/d, proving the bound.

## Combining selected places does not help if they are all large

Let F be a number field, v range over a finite nonempty set of distinct
finite places, and fix a positive precision m_v at each. Denote by
O_S the elements of F integral at these selected places, with no
condition at other places. Suppose all q_v≥103. There is no proper
six-colouring of O_S² that depends only on the tuple of reductions
modulo π_v^(m_v).

Indeed weak approximation makes the reduction map onto the product of
the finite vertex sets. Moreover every edge of the categorical graph
product lifts to an actual unit edge in O_S². To lift a product edge,
first lift its starting vertex by weak approximation. For its direction,
lift each local modular solution to an exact local solution by Hensel's
lemma, using one nonzero partial derivative. Approximate those local
directions to the requested precision by rational circle parameters
t_v in F_v, using
((1−t²)/(1+t²), 2t/(1+t²)); the exceptional point (−1,0) is obtained
as a limit as |t|_v→∞. A single t in F approximates the finitely many
parameters by weak approximation. Its direction is integral at all
selected places and has their specified residues. This proves edge
lifting, so a putative reduction-only colouring must colour the whole
finite product.

The normalized adjacency of that product is the tensor product of the
normalized adjacencies. Each negative eigenvalue of a factor has
absolute value at most 2√q_v/(q_v−1)<1/5, and all its eigenvalues have
absolute value at most one. Every negative product eigenvalue therefore
has absolute value less than 1/5. Hoffman's bound gives chromatic number
strictly larger than six. In particular this does not use any general
chromatic-number assertion about categorical products of graphs.

## A specific real quadratic field obstructs the universal strategy

Take M=8 times the product of the odd primes at most 101 and
F=Q(√(M−1)). The radicand is positive and is 7 modulo 8, hence is not a
square. For every rational prime p≤101, 1−M is a square in Q_p (it is
1 modulo p for odd p, and 1 modulo 8 at p=2). Each completion of F above
such p contains a square root of −1: multiply a suitable square root of
1−M by the inverse of √(M−1). Approaching that root by parameters in F
in the rational circle formula produces unit directions with unbounded
v-adic coordinate absolute values, since the denominator tends to zero
while 2t does not. Thus none of these places has the integrality property
needed by the proposed strategy. All remaining places have residue
size at least 103 and are obstructed, even jointly and at arbitrary
finite precision, by the product argument.

These conclusions do not rule out a colouring that handles nonintegral
unit directions at the small split places, uses more than finitely many
digits, uses information other than reductions, or varies the data with
the vertex in a way that does not factor through the fixed reductions.
The closest quadratic-graph input is the cited field spectrum (also
compare the local-field Borel problem of
[Bardestani–Mallahi-Karai](https://arxiv.org/abs/1507.05300)); this argument
does not use a Borel obstruction to assert anything about arbitrary
colourability of a split local graph.

## Even almost-everywhere continuous completion rules are obstructed

For the same F, select any finite nonempty set of finite places, now
allowing small split places. There is a compact open additive subgroup
K of their product plane and a symmetric probability ν on simultaneous
unit directions in K such that convolution on K has normalized spectrum
bounded below by −ρ for some ρ<1/5.

At a large place take the uniform probability on integral unit
directions, obtained as the inverse limit of the uniform finite-digit
measures. This is consistent by the constant lift count. On the compact
additive group O² every continuous Fourier character factors through
some finite quotient, so the preceding bound applies. At a small split
place use a linear change to the hyperbola xy=1, and transport the
chopped hyperbola measure of
[Bardestani–Mallahi-Karai, Lemma 3.8](https://arxiv.org/html/1507.05300#S3.SS2)
along the inclusion of the Q_p hyperbola and the inverse linear change.
Its Fourier transform is bounded below by a quantity tending to zero
as the chop parameter increases: restrict each ambient continuous
character to the Q_p subspace to use their exact estimate. Its support
is compact, so it lies in a sufficiently large compact open additive
subgroup of the local plane. The subgroup's characters extend to the
local additive group (equivalently, work with the usual self-dual
local-field Fourier pairing). Taking the product of these probability
measures gives the spectrum claimed, since a negative product must use
at least one negative factor of absolute value at most ρ.

Let c be a proper six-colouring of F². Say that a point z of the product
plane is determined locally by c if some open neighbourhood of z has
constant c on its diagonal F² points. These determined sets are open,
disjoint by density, and have a well-defined label. No two such points
with the same label can differ by a simultaneous unit direction:
weak approximation and the rational circle parametrization approximate
the first point and all local directions simultaneously, producing a
unit edge over F whose endpoints are in the two witnessing open
neighbourhoods. This last use does not require integrality.

On any coset of K, normalize Haar measure and let f_i be the indicator
of the open set determined with label i; put m_i=∫f_i and m=Σ_i m_i.
With T the averaging operator for ν, each ⟨f_i,Tf_i⟩ is zero, by the
exclusion of simultaneous unit pairs. Constants have eigenvalue one,
and on their orthogonal complement T≥−ρ. Thus
0 ≥ (1+ρ)Σ_i m_i²−ρm ≥ (1+ρ)m²/6−ρm.
In particular m≤6ρ/(1+ρ)<1 on every coset. No proper six-colouring can
therefore be the restriction of a rule on the product completions
that is continuous at Haar-almost-every point. This rules out
completion algorithms that read adaptively many digits but decide on
a neighbourhood at almost every input. It does not exclude a rule
continuous only at the algebraic inputs: their diagonal image is
Haar-null, and its open constant neighbourhoods could be dense with
a complement of positive Haar measure. No measurable-to-arbitrary
transfer is being asserted.

## Valuation diversity required in any seven-colour witness

The nonintegral case admits the following direct filter on actual
algebraic embeddings, even when the preceding completion argument
does not apply. Embed a finite real unit-distance graph with
coordinates in a real number field F. At any finite place w of F(i),
let q be its residue-field size and choose a uniformizer and fixed
representatives of residue digits. For a vertex write s=x+iy and
t=x−iy in the completion at w. For each unit edge the coordinate
differences satisfy Δs Δt=1. Let n₁<⋯<n_k be the distinct valuations
of Δs over the edges; its partner Δt then has valuation −n_j.

For any pair of consecutive valuation levels a<b in this list, use
one residue-valued colour digit
digit_a(s) + digit_(-b)(t), adding in the residue field. Along an
edge of level a the first digit differs and the second agrees,
because the valuation of Δt is −a>−b. Along an edge of level b
the second differs and the first agrees. This holds also for
negative digit positions: if the difference has valuation j, the
expansions agree strictly below j and differ at j. Pair the listed
levels and, for an unpaired last level, use its s digit. The resulting
tuple is a proper colouring with at most q^ceil(k/2) colours.

Consequently any seven-chromatic finite witness must have at least
five distinct edge-direction valuations at every place of F(i) with
residue size 2, and at least three at every place of residue size
3, 4 or 5. This applies to the actual algebraic witness and not just
to a residue graph. A rotation by a unit complex number merely
translates each such valuation set, so it cannot bypass this filter.

One limitation is that it is not enough to count only which digit
inequalities could hold and then expect the resulting relaxation
always to be six-colourable. In the binary residue case that
relaxation has vertex set {0,1}^{2k}, with two digit strings per
vertex. At level j two vertices differ in both j-th bits, agree
on all lower positions in the first string, and agree on all
higher positions in the second. Other bits are unrestricted.
The relaxation is a Cayley graph on the binary vector space,
of degree k·2^(k−1). At Fourier vector (u,v), level j contributes
zero unless u has no nonzero position above j and v has no
nonzero position below j; when it contributes, its value is
2^(k−1)·(−1)^(u_j+v_j). The contributing positions form an interval
and only its two endpoints can contribute negatively. The minimum
is exactly −2·2^(k−1) for k≥2, attained by taking the sole nonzero
u-bit and v-bit at adjacent positions in ascending order. Hoffman
therefore gives at least 1+k/2 colours for the relaxation. The
real algebraic directions are not known to realize that graph;
the argument is a scope check, not a lower bound for the plane.

### The binary digit-only relaxation cannot handle five levels

For this binary graph the threshold for six-colourability is exactly
four levels. The paired-digit construction gives four colours at up
to four levels. At five levels every independent set has size at most
168, and 6·168<1024. Larger levels contain the five-level graph by
fixing all other bits. Neither this graph nor the counting certificate
is a unit-distance witness in the real plane: a single edge level
already contains a K_{2,3} when k≥3.

Here is the reduction used in the finite certificate, reproduced by
`verify-binary-valuation-relaxation.py`. Identify a vertex (a,b) with
the unique path through a binary butterfly that starts at b and
replaces its bits by the bits of a in order. At level j, paths in a
fixed context (the already replaced prefix and the unprocessed suffix,
excluding position j) enter and leave a two-by-two switch. An
independent collection cannot use opposite corners of this switch
matrix. Its allowed entries can therefore be enlarged to a full row
or a full column, giving four choices at every switch. Conversely a
compatible switch system counts only mutually independent paths.

At the first level, with both inputs weighted one, merging them onto
one output dominates duplicating one input, for any subsequent
nonnegative completion weights. At the last level the reversed
argument allows duplicating from just one input to both outputs.
After deleting these two levels, the middle three bits give four
independent three-bit subnetworks indexed by the first output bit
and the last input bit. Each permitted source and target in such
a subnetwork has weight two, so subnetwork path counts are multiplied
by four. For each fixed last input bit the eight possible middle
inputs are partitioned between the two first output bits; for each
fixed first output bit the eight possible middle outputs are
partitioned between the two last input bits.

Let T(a,b) be the maximum path count in a three-bit subnetwork
with a permitted inputs and b permitted outputs, allowing all
switch choices. The verifier computes this small table exactly:
for the first switch each zero-input pair contributes (0,0), each
one-input pair is duplicated to (1,1), and each two-input pair
merges to (2,0) or (0,2). Enumerate the middle switches; in each
last switch with current input weights r,s the optimal contribution
for zero, one, or two permitted outputs is respectively 0, r+s,
or 2·max(r,s). A dynamic program allocates the output budget.
The full five-level count is bounded by
`4 max (T(a,c)+T(b,8−c)+T(8−a,d)+T(8−b,8−d))` over a,b,c,d
from zero to eight, using the stated partitions. Maximizing this
upper bound gives 168; it does not require simultaneous attainment
of the optima in the four subnetworks.

### One exact norm-condition improvement beyond the digit-only cutoff

At a residue-size-two place of F(i), suppose the five distinct edge
valuations are u<c−1<c<c+1<v. Then the actual configuration is
four-colourable. Gaps at the two ends can be arbitrary. This uses the
norm condition, so it does not contradict the five-level relaxation
bound.

Write d_j for the binary digit at position j in the chosen uniformizer.
Use the following two colour bits (sums modulo two):
* d_u(s) + d_(−c+1)(t);
* d_(−v)(t) + d_c(s) + d_(c+1)(s).

For an edge of level u or c−1 the first bit flips, by the rule for the
first differing digit. For an edge of level c+1 or v the second bit
flips for the same reason. At level c the first differing positions
are c in s and −c in t. Compare the next digits of the two differences,
after normalizing by π^c and π^(−c) respectively. The normalized
differences multiply to one. Since (1+i)²=2i, the valuation of 2
is at least two, so O/(π²) has characteristic two. Its units are
1 and 1+π, each its own inverse. The two normalized differences
therefore have the same next digit η modulo π². Because subtraction
in this two-digit ring is addition, η is also the XOR of the next
digits at the two endpoints in either coordinate; all lower
digits agreed and cancelled. Thus the first colour bit changes by η,
and the second by 1+η. One always changes.

The resulting necessary filter is stronger than merely five different
binary valuation levels: if a seven-chromatic embedding has exactly
five at any such place, its middle three cannot be consecutive.
The accompanying Gaussian-integer residue check tests the two-bit
formula on a full exact finite norm model with levels 0,1,2,3,4.
The proof, not that finite check, covers nonconsecutive outside levels
and other residue-size-two places.

### Actual pentagons can have any three prescribed valuation levels

The valuation filter should not be mistaken for a reason to expect
small gaps in real algebraic unit-distance graphs. At a residue-size-two
place, any three distinct integer levels a<c<b occur on an induced
real unit-distance pentagon, with multiplicities two, one, two.
The coordinate field can be taken real of degree at most four,
with a dyadic completion isomorphic to Q_2(i). The claim is about
the marked valuations, not the existence of algebraic pentagons per se.

It suffices to arrange c=0 at first. Work over F=Q(√7), with its
chosen real embedding, and fix the place whose completion is
Q_2(i) (−7 is a square in Q_2). Use the parameter
s=(1+it)/(1−it) for real unit directions. Since this is also a
rational parametrization of the nonzero split coordinates at this
place, weak approximation on t simultaneously chooses unit
directions A and B of local valuations a<0<b and makes their
complex values at the real embedding arbitrarily close to i and −i,
respectively. Set C=−(A+B+1), so 0<|C|<2. We seek two more
directions with sum C and inverse sum `bar(C)`.

Locally put the two unknown directions equal to
−A−1−B²z and −B+B²z. Their sum is C. Adding their reciprocals to
the reciprocals of A,B,1 leaves the local equation
`1 + A⁻¹ − (A+1+B²z)⁻¹ − z/(1−Bz) = 0`.
On the local integer ring it is congruent to 1−z, with unit
derivative. Hensel gives a unit z solving it, and hence one local
root of valuation a and one of valuation b. These distinct roots
solve the quadratic with sum C and product C/`bar(C)`.

Globally write ρ=4/(C`bar(C))−1>0. The two required directions are
C(1±i√ρ)/2, each of real modulus one. The preceding local roots
show that ρ is a square in the local completion, by the quadratic
discriminant identity. Hence adjoining the positive real √ρ to F
does not enlarge the completion for a suitable extended place.
This gives the required simultaneous algebraic and local realization.
For general c multiply all directions by a real unit vector over F
with local s-valuation c, again using the rational parametrization
and weak approximation.

The five vectors sum to zero. No pair is opposite: only a pair of
equal valuations could be opposite, and the two equal-valuation
pair sums before rotation are −1−B²z and B²z, both nonzero.
Thus the successive vertices of their closed walk are distinct
(a zero contiguous sum of three would give a zero complementary
pair). The residue-size-two completion does not contain a primitive
cube root of unity: reduction of such a root would have to be a
root of X²+X+1 in its residue field. Hence it cannot contain a
unit equilateral triangle in split coordinates. Every chord of
the pentagon would make such a triangle, so the pentagon is induced.

This family shows that requiring exact real realizability and an odd
cycle does not by itself constrain the gaps between occupied valuation
levels. It is not a high-chromatic witness; a construction exploiting
extra unit-edge incidence would still be needed.

### A hybrid real/split-local rule would imply the real upper bound

Let F be any number field with a specified real embedding, and let P
be the product of finitely many nonempty selected local planes at
finite places where the norm form is split. The real plane counts
as a separate factor. Suppose a proper six-colouring of F² is
determined locally on a conull subset of the hybrid product
R² × P. Here “determined” means that the algebraic colouring is
constant in some open neighbourhood of the point, intersected with
the diagonal F². This hypothesis holds if the colouring is the
restriction of a rule on the product that is continuous Haar-almost
everywhere. Then the entire real plane admits an ordinary proper
six-colouring.

Indeed, by real and nonarchimedean weak approximation and the rational
circle parametrization, two such determined points of the same colour
cannot form an edge at distance one in the real coordinate and at norm
one in every local coordinate. Approximate the starting vertex and
the simultaneous directions separately; exceptional directions of the
circle chart are approached by parameters, so open neighbourhoods
suffice. This is a statement about determined open sets, not about
arbitrary values at exceptional algebraic points.

If the real plane is not six-colourable, compactness gives a finite
unit-distance graph H with n vertices requiring at least seven
colours. Choose a common real translate of H for which the determined
sections in P at all n vertices are conull. This follows from
Fubini and finitely many translation conditions. Map each point of the
intersection of these sections to its vector of n colours, using at
most M=6^n vectors. If two such points differ by a local unit direction
in every factor and have the same vector, the common vector must give
the same colour to the two endpoints of some edge of H. The
corresponding hybrid edge contradicts determined-set avoidance.

On the other hand there is no finite colouring of a conull subset of
P with this simultaneous unit-edge avoidance. Each selected split
place admits the chopped hyperbola kernels used above, with normalized
Fourier lower bounds arbitrarily close to zero. Choose the product
kernel with spectrum bounded below by −ρ for ρ<1/(M−1), and normalize
Haar measure on a compact open subgroup containing its support.
The vector-colour classes cover this subgroup up to a null set,
and the spectral density inequality gives
`0 ≥ (1+ρ)/M − ρ > 0`, a contradiction.

In particular a hybrid six-colouring of this regularity would be a
genuine upper-bound proof, rather than a way of exploiting only
nonmeasurable discrepancies between algebraic and real coordinates.
This implication neither constructs the hybrid rule nor applies to
a rule continuous only at algebraic inputs. It does not treat arbitrary
anisotropic local factors, whose negative spectral bound need not
approach zero.

### Dense open determination suffices at split places

The preceding hybrid transfer can in fact dispense with Haar
measure and keep only a dense open determined domain. It also
implies that, at any nonempty finite selection of split places,
no proper finite colouring of F² is continuous for the topology
induced by that product of local planes alone. These claims use
arbitrary colourings of finite graphs, not the passage from
comeagre to conull sets.

First, the rational split graph (points of Q², with
Δx Δy=1) has infinite ordinary chromatic number. The relevant
discrete input is [Graham, *On Partitions of Euclidean Space*,
Theorem 1 and its axis-aligned construction](https://mathweb.ucsd.edu/~ronspubs/80_03_partitions.pdf);
compare the real hyperbolic application in
[Kovač, §1.4.2](https://arxiv.org/html/2309.09973).
For any putative m-colouring of the rational graph, let T be the
fixed area guaranteed by Graham for m² colours on the integer
lattice. Colour a lattice point (x,y) by the ordered pair of
original colours of (x,y/(2T)) and (x,−y/(2T)). The hypotenuse
of the resulting monochromatic axis-aligned right triangle of
area T has coordinate differences whose product is ±2T.
Choose the appropriate member of the colour pair to reflect
if necessary. This gives a monochromatic rational edge with
difference product exactly one. Finite graph compactness now
gives rational split graphs of arbitrarily high finite chromatic
number. At every selected split place the linear change of
coordinates x±iy embeds the same rational graph into the local
unit graph; use its simultaneous diagonal copy in the product.

If H is a putative real finite seven-chromatic unit-distance
witness, choose such a finite rational split graph J with
chromatic number bigger than 6 raised to |V(H)|. The finite
set V(H) × V(J), in the hybrid space just described, can be
translated by one common vector so that all of its points lie
in the dense open determined domain: intersect its finitely
many translates of that domain. Simultaneous hybrid edges
remain edges under this translation. Read off the vector of
six colours indexed by V(H) at each vertex of J. Equal vectors
on an edge of J would give a monochromatic simultaneous edge,
because any six-colouring of the vertices of H fails on an edge.
This contradicts the choice of J. Omitting H and using only
J gives the analogous impossibility for a continuous finite
colouring in the all-split nonarchimedean topology alone.

For a proper algebraic colouring continuous on its own
diagonal domain, the open determined union contains that
dense diagonal, so it satisfies the new assumption. Weak
approximation is still used to exclude a same-label edge
between determined open sets; the argument does not turn
arbitrary algebraic colourings into continuous ones. It gives
no such conclusion at nonsplit places and does not furnish a
six-colouring.

### Large residue factors can be removed with a quantitative error

For a hybrid construction whose determined domain is Haar-conull,
one can also include local factors that are not split, provided
their residue sizes tend to infinity in the proposed sequence
of constructions. More precisely, suppose there is a proper
six-colouring of an embedded algebraic plane, determined locally
on a conull subset of the product of its real plane and finitely
many selected finite local planes. Group the local factors into
arbitrary split factors and a nonempty remaining list whose
residue fields have odd size q_v, and put
ρ=max_v 2√q_v/(q_v−1). The split list can be empty.
If there is a sequence of such constructions with ρ→0,
then the real plane is ordinarily six-colourable.

First fix a finite graph H in the product of the real and the
selected split factors, with edges requiring unit displacement
in every one of those coordinates. In the remaining factors
restrict to the product K of the compact O_v² subgroups and use
their simultaneous integral unit direction kernel. In each factor
the preceding local character calculation bounds the *absolute*
value of every nonconstant normalized Fourier multiplier by ρ:
the field and primitive bounds are absolute, and imprimitive
characters descend. The same applies to their product. Denote
its convolution on mean-zero functions on K by T; its operator
norm is at most ρ. Haar on K is normalized; any coset works.

Translate H together in its base product so that each vertex's
K-slice of the determined domain is conull, by Fubini. Let f_i^v
be its six colour indicators on that slice, p_i^v their means and
g_i^v=f_i^v−p_i^v. On each edge vw, simultaneous properness
of determined colours and double weak approximation give
`Σ_i p_i^v p_i^w = −Σ_i <g_i^v,T g_i^w>`.
With normalized Haar, the sum of the six squared norms of g_i^v
is `1−Σ_i (p_i^v)^2 ≤ 5/6`. Cauchy–Schwarz therefore bounds the
probability of a monochromatic edge under independent rounding
at the vertices by `5ρ/6`. In particular for every nonnegative
edge weighting of total one, H has a six-label assignment of
weighted monochromatic defect at most `5ρ/6`. In the absence of
split factors, H can already be any real finite unit-distance
graph.

For arbitrary split factors and a hypothetical finite real
seven-chromatic witness H0, fix one finite rational split graph J
with chromatic number greater than six to the power |V(H0)|.
Embed it simultaneously in each split factor and take H to be
the categorical product of H0 and J. The vector-colour argument
above says this finite H cannot be properly six-coloured. Its
number of edges depends only on H0 and J, not on the local
places chosen or their number. A construction with
`5ρ/6 < 1/|E(H)|` would, however, round to a six-colouring of
H with zero monochromatic edges. This is the desired
contradiction. When there are no split factors use H0 alone.

The absolute, rather than only one-sided, spectral bound is
necessary in the soft edge estimate, because the two mean-zero
functions can differ. This is a sufficient criterion on
hypothetical hybrid constructions, not an existence proof;
it neither covers fixed low residue sizes nor obtains a conull
domain from mere continuity on the algebraic points.

### One fixed family of large residue factors already suffices

The limiting error argument has a stronger zero-defect counterpart:
under the same Haar-conull determination hypothesis, a **single**
hybrid construction with ρ<1/5 implies ordinary six-colourability
of the real plane. In particular, the narrow condition q_v≥103
at every remaining local factor is sufficient, independent of
the size of any hypothetical finite real witness.

Use the same conull fibres over any prescribed finite base graph
H, after translation. At each vertex v select a colour i(v) of
largest mean p_i^v, so p_i^v≥1/6. If an edge vw had the same
selected colour i, write p=p_i^v, q=p_i^w. The two fibre colour
sets have no simultaneous unit edge. The norm bound on T gives
`p q ≤ ρ sqrt(p(1−p) q(1−q))` by testing just their two
centred indicators, rather than the sum over colours.
As p,q≥1/6, this is impossible when ρ<1/5 (and p=1 or q=1
is also impossible). Thus the maximum-mean assignment is already
a proper six-colouring of H, without randomized rounding.

As above, use a finite real witness alone if there are no split
factors, and otherwise its product with a sufficiently high
chromatic rational split graph. This gives the same contradiction
with the fixed hybrid construction. Equivalently, the local
expander property that any two subsets of Haar measure at least
1/6 have a unit edge allows one to project a six-colouring
through those factors by selecting a largest fibre class.
It does not assert that mere dense open determination gives
conull fibres, nor does it treat low residue sizes at which the
expander condition has not been verified.
