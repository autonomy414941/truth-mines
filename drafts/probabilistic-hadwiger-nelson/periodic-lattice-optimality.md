# Periodic defect, attainment and escape of the period lattice

The defect below is the fraction of monochromatic needles, as in
[Bourgeat, Heinrich, Melotti and Robert, arXiv:1501.02441](https://arxiv.org/abs/1501.02441).
The recent
[O'Neill--Kirkby--Astra--Fable construction](https://charlesponeill.com/maths-releases/hadwiger-nelson/)
makes this defect very small with six colours. We ask what can
be gained by optimizing all periodic colourings rather than
prescribing wave profiles. The conclusions hold for any fixed
finite number of colours \(k\).

Let \(\Lambda\) be a full-rank lattice in the Euclidean plane
and \(T_\Lambda=\mathbb R^2/\Lambda\) with normalized Haar
measure. Put \(Kf=f*\sigma\), where \(\sigma\) is normalized
unit-circle measure pushed to the torus. For nonnegative
functions \(f_1,\ldots,f_k\) summing to one, use energy
\[
 {\mathcal E}_\Lambda(f)=\sum_{i=1}^k\langle f_i,Kf_i\rangle .
\]
The ordinary measurable partitions are the indicator-valued
special case. All assertions here concern Lebesgue-measurable
functions (with the completed measure).

## A minimizing partition on fixed loopless lattices

The relaxed minimum is attained. In fact the feasible set is
weakly compact in the product \(L^2\) space, and \(K\) is a
compact operator: at the dual-lattice frequency \(\xi\) its
multiplier is \(J_0(2\pi|\xi|)\), tending to zero at infinity.
The quadratic energy is therefore weakly continuous.

If \(\Lambda\) contains no vector of length one, a minimizer can
be chosen as an ordinary partition. To show this, let \(f\) be
a relaxed minimizer, and let \(S\) be the intersection of the
positive supports of any two distinct colours \(i,j\).
On sets where both \(f_i,f_j\ge1/n\), a small bounded
perturbation in either sign transferring mass from \(j\) to
\(i\) is feasible. The first variation vanishes, so
\(Kf_i=Kf_j\) almost everywhere on \(S\).

If \(S\) contained a positive edge-measure set of internal
unit pairs, then some subset where both weights are at least
\(1/n\) would already have positive internal edge measure.
A sufficiently small torus ball has no internal unit pairs:
the distance from the unit circle to the discrete lattice is
strictly positive. Cover the torus by finitely many such small
balls. We can select two of their pieces \(A,B\) inside the
\(1/n\) subset with positive cross-edge measure. The pieces
can be made disjoint, for instance by taking a partition
subordinate to the cover. The function
\(h=\mathbf 1_A-\mathbf 1_B\) then has
\(\langle h,Kh\rangle=-2\langle\mathbf1_A,K\mathbf1_B\rangle<0\).
Transfer a small multiple of \(h\) between the two colours.
The linear term is zero and the quadratic term is strictly
negative, contradiction. Thus \(S\) has zero internal edge
measure. We can transfer *all* of \(f_j\) on \(S\) to \(f_i\):
both the linear variation and the entire quadratic variation
are zero. This eliminates the overlap of those two colours
and does not enlarge any positive support. Repeating for the
finitely many colour pairs yields an indicator partition
at the same minimum.

The relaxed minimum also depends continuously on the basis
matrix \(M\in\mathrm{GL}_2(\mathbb R)\) of the lattice.
Pull back all functions to a fixed coordinate torus; the
multiplier at \(m\in\mathbb Z^2\) becomes
\(J_0(2\pi|M^{-T}m|)\). On a compact neighbourhood of
\(M\) the tails go uniformly to zero. The finitely many
remaining multipliers are continuous, so the operators
converge in norm. Since \(\sum_i\|f_i\|_2^2\le1\),
the energy changes uniformly on the feasible set and so
does its minimum.

## A short-period obstruction for all shapes

For any nonzero period vector \(v\in\Lambda\) of length \(s\),
\[
 {\mathcal E}_\Lambda(f)\ \ge\
 \frac{1}{\pi k}-C\sqrt{s},
\]
where \(C\) is an absolute constant. Indeed, project onto
the frequencies with \(\xi\cdot v=0\). Every other
frequency satisfies \(|\xi|\ge1/s\), because
\(\xi\cdot v\in\mathbb Z\). The standard Bessel bound
\(|J_0(t)|\le C_0t^{-1/2}\) bounds the loss from those
other frequencies by \(C\sqrt s\sum_i\|f_i\|_2^2\).
This holds equally for indicator partitions and relaxed weights.

The projected weights \(g_i\) are functions of the transverse
coordinate \(y\), periodic with its quotient period, nonnegative,
and still sum to one. The projection of \(\sigma\) onto
that coordinate has density \(1/(\pi\sqrt{1-t^2})\)
on \((-1,1)\). Using nonnegativity and
\(1/(\pi\sqrt{1-t^2})\ge(1-|t|)_+/\pi\), their energy
is bounded below by
\[
 \frac{1}{\pi}\int \sum_{i=1}^k
       \left(\int_0^1 g_i(y+t)\,dt\right)^2\,dy
 \ \ge\ \frac{1}{\pi k}.
\]
The outer integral is normalized over the transverse period.
The equality between the triangular kernel quadratic form
and the window expression follows by expanding the square
and translating \(y\); the last step is Cauchy--Schwarz.

**Consequence.** If periodic \(k\)-colourings with bounded
lattice covolumes have defect tending to zero, there is an
exact periodic Lebesgue-measurable proper \(k\)-colouring.
In particular, if no exact periodic six-colouring exists,
then any defect-zero approximation sequence must have its
period-lattice covolume tending to infinity; making an
arbitrarily narrow periodic direction cannot rescue the
search.

To see this, the short-period bound keeps the shortest
vectors \(v\) bounded away from zero. Choose each \(v\)
as a primitive basis vector, rotate it horizontally, and
complete it with a second basis vector \(w\) whose
parallel coordinate has modulus at most \(|v|/2\).
Its perpendicular magnitude is the covolume divided by
\(|v|\). Since \(|w|\ge|v|\) by shortestness, that
perpendicular magnitude is at least
\(\sqrt3\,|v|/2\). Bounded covolume now bounds both
basis vectors and keeps the determinant from zero.
Pass to a nonsingular limiting basis. Continuity gives
relaxed minimum zero on the limiting torus.

More explicitly, a zero minimum rules out unit vectors
in the lattice: for each colour
\(\langle f_i,f_i(\cdot+u)\rangle\) is nonnegative and
continuous in \(u\) by \(L^2\) translation continuity.
Zero angular average implies zero at every unit \(u\).
At a unit lattice vector the sum of the correlations
would instead be at least \(1/k\). Thus the loopless
attainment result supplies a zero-energy partition on
the limiting torus. The density-one points of each
colour form a proper partial colouring, since two
density points at unit separation would give positive
overlap under common small translations. The partial
colouring is conull. To extend it preserving
periodicity, work on the torus and take any finite set
of vertex constraints, some requiring preassigned
density-point labels. A common sufficiently small
translation of its vertices into the conull domain
can preserve the finitely many preassigned labels by
density one; it then provides a finite proper
assignment. Compactness of the product of finite
label sets supplies an extension to every torus
vertex. Since it modifies only a null set of the
partition, this extension is Lebesgue measurable,
and pulling it back gives the exact periodic
colouring of the plane.

These conclusions neither assert that periodic six
exists nor decide the general plane question.
They distinguish arbitrary periodic shapes in
bounded cells from searches in growing period
domains; the original wave geometry is not used.

## Dyadic vertical sampling misses the wave-torus obstruction

Consider the exact period lattice of the complete wave,
\[
 \Lambda=\mathbb Z(L,3/4)+\mathbb Z(0,3/2),\qquad
 L=923677693607/500000000000.
\]
To rule out an arbitrary six-colouring on this torus, one can
look for a finite non-six-colourable subgraph with exact unit
edges modulo the lattice. The following shows a limitation
on that search, not a colouring of the entire torus.

**Proposition.** The induced unit-distance graph on the
image of \(\mathbb R\times\mathbb Z[1/2]\) in this torus
is three-colourable. The same holds for any common translate
of these vertical coordinates. In particular no finite test
graph confined to dyadic heights, even with unrestricted
horizontal coordinates and arbitrarily fine dyadic
resolution, proves a higher torus chromatic number.

Write \(D=\mathbb Z[1/2]\), and let \(V\) be the additive
subgroup of \(\mathbb R\) generated by \(\mathbb Q\) and
\(D\sqrt d\) for all square-free integers \(d>1\).
An actual unit displacement \((u,s)\) with \(s\in D\)
has \(u\in V\): it is zero, rational, or of the form
\(a\sqrt d\) with \(a\in D\). Hence work on each
horizontal coset of \(V\) separately, choosing a
representative. Relative to this representative write
\(x=x_0+\sum_{d>1} a_d\sqrt d\), with \(x_0\in\mathbb Q\),
\(a_d\in D\), and finitely many nonzero terms.
Uniqueness follows from the linear independence of distinct
square-free radicals together with 1 (for example by the
characters of the multiquadratic field obtained by adjoining
the finitely many prime square roots involved).

Choose a proper ternary colouring \(h\) on
\(\mathbb Q/L\mathbb Z\) for the shifts \(+1,-1\).
This graph is a disjoint union of cycles, each of order
the numerator of \(L\) in lowest terms, and that numerator
exceeds one. Give \((x,y)\) the colour
\[
 h(x_0\bmod L) + (y\bmod 3)
       + \sum_{\substack{d>1\\d\equiv1\pmod3}} (a_d\bmod 3)
             \quad\text{in }\mathbb F_3.
\]
Here reduction of a dyadic rational is well defined in
\(\mathbb F_3\), and the vertical lattice shifts \(3/4,3/2\)
reduce to zero. Thus the colouring respects the quotient.

To check an edge, lift its displacement to a Euclidean
unit vector \((u,s)\). Both vertical coordinates and the
lattice periods in the vertical direction are dyadic.
For irrational \(u=a\sqrt d\), the sole changed horizontal
coefficient is \(a_d\), so the rational colour is unchanged.
The identity \(s^2+d a^2=1\) reduces modulo three. If
\(d\equiv1\), exactly one of \(s,a\) is nonzero and their
sum is nonzero. Otherwise \(s\) is nonzero, since neither
0 nor 2 times a square can equal 1. If \(u\) is rational,
the Euclidean unit direction is axial: after clearing a
power-of-two denominator the two integer squares summing
to an even power of two are both divisible by four,
so repeated division leaves an axis vector. Vertical
axis edges change the \(y\) term, and horizontal axis
edges change \(h\). This proves properness.

This colouring mixes the three vertical residue classes
rather than assigning separate colour pairs to them.
Such separate pairs really would fail already at
resolution \(1/16\): five steps of
\((\sqrt7/4,3/4)\) followed by four steps of
\((-5\sqrt7/16,9/16)\) form a nine-edge cycle modulo
\(\Lambda\), since their sum is \((0,6)\). The intermediate
horizontal coefficients of \(\sqrt7\) are distinct, so
the cycle has nine vertices. Its vertical coordinates
all have the same residue modulo three as dyadic
rationals. Thus it defeats a fixed two-colour-pair
assignment on that residue class, but not the
unrestricted three-colouring above. The latter is only
a graph colouring on a dense measure-zero sampling
set; no extension to the entire torus is inferred.

## A spectral obstacle on the entire wave torus

**Proposition.** The unit-distance graph on the full wave torus
above has a vector \(5\)-colouring: its vertices can be assigned
unit vectors such that the inner product at every edge is at most
\(-1/4\). Consequently no translation-invariant nonnegative
weighting of the unit edges can yield a Hoffman chromatic lower
bound greater than five on this torus. This does not imply an
ordinary five-colouring or decide ordinary six-colourability.

Let \(P=2p\). Use the following frequencies and positive weights:
\[
 \begin{array}{c|rrrrrrrr}
 (P,n)&(1,1)&(5,1)&(4,2)&(6,0)&(9,1)&(2,0)&(10,0)&(2,4)\\
 w   &477&150&90&86&53&51&15&8 .
 \end{array}
\]
For each frequency, its reflections
\((\pm p/L,\pm 2n/3)\) are in the dual lattice:
\(p+n/2\) is integral, and the parity condition survives
each reflection. (The signs may give duplicates, which cause
no problem.) Let \(F\) denote the normalized weighted
average of their cosines, so
\[
 F(x,y)=\frac1{930}\sum_{(P,n)}
   w \cos(\pi P x/L)\cos(4\pi n y/3).
\]
Expanding each cosine of a difference as the inner product
of a sine-cosine pair gives a real finite-dimensional
unit-vector embedding of the torus with inner products
\(F(z-z')\), by assigning each reflected Fourier character
its normalized weight. In particular it suffices to show
\(F(\cos\theta,\sin\theta)\le-1/4\).

The integer verifier checks 8,193 angles in the first
quadrant, exactly parameterized by
\(\tan(\theta/2)=j/8192\), \(0\le j\le8192\).
Both sine and cosine of these angles are rational.
Each argument to a cosine in \(F\) is then \(\pi\) times
a rational number, and we reduce that number modulo two
and reflect to \([0,1]\). For the reduced argument, use
the alternating Taylor series with exact term rounding
to \(10^{-18}\) at \(355/113\) in place of \(\pi\).
The substitution error in each cosine is less than
\(10^{-6}\), using for instance
\(3.1415926<\pi<3.1415927\) and the derivative bound one.
The integer comparisons certify \(F\le-252/1000\) at
every grid point, including the propagated sine-cosine
product errors. The angular derivative of \(F\) is bounded
in magnitude by
\[
 \frac1{930}\sum w(\pi P/L+4\pi n/3)<10
\]
(using \(L>9/5\), \(\pi<22/7\)). The half-angle map is
2-Lipschitz, so every first-quadrant angle is within
\(1/8192\) of an inspected angle. Thus the bound for the
whole quadrant is at most \(-252/1000+10/8192<-1/4\);
the other quadrants follow by reflection. Run the check
as follows:
\`\`\`sh
node drafts/probabilistic-hadwiger-nelson/verify-wave-torus-vector5.cjs
\`\`\`

For the asserted Hoffman obstruction, integrate \(F\)
against any probability weighting of unit directions.
Its average is at most \(-1/4\), so among the finitely many
nonzero reflected Fourier frequencies some corresponding
cosine eigenvalue is at most \(-1/4\). Here one may
symmetrize the direction weighting under inversion,
as for the undirected adjacency operator. The constant
eigenvalue is 1, so \(1-1/m\) for bottom eigenvalue \(m\)
is at most 5. The same vector colouring restricts to
every finite subgraph of the torus. This rules out only
the indicated two-point certificates; for example,
higher-order clique and colour-consistency constraints
could still force more than six ordinary colours.

## A fractional-colouring obstacle on the same torus

**Proposition.** Every finite subgraph of the full wave
torus above has fractional chromatic number strictly less
than \(47/8\). In particular no weight-based independent
set upper bound on that torus can force more than six
ordinary colours.

Let
\[
 A=\{(x,y):x^2+y^2<(62/125)^2,\ |y|<1/4\}.
\]
The image of \(A\) in the wave torus is independent.
Within \(A\), all pairwise distances are less than
\(124/125<1\). For a nonzero lattice vector
\((mL,3m/4+3n/2)\), if \(m=0\) then the vertical
separation between two points of distinct translated
tiles is strictly greater than one, since the strip
height is \(1/2\) and the vertical period is \(3/2\).
If \(|m|\ge2\), the horizontal separation alone is
greater than one. For \(|m|=1\) the lattice-vector
norm is at least \(\sqrt{L^2+(3/4)^2}\), which is
strictly greater than \(1+124/125=249/125\):
one can replace \(L\) by the rational lower bound
\(1847/1000\) and square both sides. Subtracting
the diameter bound \(124/125\) still leaves
distance greater than one. In particular the
projection is injective on \(A\).

For the area lower bound, at each of the sixteen
levels \(j/64\), \(1\le j\le16\), use the following
lower bounds on the disk half-widths, in units of
\(10^{-5}\):
\[
 49575,\ 49501,\ 49378,\ 49204,\ 48980,\ 48705,\
 48379,\ 47999,\ 47564,\ 47074,\ 46526,\ 45919,\
 45249,\ 44515,\ 43713,\ 42838 .
\]
To check each entry \(a_j\), square and verify
\((a_j/10^5)^2+(j/64)^2<(62/125)^2\).
Monotonicity of the slices bounds the area from
below by \(755119/1600000\), the corresponding
right-endpoint Riemann sum for the four quadrants.
The torus covolume \(3L/2\) is less than \(2.772\).
The ratio of this upper covolume to the lower area
bound is less than \(47/8\), by rational arithmetic.

For a finite subgraph, choose a uniform torus
translation of \(A\) and intersect it with the
vertex set. The result is independent, and each
vertex belongs to it with probability \(|A|/|T_\Lambda|\).
Assign to each independent set its probability
divided by this common coverage probability.
This is a fractional colouring of total weight
\(|T_\Lambda|/|A|<47/8\). Equivalently, for any
nonnegative vertex weights some translated set
contains at least this area fraction of their
total weight. This is stronger than just an
obstruction to the unweighted independence ratio.
It still provides no integer six-colouring: the
random translates need not yield six independent
sets covering the torus at once.

## Six narrow centrally symmetric pieces do not cover

Six translates of the closed clipped disk
\[
 D=\{(x,y):x^2+y^2\le1/4,\quad |y|\le1/4\}
\]
cannot cover the wave torus, even almost everywhere. In particular
six possibly different centrally symmetric plane pieces of
diameter at most \(1\) and vertical extent at most \(1/2\)
cannot cover it by their torus images: for centre \(z\),
the points \(p\) and \(2z-p\) show that every \(p\) is
within \(1/2\) of \(z\), and also within vertical distance
\(1/4\) of \(z\). This includes the smaller independent
tile from the fractional-colouring argument above.
The enlarged clipped disk need not itself be independent;
the conclusion is solely a cover obstruction.

Work in the rectangular double cover with periods \(2L\)
horizontally and \(3/2\) vertically. The proposed six tiles
lift to twelve, with the centre multiset invariant under
\((x,y)\mapsto(x+L,y+3/4)\). Put \(r=1/2\).
At a generic height, the active tiles are those with
vertical centre distance less than \(1/4\). Each active
tile gives a horizontal interval of length at most \(2r\).
Since \(3(2r)<2L\), every almost-everywhere covered
horizontal circle needs at least four active tiles. The
mean active count is \(12(1/2)/(3/2)=4\), so the count
is exactly four at almost every height.

The count is constant on each height interval between
events. At an event, the entering and leaving centres
must cancel in number. Consequently the vertical centre
multiset modulo \(3/2\) is invariant under adding \(1/2\)
(compare the multisets of entry and exit heights).
It is also invariant under adding \(3/4\) by the
double-cover symmetry, hence under adding \(1/4\).
It follows that the twelve centres form two orbits under
this last shift, possibly the same orbit counted twice.
Each event replaces one centre for each orbit that has
an event there, at most two in total. Within each orbit,
a replacement advances the centre's vertical coordinate
by \(1/2\).

We next track the cyclic order of centres on the horizontal
circle of length \(2L\). At any generic height, every gap
between adjacent centres is at most \(2r\), since otherwise
the midpoint cannot be covered by any interval of radius
at most \(r\). Therefore every gap is at least
\(2L-6r>694/1000\). In particular the centres are distinct.
At a height event, two persistent centres that are adjacent
remain adjacent: inserting another centre in their gap
would require length greater than \(2(694/1000)\), but
their gap is at most \(2r\). Applying the same observation
in reverse rules out a new adjacency of two persistent
centres. Thus adjacency of two tiles, once established,
holds on their entire simultaneous active-height interval.

Nonadjacent active intervals cannot reach into the gap of
an adjacent pair: each of their centres is outside the
gap and at distance greater than \(r\) from its endpoints.
Hence an adjacent pair itself must cover its gap.
If their vertical centres differ in absolute value by
\(d\le1/2\) in the simultaneous-height lifts, take a
limit through covered heights to one endpoint of their
common active interval. One tile is at its vertical
boundary; the other is at vertical distance \(|d-1/4|\)
from its centre. The horizontal gap is therefore at most
\[
 G(d)=\sqrt{r^2-1/16}+\sqrt{r^2-(d-1/4)^2}.
\]
In particular all gaps are less than \(934/1000\), since
\(G(d)\le G(1/4)=1/2+\sqrt3/4<934/1000\).
Their sum improves the lower bound for each to
\(2L-3(934/1000)>892/1000\). Same-level centres
cannot be adjacent because \(G(0)=\sqrt3/2<892/1000\).

We can consequently label four horizontal slots and
follow them through the height events. A single
replacement must fill the gap between the two neighbours
of the removed tile: neither of the other two gaps can
be subdivided. In a double replacement the two departing
tiles have the same vertical centre and cannot be
adjacent, by the preceding bound for \(d=0\). Thus
there is one replacement in each gap between the two
persistent centres; otherwise a gap of length at least
\(2(892/1000)\) between them would remain uncovered.
In either case the departing and entering centres of a
slot have a common persistent neighbour. Both distances
to that neighbour along their slot gap lie between
\(892/1000\) and \(934/1000\), so a slot moves horizontally
by at most \(42/1000\) at a replacement.

Choose a height \(y\) away from all events. Between \(y\)
and \(y+3/4\) there are six replacements counting
multiplicity, because each of the two orbits has
events spaced \(1/4\) apart. Thus each slot moves
by at most \(252/1000\). The double-cover symmetry
maps each centre at \(y\) to its horizontal translate
by \(L\) at \(y+3/4\). At \(y\) the sum of any two
consecutive gaps differs from \(L\) by less than
\(21/1000\), since those gaps and the other two
are all bounded above by \(934/1000\).
It follows that the symmetry maps each slot to
its opposite slot: that slot's end position is
within \(273/1000\) of the horizontal translate,
whereas possible distinct positions are separated
by more than \(892/1000\).

If the two vertical phase orbits are distinct, each
replacement preserves the orbit of its slot. The
symmetry adding \(3/4\) in height also preserves
the orbit, so opposite slots belong to the same
orbit. All four horizontal adjacencies therefore
join the two different orbits. At a generic height
the vertical centres in one orbit are a pair at
spacing \(1/4\); the two in the other orbit are
shifted by a nonzero phase \(t\in(0,1/4)\), with
the choice of lifts made to keep all four active.
Among the four cross-pairs, the values of
\(|d-1/4|\) are \(t\) and \(1/4-t\), each twice.
The four upper bounds for the horizontal gaps sum to at most
\[
 4\sqrt3/4+2\sqrt{1/4-t^2}
 +2\sqrt{1/4-(1/4-t)^2}
 \le \sqrt3+\sqrt{15}/2 < 2L .
\]
The first inequality follows from concavity of the semicircle
profile on \([0,1/4]\); for the last, use
\(\sqrt3<1.733\), \(\sqrt{15}/2<1.937\), and \(2L>3.694\).
This contradicts that the gaps sum to \(2L\).

If the orbits coincide, at each generic height
the four active centres lie on two vertical levels
separated by \(1/4\), with two centres at each
level. Same-level centres cannot be adjacent,
so opposite slots have the same level modulo \(1/2\).
Each replacement preserves that coordinate modulo
\(1/2\), but the symmetry shifts it by \(3/4\),
changing it modulo \(1/2\). This contradicts its
mapping of a slot to the opposite slot. Thus
neither orbit case admits the claimed cover.

Finally, the area of the union of six translates of \(D\)
is a continuous function on the compact space of
six torus centres: translation is continuous
in \(L^1\) for the tile indicator, and the
change in the union is bounded by the sum of
the changes in the individual indicators.
Since it never equals the full area, its maximum
has a strictly positive uncovered fraction.

## Exact threshold eight for height-only, wall-anchored palettes

This is a restriction of the two-palette wave architecture,
not a chromatic lower bound for the full wave torus.
Fix periods \((L,3/4)\) and \((0,3/2)\). In the column
\(0\le x<L\), let an arbitrary seam \(0<w(y)<L\) divide
each horizontal slice into two nonempty intervals. Each
side has one colour throughout its entire interval at
any height; the labels can be chosen without prescribed palettes. The vertical colour maps
are arbitrary with period \(3/2\); no band, continuity,
or measurability hypothesis is imposed. Other columns are
lattice translates. Exactly eight colours are necessary
and sufficient in this model. The O'Neill--Kirkby--Astra--Fable
construction discussed above uses approximate avoidance;
this exact threshold does not assert optimality for any
class of approximate colourings.

The two horizontal widths are each at most one, so both are
at least \(L-1\). The palettes of the two sides must then be
disjoint. Indeed, two heights with the same colour on opposite
sides can be lifted with vertical gap at most \(3/4\). The
required horizontal gap is in \([\sqrt7/4,1]\), and is
attained by interior points: the signed horizontal gaps run
from \(w(y_R)-w(y_L)\le2-L<\sqrt7/4\) up to \(L>1\).
If two heights of one colour on one side
had shorter circular distance \(\delta\in[1/2,3/4]\), their
vertical lifts with separation \(3/2-\delta\) would require
a horizontal displacement of at most \(\sqrt7/4<L-1\) to
form a unit pair. Both intervals on that side run from a
fixed outer wall and have sufficient width, so this pair
would exist. Thus each colour's height set has pairwise
circular distances less than \(1/2\). It lies in a closed
arc of length at most \(1/2\): choose a point of the set
as the origin and lift other points to \((-1/2,1/2)\).
Distances between two such lifts cannot be at least
\(1/2\), since their ordinary difference is less than
one and the complementary circular distance would then
also be greater than \(1/2\). Take the interval between
the infimum and supremum of the lifts. Its endpoints
belong to the closure of the height set.

Consequently each side needs at least three colours.
If there are at most seven, one side has exactly three.
Call it the left side; reflection in the horizontal
coordinate preserves the period lattice. Its three arcs
must cover the height circle of length \(3/2\), and so are
three bands of height exactly \(1/2\), with distinct
colours throughout their interiors. The right side has
at most four arcs.

For the actual colour at height \(y\) on either side,
let \(M(y)\) be its maximum distance to the ends of its
own colour arc in a lift containing \(y\), and put
\[
 d(y)=3/4-M(y),\qquad S(y)=\sqrt{1-d(y)^2}.
\]
The infimum vertical gap to a copy of that colour in an
adjacent column is \(d(y)\): the shifts \(\pm3/4\) are
available and the arc ends are approached by actual
heights of that colour. Hence properness forces
\[
 S_R(y)\le w(y)\le L-S_L(y).
\]
For example, if the left bound on the allowed width
\(L-S_L(y)\) is violated, choose a height of matching
colour in an adjacent column with vertical displacement
close enough to \(d_L(y)\). A point arbitrarily close to
the other column's left wall and a point in the interior
of the height-\(y\) left interval then realize distance
one. Use the shift to the left instead if the farther
arc end lies on the other side of \(y\); the right-side
argument reverses the horizontal coordinate.

Within a single column the analogous bound, taking the
other point near the far arc end and near the same outer
wall, is
\[
 w(y)\le\sqrt{1-M_L(y)^2},\qquad
 L-w(y)\le\sqrt{1-M_R(y)^2}.
\]
Combining the pair of bounds gives \(M_L(y)+M_R(y)\le3/4\).

At each of the three left boundaries \(a_i\), choose a
right colour appearing arbitrarily close to it and call
its closed arc the host. Along heights of this colour
tending to \(a_i\), \(M_L\to1/2\), so the host has both
ends within \(1/4\) of \(a_i\). No arc can host two
left boundaries. The host arcs are therefore confined to
the three respective cells
\([a_i-1/4,a_i+1/4]\), with consecutive cells meeting
at their common midpoints between left boundaries.
There is at most one other right arc \(J\), of length
at most \(1/2\). A positive gap between hosts has the
intervening midpoint in its closure; the gap must be
covered by \(J\), which is closed. There cannot be
three positive gaps.

In each possible case some full host, of length \(1/2\),
has a point \(y=a_i\pm1/8\) outside \(J\). If there is
no positive gap, all hosts are full and an arc of length
\(1/2\) cannot cover all six test points. If just one gap
is positive, the host not adjacent to it is full, and its
two test points are each at circular distance \(5/8\)
from the midpoint of the gap in \(J\). If there are two
positive gaps, \(J\) must be exactly the arc of length
\(1/2\) joining their midpoints. The hosts outside this
arc must extend to both ends of their cells: one end of
each meets \(J\), and their other ends meet at the midpoint
of the third gap. Either of their test points works.
In all cases the selected point has the host's right
colour (the other hosts are confined to their own cells),
and there \(M_L=M_R=3/8\). Thus
\(S_L+S_R=2\sqrt{1-(3/8)^2}=\sqrt{55}/4>L\),
contradicting the necessary seam bounds.

For sufficiency take four bands of height \(H=3/8\)
on each side, with their two phase origins separated by
\(3/16\). Put \(q=\sqrt{1-H^2}\). Then \(S_L,S_R\le q\)
and \(d_L+d_R=15/16\). Concavity gives
\[
 S_L(y)+S_R(y)\le 2\sqrt{1-(15/32)^2}<L<2q.
\]
Set \(w(y)=\max(L-q,S_R(y))\). It follows that \(w\le q\), \(L-w\le q\),
and both seam bounds hold. The strict comparisons follow by rational squaring.

Assign each band its lower vertical edge but not its upper
one, and use \(x<w(y)\) on the left and \(x\ge w(y)\)
on the right in \(0\le x<L\). Two points of the same
piece have horizontal separation at most \(q\) and
vertical separation strictly less than \(H\), so their
distance is less than one. Pieces of the same label
in the same column but different periods have vertical
gap at least \(3/2-H>1\). In adjacent columns the seam
bounds give horizontal gaps at least the corresponding
\(S(y)\) for the inner endpoint and vertical gaps at
least its \(d(y)\). For left pieces the right edge of
the leftward piece is excluded; for right pieces the
outer right wall of the leftward piece is excluded.
Consequently the horizontal inequality is strict in
either case, and their distance is greater than one.
Across two or more columns the horizontal gap alone
is at least \(L>1\). This verifies the proper colouring
with all boundary points assigned.

### A strictly positive average defect, uniform over all seven-label maps

For measurable colourings in this height-only architecture, not
only is exact avoidance impossible with seven labels: the
infimum of the mean monochromatic unit-edge probability is
strictly positive. The conclusion allows degenerate intervals,
arbitrarily fine oscillations in the vertical label map, and
seams with no continuity or variation bound. It is qualitative:
it does not give an explicit numerical lower bound, or treat
several horizontal cuts.

First, the preceding lower bound works unchanged for a
measurable zero-defect member of the architecture, as follows.
The integrated monochromatic probability is a continuous
function of the displacement direction (translations act
strongly continuously on \(L^2\) of the torus), hence zero
at every fixed direction. Taking the horizontal direction
gives both interval widths at most one almost everywhere,
so both are nondegenerate almost everywhere. Discard null
heights where either the seam lacks approximate continuity
or the two label functions lack their density representatives.

An interior matching-colour unit pair at two remaining
heights with vertical difference strictly between \(-1\)
and \(1\) is impossible. In fact there are sets of positive
measure of heights near each one where the labels agree
with their values there and the seam differs arbitrarily
little. Take two small horizontal intervals inside the
matching-colour segments around the alleged pair. They
remain inside at all those heights; for every sufficiently
nearby pair of heights the required signed horizontal
displacement varies continuously and gives positive overlap.
The change from a pair of heights \((y,y')\) to source
height and direction uses \(y'-y=\sin\theta\) and has
nonzero Jacobian here. This gives positive average defect,
a contradiction. The use of the longer circular vertical
difference at shorter distance \(1/2\) is handled by taking
nearby heights of the same labels with shorter distance
strictly above \(1/2\); the density property gives these.
Every other contradiction in the lower bound uses strict
horizontal slack with \(|y'-y|<1\). In the host argument
take closures of height sets after the deletion, and in
using the final test point one can instead take a nearby
remaining height, since the final inequality is strict
and the point is in the interior of its host arc off all
other arcs. Closed arcs covering almost every height cover
the height circle. Thus the argument needs no assertions at
the null heights.

Now suppose a sequence of seven-label layouts has defect
tending to zero. At each height its parameter is
\((w,\ell,r)\) in the compact space
\([0,L]\times\{1,\ldots,7\}^2\), the seam and two labels.
The joint laws of height and parameter have a weakly
convergent subsequence with the same uniform height
marginal. Disintegrate the limit into laws \(\nu_y\) on
the parameter space, defined for almost every height.
The weak \(L^2\) limits \(f_i\) of the seven colour
indicators are exactly the colour probabilities from
\(\nu_y\) at each \((x,y)\): when testing against a
continuous function of position, integrating in \(x\)
gives a continuous function of seam and height.
Circle convolution is compact on \(L^2\) of this
fixed torus (its Bessel multipliers tend to zero).
Thus the relaxed defect of \((f_i)\) is zero.

For almost every height choose measurably a parameter in
the support of \(\nu_y\). For example choose the first
label pair of positive conditional probability in a fixed
order, then the smallest seam in the support of its
conditional seam law. At any \(x\) strictly on either side
of that seam the chosen label has positive probability
under \(\nu_y\), by the definition of support. The
resulting indicator layout therefore uses only the positive
supports of the \(f_i\), apart from a null set. Products
\(f_i(x)f_i(x+u)\) are nonnegative and have zero integral
over points and unit directions; the indicator layout has
zero defect as well. It has the required architecture,
contradicting the measurable zero-defect obstruction just
proved. This establishes the uniform positive lower bound.

An [explicit lower bound of \(10^{-20}\)](wave-one-cut-quantitative.md)
for this model is also available, with a finite set-cover verifier.

The [wide-wall obstruction](wave-wide-walls.md) also permits an
arbitrary central strip (with no bound on horizontal cuts) and
still rules out seven colours under the fixed wall-width hypothesis.

For unrestricted measurable colour regions, the separate
[near-unit-period certificate](near-unit-period.md) gives a shape-uniform
explicit positive defect whenever some period is sufficiently close to unit.
