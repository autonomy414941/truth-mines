# Near-equal arithmetic light orders: an infinite family of replacement profiles

This extends the arithmetic input to the v4 physical proof candidate
and the subsequent two-resonance proof candidates. It does not
recheck their geometric exclusions, assert that any discarded
depth state is realizable, or prove the all-positive-mass conjecture.

The light orders need not have ratios comparable to (1,6,35).
They may instead be proportional to

    (N, N+1, N+12),  for every N>=2048.

The three fixed masses must still be units, as must every nonempty
subset sum of them, at the chosen finite place. For example the
quarter triple still permits each prime outside {2,3,5}. Equal
arithmetic valuations are not asserted. As N tends to infinity
the ratio of largest to smallest permitted order tends to one.
The real size hypotheses in the physical branch proofs are
unchanged, and rational or algebraic light masses are allowed as
there. The actual arithmetic orders may be integral multiples
or proportional positive rational values in an extending place;
all inequalities scale uniformly.

## 1. Free auxiliary edges are immediately nonresonant

Use the corrected proof's depth graph. Let each selected ordinary
edge have prescribed depth sum 2 gamma+2(d_i+d_j); for auxiliary
0i the sum is -gamma-d_i. An alternating sum around a simple depth
cycle has zero primary order. Since gamma has positive primary
order, the alternating ordinary and auxiliary counts vanish
separately. The free-mass coefficients are

    k_i=2 O_i - epsilon_i,   |k_i|<=11.

Here O_i is ordinary signed incidence count and epsilon_i is the
sign of auxiliary edge 0i in the cycle, zero if absent. For the
new profile a vanishing coefficient sum reads

    N(k_4+k_5+k_6) + k_5 + 12 k_6 = 0.

As |k_5+12 k_6|<=143<N, the sum of the k's must vanish, and
then k_5=-12 k_6 with |k_5|<=11 forces all zero. The epsilon_i
are detected by parity, so no free auxiliary edge belongs to any
simple depth cycle. Every selected edge is on a simple cycle by
the site/depth balances. All eligible auxiliary edges therefore
lie among the first three labels.

## 2. Ordinary cycles: exact site completion

The earlier separation inequality on the largest free order is
indeed not available for this family. At representative N=4096,
and independently with affine depths, the exhaustive screen finds
60 length-six and 12 length-eight depth-compatible ordinary cycles
involving a free label. No other even length (2 through 14) survives
the depth cap certificate. Local site support alone accepts all
72; **joint completion to provide every necessary support is
infeasible for each of them**. It is important that a failed
collective extension is used rather than only local supports.

A simple undirected ordinary cycle is enumerated starting at its
least edge, traversed left-to-right, and with that left depth set
to zero by translating the two columns oppositely. There are only
15 ordinary edges, so the cycle's even length is at most 14. Each
next full vertex depth is determined by the exact edge sum; no
repeated vertex is allowed except return to the initial left depth.
The two max-min closures give lower bounds for the corresponding
coordinate differences, and a prescribed depth cannot lie below
a lower bound. For every ordinary pair impose the upper cap on
the two depths together, respecting strictness even where their
even parts tie. For an auxiliary pair whose two depths have both
been imposed, also impose the lower cap: v(z_i w_i)>=-gamma-d_i,
which follows from the maximum over all weights. For an
*unselected, unprescribed* auxiliary pair this is not used as an
upper cap or as an exact equality.

The completion recursively finds an endpoint of a currently
required edge that has no other selected edge at the same depth
congruent to that endpoint's site. The site balance requires such
an additional edge in any actual solution. Branch exhaustively
over its eligible labels and both endpoints. Add its exact two
depths from the prescribed sum (or reuse its existing depth if
already imposed), together with the strict same-site relation.
Close both matrices and test the caps. If the starting cycle came
from an actual solution, the actual extra edge and site partner
give one of the branches, and the maintained lower bounds are
necessary. Since every accepted branch adds a labelled edge or a
previously missing site support, the recursion terminates (the
support condition is monotone under stronger consistent bounds).
Finding a locally completed graph would not prove realizability;
there are none for the 72 cycles in this run. A cycle using just
fixed ordinary edges still gives the fixed triangle exactly as
before.

## 3. Mixed trees, and why this is a uniform claim in N

Independently the mixed two/three-leaf routines at N=4096 give
(690 candidates,180 matched,24 cells) and (837,168,0). In every
one of the 24 two-leaf survivors the omitted body is fixed by the
two weighted centre conditions to violate its auxiliary cap, as
in the prime-and-centering addendum. This calculation is checked
in both the incremental C++ and Floyd–Warshall Python routines.

For uniformity, a full depth may be represented by primary layer,
coefficient of N and constant part, plus a strictness flag. The
possible constant terms in the ordinary or auxiliary edge sums,
before any encoding by doubling, have absolute value <=26:
the largest fixed offset in an ordinary pair is 1+12, and the
auxiliary offsets are at most 12. In the ordinary-cycle and site
extension algorithm, each new prescribed depth inherits one old
depth and adds or subtracts one such edge sum. Its ancestry has
at most 21 labelled edges (each newly assigned edge had not
yet been assigned). Starting at zero, each prescribed constant
part therefore has magnitude <=21*26=546. Closure merely chooses
one of existing depth bounds by max/min, and same-site constraints
give a strictness flag rather than an additive real increment.
The strongest type of ordinary cap comparison subtracts an edge
sum from two depth bounds, so a potential constant-part magnitude
in a comparison is at most 2*546+26=1118. That is less than N
throughout the stated range. Hence comparisons are governed first
by the primary layer, then by the coefficient of N, then by
the constant part, then strictness. The symbolic Python ordinary
routine uses precisely these tuples, yielding the same counts as
the numerical representative.

For the mixed routines, propagate each tree's refinements
starting at the reference auxiliary leaf. Even though a routine
may compute first from the abstract root and then shift, this is
exactly propagation along the unique path from that leaf. The
ordinary path length is at most six, so the constant-part bound
per depth is 6*26. Shifting a common reference depth by the high
primary layer introduces no extra secondary offset. The comparisons
used in matching, caps, weighted centres, orientations and the
final omitted-body cap use at most two such refinements plus
one edge sum, or the analogous at most two mass terms. These
bounds too stay below 1118 in undoubled form. Uniform stability thus
follows from evaluating a single N=4096 representative, not from
extrapolating sampled outcomes. The fixed-primary numerical
sentinel is used only in that representative.

Specifically, the ordinary C++ replay uses a primary spacing
10^7 in a doubled secondary encoding, and all exact secondary
depths are bounded by 21 times the maximum doubled edge weight,
well below that spacing. The mixed C++ and Python routines use
500000 for the two primary layers: at N=4096 the maximum doubled
edge weight is 32820 and six such terms are <=196920. In a joined
comparison even two of those operands plus the cap term or the
mass refinements are below 500000, so primary-layer ordering in
the numeric replay cannot be affected by secondary terms.
Strict comparisons compare the even parts and reject equality
when appropriate, not a false primary increment.

## 4. Arithmetic consequence and replay

A selected full-depth graph with no fixed triangle must either
contain one of the excluded ordinary cycles, a free auxiliary
edge, a mixed two/three-leaf configuration, or be auxiliary-only
on the fixed labels. The last is still ruled out by the fixed
subset-sum unit condition, irrespective of whether the residue
field is a prime field. Hence the same good-pole lemma holds:
a relevant singular place forces the fixed triangle, permitting
selection of a distinct pole of a big-big distance exactly as
in v4. The same real proof then applies to every previously
covered heavy family, including the harmonic and cube resonant
arcs. This does not require reusing the (1,6,35) finite-auxiliary
sieve or any real hierarchy.

Run the independent files here:

    python verify-almost-level-ordinary.py
    python verify-almost-level-mixed.py

For the ordinary C++ reference:

    c++ -std=c++20 -O2 ordinary-cycles.cpp -o ordinary-cycles
    ./ordinary-cycles 4096 4097 4108 already_excluded_free_aux

The extra argument forbids free auxiliary edges in the site
completion, justified by the short nonresonance equation above.
The existing mixed-centering-cap binary/source from prime-audit
can be replayed with either leaf count and the same orders.


## 5. A smaller explicit three-order example

The profile (132,133,144) also works by exact direct replay,
outside the stated uniform range of the affine chamber proof.
For its nonresonance test an equation
132(k_4+k_5+k_6)+k_5+12k_6=0 with |k_i|<=11 has sum
k_4+k_5+k_6 in {-1,0,1}. Sum zero gives all zero as before.
If the sum is 1, k_5+12k_6=-132 has the sole solution in
the allowed k_5,k_6 box (0,-11), requiring k_4=12, impossible;
sum -1 is symmetric. Both C++ and separate Python ordinary
and mixed checks give the identical rejection counts at this
profile. Replays verify-profile-132-ordinary.py and
verify-profile-132-mixed.py and their logs are in this
directory. Neither this example nor the uniform near-level family
depends on proving validity at every intermediate N.
