# The real eleven-slot region with residual unit edges, and unit-free extremes

All terminology is as in the README. A residual unit edge is an edge
carrying weight one in y, in addition to the prescribed matching.
This note gives a complete classification of the extreme points with
at least one such edge, and direct certificates at additional unit-free extreme points. The
remaining thirteen- and fourteen-edge enumeration is not complete.

## Canonical unit-chain faces

In any locally feasible point, consider the union of the prescribed
matching and all residual unit edges. Every internal slot is incident
to one prescribed edge and at most one residual unit, and every port
to at most one residual unit. Its nontrivial components are therefore
alternating chains and cycles. A cycle component would have no port
and zero outgoing capacity; a chain with two port endpoints likewise
has zero outgoing capacity but separates those ports from the third.
Neither is feasible.

An internal-to-internal chain starts and ends with prescribed edges,
and an internal-to-port chain ends with a residual unit at the port.
Replace the first kind of chain by a single prescribed unit edge on
its two survivor slots, and replace the second kind by the relocated
port at its surviving internal endpoint. An untouched port remains
a port. The only residual coordinates not already fixed as zero or
one are between survivors. There is no positive residual edge between
the two survivors of a collapsed prescribed chain: the cut on all
vertices of the chain has no ports and its capacity is exactly
2 minus twice that residual entry. This also permits the collapse of
all chains simultaneously without introducing parallel prescribed and
residual edges.

For a fixed saturated residual pattern, this is an affine
correspondence of its face with the smaller region. Cuts of the
smaller block lift by aligning deleted chain cities with their two
survivor sides (a split chain crosses one unit edge); port separation
is unchanged. Conversely, unit subdivision preserves the local
threshold: cuts separating old vertices pick up at least the old
capacity, and cuts separating only new cities cross at least two
unit segments. Port relocation in reverse adds a unit stub and
moves its port to the end. A cut whose port category changes crosses
that stub and can increase its threshold by at most one. If all old
cities are on one side, one cut segment suffices when the new port
is separated, and otherwise a nontrivial cut of the stub crosses
at least two segments. Thus expansions are feasible and invert the
collapse. A face fixing unit coordinates is indeed a face because
residual degrees one and nonnegativity bound every residual
coordinate above by one. Vertices correspond under its affine
bijection and are vertices of the entire larger region.

In particular an eleven-slot point with a residual unit is covered
by the complete smaller real theorems, using prescribed-unit
subdivision and the port stubs of the existing reduction. Its
canonical unit-free core has 3, 5, 7 or 9 slots. The triangle uses the two-edge path through the designated even
port. For the unit-free five-slot base take half-cycle U,a,V,b,c
and prescribed UV. The rows for even a,b,c in the half-edge order
(Ua,aV,Vb,bc,cU), then UV, are 111010, 101101, 010111.
They meet half caps two and the robust UV cap four with its absent
even copy charged as two. The verifier checks this table directly.

## Exact count

For a given canonical unit-free core with p prescribed pairs, the
unit-chain expansions are specified by a weak composition of the
number of added pairs among p+3 sites (its prescribed edges and
its ports). Expansion length is odd on an edge and even on a port
stub. The canonical collapse implies two expansions are isomorphic
exactly when a core automorphism carries their compositions to
one another. The expansion stabilizer is precisely the composition
stabilizer: an automorphism fixing the core pointwise fixes each
chain, while an allowed reversal of a prescribed edge lifts uniquely
by reversing its chain. The full slot symmetry group at eleven slots
has size 3!*4!*2^4=2304. Dividing by stabilizer gives labeled counts.

The verifier performs this orbit count for exact smaller unit-free
cores and independently recovers the known direct seven- and nine-slot
unit-containing orbit and labeled counts. For eleven slots it gives:

| Denominator | Orbits with a residual unit | Labeled vertices |
| --- | ---: | ---: |
| 2 | 300 | 616,320 |
| 4 | 800 | 1,814,400 |
| 6 | 144 | 331,776 |
| 8 | 6 | 13,824 |
| **Total** | **1,250** | **2,776,320** |

This does not count the remaining unit-free region.

## The remaining sampled fractional points

After excluding support sizes now covered in full, the pinned finite
data independently verifies 109 distinct unit-free, non-half-integral
eleven-slot extreme orbits on thirteen or fourteen residual edges
(52 of denominator 4, 51 of denominator 6, and 6 of denominator 8).
They were found by sampled LP directions and are not an exhaustive
enumeration. The standard-library checker verifies all cuts up to
complement, full support rank, distinct orbits, positive state masses,
connectivity, parity and edgewise budgets.

These are genuine strict-metric examples if glued over K4. Each
local rank certificate uses only residual degrees and tight cuts
of unions of prescribed pairs. Those cuts are also global subtour
cuts (they contain no port). Fix zero and unit coordinates by giving
cost +1 to zero edges and -1 to unit edges, and add +1 to all
crossing coordinates of each such tight global cut. Each term is
minimized simultaneously by the constructed point. Any other
minimum would have the same zeros and units and all these cuts tight,
so the local rank certificates force equality. Finally add the same
sufficiently large integer to every off-diagonal edge to obtain strict
positive triangle inequalities without changing the optimum. This
shows that the sampled real extensions are not merely
non-optimal fractional decompositions.

## Complete real subregion with two-factor support

Independently of the sampled 235 branched-support orbits, there is
a complete theorem for all eleven-slot residual supports of maximum
degree two. If a residual edge has weight one, it is in the
unit-chain result. Otherwise every slot has exactly two residual
neighbors, and the support is a two-factor. It suffices to check
each face with such a support allowed: its vertices with a zero
on the support have a residual unit, because both degrees adjacent
to the zero still have sum one. Vertices positive throughout the
support are handled as follows.

The labeled cycle generator of the eleven-slot half-integral proof
has a support-only mode, before filtering by half-integral cut
feasibility. It gives 737 two-factor support orbits. The slot
degree equations force an odd cycle to be half throughout. Each
even cycle has one parameter, with alternating values t and 1-t.
Of the support orbits, 344 have even cycles, and there are at most
two even cycles per support. On each such support the verifier
intersects all union-of-pairs cut halfspaces with the unit interval
or square, using exact rational intersection of the active boundaries.
Among vertices positive on the support, there are six non-half-integral
cases, giving five distinct weighted orbits; all five are
quarter-integral. Each has a verified robust three-state law.
The other positive vertices are half-integral, already covered.
Convexity therefore certifies the entire real degree-at-most-two
subregion. This result is exhaustive for that face family but
does not cover every unit-free eleven-slot support.

[The twelve-edge enumeration](eleven-excess-one-enumeration.md) also
settles the entire real residual support-size-at-most-twelve region.

[The thirteen-edge enumeration](eleven-excess-two-enumeration.md)
also completes support size thirteen. The original sample set includes
some of these points and should not be added to that exhaustive count.

[The fourteen-edge enumeration](eleven-excess-three-enumeration.md) completes all real eleven-slot blocks. This note records earlier subregions and intermediate samples.
