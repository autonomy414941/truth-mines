# Canonical terminal laws for cactus and theta cores

Let x be a path subtour point with terminals s,t. A canonical mixed
law uses connected spanning states, is odd precisely at s,t with
probability 2/3 and even otherwise, and respects the expected edge
budget (4/3)x. At either terminal the odd mode uses one edge and
the even mode uses one edge doubled; in each mode the selected
edge has conditional marginal x_e at that terminal.

We prove such laws whenever the simple support induced after removing
s and t (the core) is a cactus or a theta graph (three internally
disjoint paths between two junctions). No arm lengths are bounded.
The core classes are support conditions, not extremality assumptions.
This supplies specific nonsingle-cycle pieces that can be joined across
value-one path cuts, removing a local compatibility barrier without
proving the general four-thirds conjecture.

## Core vectors and a gluing rule

For at least three vertices, x_st=0 by the nonseparating cut on
{s,t}. Write w for the core vector and alpha_i=x_si, beta_i=x_ti.
Both profiles sum to one and alpha_i+beta_i=2-deg_w(i).
The core vector is in the spanning-tree polytope: its edge sum
is |V_core|-1, and every internal subset U satisfies
w(E[U])<=|U|-1 by the cut and degree conditions for x. In
particular the core support is connected and its positive edges
are at most one. Conversely this spanning-tree condition and
the degree deficits suffice for path feasibility: its cut weights
are at least max(Gamma(U),2-Gamma(U)), with Gamma=alpha+beta, by
the internal-set inequalities for U and its complement. Hence
nonseparating path cuts work; separating cuts have core weight
at least one, or consist solely of one terminal on its side.

For a value-one s-t cut, contract each side to a terminal in the
opposite subproblem, retaining crossing-edge labels. Both resulting
vectors are path points. If their laws are canonical at the
contracted terminals, condition the two local states on a common
mode and common selected crossing label sampled with its fractional
weight. Reinsert that crossing edge once in odd mode or twice
otherwise. Removing the dummy from either connected state leaves it
connected, since in each it has a single neighbor (possibly with a
doubled edge). Thus the glued states are connected, their parities
compose, and crossing loads are exactly four-thirds of the
fractional weights. Any canonical interfaces at the original
terminals survive. This argument does not apply blindly if even
mode uses two different labels at the dummy.

## Cactus cores

If there is an articulation, apply the articulation-chain cut
argument to the core with weights w/2 and exterior masses
Gamma_i/2. Internal blocks are bridges of w-weight one. Each
end is a bridge or a cycle, and the augmented end block has the
Hamilton path decomposition stated there. End groups each carry
Gamma mass one. Couple the terminal labels in odd mode to be
always in opposite groups; this is possible because
alpha(left)+beta(left)=1. Each end therefore receives exactly one
odd-mode label, with marginal Gamma_i, matching its augmented path
decomposition. Choose the core path between the selected labels
using those conditioned end paths and the internal bridges.
In even mode double a path from the same averaged core
distribution, and independently choose the terminal labels according
to alpha and beta and double those leaf edges. The core average
of the underlying path vector is w, so its expected budget is
(2/3)w+(1/3)2w. Degenerate one- and two-vertex cores are direct.

For a single cycle, let d_e=1-w_e; its sum is one and a vertex's
two incident d values sum to Gamma_i. Give each edge a fraction
of its d mass of each endpoint flag type SS, ST, TS, TT,
so that total S flag weight at i is alpha_i (pick flags at each
endpoint using alpha_i/Gamma_i when Gamma_i>0). The simplex cut
by the equation “expected S flag count is one” has extreme points
either one split-flag edge, or half mass on an SS edge and half
on a TT edge. The former gives one Hamilton s-t path. In the
latter, distinct half-deficient edges form the two caps of the
two-rail example. In odd mode choose which rail is used once
uniformly, use the other rail twice, and choose one cap uniformly
to attach its terminal just to the odd rail. At the other cap
use its direct edge and attach to the even rail. In even mode
use both rails once, use the direct cap edges, and independently
choose one terminal edge at each cap to double. These connected
states respect parity even for a zero-length rail (its two ends
coincide), each rail edge has load 4/3, and every cap edge has
load 2/3. Both terminal modes have their required half-edge
marginals. If the SS and TT edges coincide, mix its two orientations
as integer paths. Convexity completes the cycle case.

## Theta without a direct junction edge

The only core vertices of degree greater than two are the two
nonadjacent junctions. The bounds that their degree be at most
two define a partition matroid on their disjoint incident edge
sets, with no other bound. Intersecting its independence polytope
with the graphic matroid independence polytope and restricting
to full-rank sets gives an integral polytope. Thus the core
vector is a convex combination of its Hamilton paths. In each
sample one edge near each junction has been omitted, on different
arms. Colour each sampled endpoint S or T independently with
probability alpha_i/Gamma_i for S. As above the S-count=1 slice
of the mixing simplex reduces to single properly flagged paths or
equal mixtures of an all-S path and an all-T path.

In the latter case all fractional or absent arm edges are incident
with junctions. Collapse each arm's internal unit run to a single
unit edge if that run exists. Its positivity must be enforced in
every certified state to allow re-expansion. The shortened arms
have length two or three; there are 8 length choices and 36 ordered
omission patterns, giving 282 distinct graph/weight/required-edge
cases after duplicate elimination. Each has an exact canonical
law in the data; subdividing each required unit edge preserves
edge load, parity and connectivity.

## Theta with a direct junction edge

Use seven aggregated deficits: direct-edge deficit, then for each
other arm its two end deficits and total internal deficit.
They are nonnegative, sum to two, and each of the three arm sums
is at most one. At each junction the sum of incident deficits
must be at least one. These constraints suffice: to realize the
core spanning-tree vector, randomly keep one complete arm with
probability one minus its total deficit, and omit one edge of
each other arm at its conditional deficit probabilities. The
junction inequalities give its degree upper bounds; internal
vertices have those bounds automatically.

The seven-variable deficit polytope has ten vertices, independently
regenerated by exact linear elimination in the checker. Eight
are integral, and the other two have direct deficit 1/2, internal
deficit 1/2 on one arm, and two end deficits 1/2 on the other.
An empty internal group just sets its deficit coordinate to zero
(a face). Disaggregate each extreme group's internal deficit
to one position by an independent weighted choice, retaining the
original per-edge averages. Each resulting core configuration has
degree deficits summing to two. Assign each vertex's entire
sampled deficit to S or T with probabilities alpha_i/Gamma_i.
Now slice the resulting mixing simplex by expected S mass one.
Its extreme distributions use one configuration of S mass one,
or two configurations whose S masses straddle one, with the
unique mixing fraction. This decomposition preserves the original
terminal-edge and core marginals.

A one- or two-configuration atom has at most two internal
deficient edges per nondirect arm. Contract each intervening
internal run of unit edges to one mandatory edge if present.
Both shortened nondirect arms therefore have length at most seven
(two end edges, two deficient internal edges, three unit runs).
The checker regenerates all 2,290 distinct shortened weighted
cases from that proof and verifies the canonical law of each,
with the mandatory-edge constraints. Expanding the unit runs
is valid exactly as before. This includes cores with a direct
edge that do not decompose into Hamilton paths as core vectors.

## Verification scope

The supplied laws are exact rational witnesses, generated using
an LP solver and independently checked using only the Python
standard library. The verifier does not call an optimizer.
The path/cactus proofs and the shortening/decomposition reductions
are ordinary mathematical proofs, not Lean formalizations.
The local properties are stronger than the mixed parity
equivalence alone because they specify the labels at both
terminals. Nothing here asserts a canonical law on arbitrary
cores or a numerical improvement to the general gap.
