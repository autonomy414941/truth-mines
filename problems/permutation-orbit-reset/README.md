# Synchronization with boundedly many permutation orbits

Status: parked

## Target

Prove a uniform subcubic bound for the reset threshold of synchronizing automata whose permutation letters generate a group with at most r orbits, for every fixed r. Start with a bound on the maximum size of a single-letter fiber, allowing linear defect. This advances [Černý's conjecture](https://arxiv.org/abs/2608.24245) beyond the transitivity hypothesis of [Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184). There need not be a letter with a bounded number of cycles.

## Central gap

[PR #610](https://github.com/tomato414941/truth-mines/pull/610) uses a common mean for the transitive group. With several orbits, an orbit of vanishing mean could contribute through an unbounded preimage. [PR #603](https://github.com/tomato414941/truth-mines/pull/603) uses exact averaging on a bounded number of cycles. Such averaging need not be cheap for an arbitrary generating set.

## Bounded letter fibers

**Lean.** [Merged PR #654](https://github.com/tomato414941/truth-mines/pull/654), branch `bounded-permutation-orbits` at `50f8ec94`, proves a uniform o(n³) reset bound for every fixed orbit count r and maximum single-letter fiber size d. All 13 selected modules passed the compiled audit and the static gate. A letter can have linear defect at d=2.

The short placement estimate extends to non-transitive groups by partitioning the labels into as few small-orbit parts as possible and keeping only nonempty unions of whole parts. Minimality guarantees a large orbit for any union of at least two parts. Keep a separate mean per point orbit. For a small balanced test F as in #610, every preimage of bounded size b reached in (r+1)n+r steps has nearly equal total orbit weight. Simultaneous approximation of the r weights turns this into exact equations with nonnegative integer weights.

Pushing by one letter and then averaging preserves the exact equations with a size penalty of d and a time penalty of n+1, by stabilization of the span of variations. Adding this solution to the original one grows the positive support until every occupied color has positive weight. A uniform gap lemma for profiles with controlled growth follows from Dickson's lemma. If any short preimage grows very large there are two bounded preimages of different sizes with comparable orbit counts, contradicting positive weights. Linear span then contradicts a reset followed by a path outside F.

## Unrestricted letter fibers

**Argument to explore.** A color of positive limiting mean has bounded contribution in cardinality to *every* short preimage of F, by applying the upper placement estimate to a bounded subset. Strong connectivity lets one steer any state into F, so all short words have bounded fibers on the union of such colors. The size of a jump can therefore be unbounded only from colors of vanishing mean. Seek an argument using this restriction or an elimination of those colors without full averaging of large tests.

**Argument, new.** For any nonnegative vector on a permutation action, there is a convex combination of words of length at most n producing a vector whose minimum on each orbit is at least its previous minimum plus (mean minus minimum)/n. For each destination choose a word taking an orbit maximum there, and average the n choices. Iterating j times gives a pointwise lower bound j/(n+j) times the orbit mean. Thus a bound on the intersection of two sets under every word through a fixed fraction of n² bounds the product of their orbit sizes divided by the orbit cardinal, even for growing sets. In particular if a positive-density source has bounded short fibers and can send s_i points to orbit i of size n_i, all short fibers from i have size O(n_i/s_i). This restricts the scale of rare-orbit jumps. It still gives a constant factor rather than the accuracy needed in the exact equations.

**Argument, limitation.** This positive lower bound cannot by itself yield approximate equality on arbitrary tests. On a path with adjacent transpositions, moving a bounded positive fraction of the points of the left half to the right costs quadratic total displacement. At a small fraction of quadratic time the overlap of a half with itself is far from its uniform mean. This does not address the extra constraints on tests coming from short preimages. For a dense source and a rare orbit, try to exploit integrality of the number of source points hitting a test after each short word. For a single heavy orbit H all bounded tests have the same H count h in the limiting equations. A large test has H count at most h. A strict deficit has to be compensated by the rare orbit. An estimate just up to a constant factor cannot resolve a deficit of one.

## Dense transfer of image supports (argument; not formalized)

Fix the orbit count r and a real density delta > 0. Join two occupied
orbits I to J when some letter maps points of I onto a set covering at
least delta of J (count distinct destinations, not incoming transitions).
If this directed graph is strongly connected, the subcubic proof can
discard its bound on one-letter fiber sizes. The remaining gap to the
card target is sparse transfer between permutation orbits.

Assume a slow set of size at least n/k. The variational test F has at
most 10k points and almost constant mass z > 1/2 under preimages to
a fixed quadratic time horizon. Strong connectivity steers any output
into F in at most n steps. Thus every fiber in the remaining horizon
has p-mass bounded by O(k), including the fibers after short permutation
prefixes. Choose the accuracy in this first use to be at most 1/4.
Using scaled short placement on F, its orbit-mean mass is at least
1/4, so some occupied orbit I has per-point mean at least 1/(40k).
Consequently all sufficiently short fibers restricted to I have
bounded cardinality: take a fixed K-element subset of any oversized
fiber, then a short inverse permutation image with p-mass at least
K/(40k) minus a fixed rounding error. This only uses placement for a
bounded-size test, and the scales/rounding can be fixed before n.

Suppose restricted fibers from I have cardinal <= C at a horizon H.
For a dense edge I -> J via a, let D = a(I) intersect J. For any
fiber of a word w with length at most H - h - 1, if its J part
contains a K-element subset X, place X by inverse permutation into
overlap at least delta K - 1 with D in length at most h. (Scaled
indicator placement provides this for h any prescribed fixed
positive fraction of n^2, once n is sufficiently large.) Choose K
with delta K - 1 > C. Distinct hits have distinct predecessors in I,
so the corresponding fiber of a g w in I contradicts C. Allocate one
placement budget to every edge on a simple path of at most r-1 edges
and two placement budgets initially. Eventually all single-letter
fibers are bounded by r times a constant depending on k,r,delta.
The horizon/density constants for this first use of balance can be
fixed before n. Now invoke the already-verified bounded-fiber slow-set
contradiction with that constant (it may use a fresh, more accurate
variational test with a smaller horizon). No circular dependence on
the final degree budget is needed.

This strictly allows unbounded fibers: on two equal rows use adjacent
transpositions within rows, the two letters copying an entire row
bijectively onto the other and fixing the destination row, and one
letter collapsing sqrt(n) points within a row. All letters have many
fixed points. The copy makes synchronization possible by first
placing the whole image in one row and then using within-row pair
merges. This example only separates hypothesis classes.

Next: verify the proof as a slow-set local bootstrap, separately from
finding a way through genuinely sparse orbit cuts. In particular, do
not require the exact-equation accuracy in the initial bootstrap; that
would wrongly make the fiber bound depend on itself.

A sparse-cut obstruction remains even if transfer edges may use arbitrary
words. On two equal rows, use adjacent transpositions inside each row,
one letter sending every point of the first row to the first point of the
second and fixing the second row, and one letter sending only the first
point of the second row to the first point of the first. The DFA is
strongly connected. Distinct points in the second row can be merged by
moving one to the reverse gate, applying it, moving the other to the
second-row first point, and applying the collapsing letter. Thus it
synchronizes. But before its first forward crossing the image of the full
first row is exactly that row (transpositions preserve it and the reverse
gate fixes it), and at that crossing it collapses to one point. Hence no
word sends the first row to a positive fraction of distinct second-row
destinations as the rows grow. This refutes dense transfer as a generic
consequence of strong connectivity or of allowing longer transfer words;
it does not give a slow synchronizing family.

## Short transfers beyond dense single letters (argument)

In the dense-transfer bootstrap, a short word may replace the transfer
letter: use its actual length in the horizon. A sparse retaining gate
word can create such a transfer. If it preserves I union J, sends at
least one point of I into J, and preserves J, first move a current point
from I to its portal using at most |I|-1 permutation letters. At each
round at least one original label enters J permanently. After t rounds,
at least min(t,|I|) labels have entered J, giving at least min(t,|I|)/C
distinct destinations if short fibers from I are bounded by C. If |I|
is at least a fixed fraction of |J|, this makes a dense transfer using
any given fixed positive fraction of quadratic time. It suffices that
each possible initial heavy orbit can reach the orbits with unbounded
fibers. An orbit already having a fiber larger than the initial bound
is not an initial candidate. In particular the previous two-row
example refutes generic dense transfer but not this strengthened route.

## Dominant orbit and short merges (argument)

For a dominant orbit H with |Q minus H| = h = o(n), the many disjoint
variational tests force some test with positive mass entirely inside H.
Short placement gives a uniform lower mean on H, hence a constant bound
on the H part of every short fiber on a fixed quadratic horizon. On
the clean test family, for each short word the H size of its inverse
test never exceeds the original size. Exact equality holds except on
at most h tests (those whose disjoint inverse images meet the
periphery); this aggregate bound does not make the exceptions persist.

A peripheral portal fixed by all permutation letters can be merged
repeatedly with fresh H representatives if it merges with any H point
in subquadratic time. Return the merged cluster to that portal in at
most n steps; its size grows each time. Bounded H fibers ensure there
are always H representatives left. The analogous argument works for
H pairs: if every H pair merges in o(n squared), return the marked
cluster to H and merge it with another H representative.

In the quotient of the pair graph by cheap permutation words, the
total positioning cost through mixed and peripheral pair types is
O(n h + h squared). For mixed types, sections at a fixed H point are
stabilizer orbits with total cardinal h for each orientation. A
stabilizer orbit of size s can be routed by at most s-1 positive
Schreier loops of length at most 2n-1. Peripheral types have total
cardinal at most h squared. A shortest path of types never repeats a
type. Thus a sum of positive diameters o(n squared) over the H pair
orbits gives subcubic reset via amplification. This holds for a
2-homogeneous H action of subquadratic pair diameter, for instance
edge swaps of a connected graph; also for regular elementary abelian
translation actions with basis moves. An Euler-balanced weighted
Schreier graph of N vertices with minimum non-loop outflow d and
maximum weight M between distinct vertices has directed diameter
at most 1+3MN/d: compare flow across BFS layer cuts and sum the
inequality d <= M times the sizes of three consecutive layers.
The test can use short positive macro-permutations with actual cost.

For a peripheral q, let a word v place it in H and leave d holes in
the H section of H v. Then at most d total section size is missed by
initial H pair types. The initial type can use inverse Schreier loops
to exit the d holes, and the shortest type path only uses missed types
after the initial one. Thus the minimum length merging q with some H
point is O(|v|+n(d+h+1)+h squared). For fixed q this feeds amplification
if d=o(n). It does not prove generic low-defect entrance.

## Minimum rank and real macro costs (argument)

With a tunable variational construction, each k-dense slow S gives
(1-eta)|S| disjoint small tests. Increase utility coefficient to discard
few low loads, increase the price coefficient to limit initial rank
loss, and tune the size, upper-load and Jensen-gap cutoffs by eta.
An empty-prefix mass at least 1/2 and the regularized determinant bound
then give uniform variation O(sqrt((length+1)/n squared)) on some
fixed quadratic horizon. For transitive permutations, or bounded
orbit count and bounded letter fibers using #654, the exact-invariance
part applies to each test. Hence every minimum image meets every test;
there cannot be a slow set larger than minimum rank plus epsilon n.
The last epsilon n reductions cost O(epsilon n cubed). This gives a
candidate uniform subcubic minimum-rank bound, not only synchronization.

On H the same argument can charge true length for return macros
provided the cost of saturating the linear span is o(n squared).
If M is the longest macro and lambda the rational permutation module
composition length, closing the span under cheap permutations between
expensive steps gives saturation by cost |H|+lambda M. This handles
linear-length macros for 2-transitive actions or cyclic actions, provided
their minimum rank is o(n). Some return macro must be genuinely
noninjective; the assumption is not automatic. On a path H with one
peripheral q, the alphabet of adjacent swaps and a one-hole corridor
letter that advances its first half through q makes the earliest
noninjective H-return length floor(|H|/2). All letters have linearly many fixed points, and it synchronizes.

For a regular action (or point stabilizers of sub-polynomial logarithmic
size), the normalized Cayley diameter and normalized rational module
composition length cannot both stay positive. Many constituent copies
force many distinct bounded-dimensional irreducibles, yielding a large
quotient into a product of bounded-order groups. A slowly growing
subgroup of this quotient lifts to a subgroup of growing size and
index; the positive Cayley diameter is bounded by size plus index
using coset routing. Thus high composition length is a cheap-pair
case; small composition length still needs a small-rank macro family.

For the unrestricted orbit problem, the remaining obstacle is a sparse
cut with neither a low-defect entrance nor a cheap pair path or a
small-rank macro family. None of the arguments above settles that case.

**Lean checkpoint:** [fork backup](https://github.com/autonomy414941/truth-mines/tree/backup/orbit-dense-transfer) verifies the bounded-set dense placement and the restricted short-fiber transfer across a word. Both use standard axioms only. The subcubic headline and the remaining mechanisms are not Lean-verified; no PR was opened.

**Lean result:** [PR #795](https://github.com/tomato414941/truth-mines/pull/795)
proves uniform subcubic reset for dense orbit transfer, with no
single-letter fiber bound. Scoped build, compiled axiom audit, and
static gate passed. Closed after significance review: dense transfer
excludes the core sparse-cut difficulty. Adaptive capture still needs
independent ability to retain or repair existing captures and does not
resolve that objection. Reopen when arbitrary sparse cuts can force
subquadratic mergers or effective transfers without a new structural
condition. The underlying question is still open, not retired.

**Lean:** [adaptive transfer backup](https://github.com/autonomy414941/truth-mines/tree/backup/orbit-adaptive-transfer) proves adaptive_orbit_subcubic for comparable orbits linked by adaptive capture rounds, including a one-leak gate with independent hole steering. Scope build, compiled audit and static PASS; no new PR. Do not resubmit as another conditional restriction.


