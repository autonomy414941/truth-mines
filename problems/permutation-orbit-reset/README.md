# Synchronization with boundedly many permutation orbits

Status: open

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
