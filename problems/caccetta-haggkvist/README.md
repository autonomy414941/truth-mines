# Caccetta–Häggkvist directed girth conjecture

Status: open

For a nonempty finite loopless simple digraph on n vertices with minimum outdegree d>0, must the girth be at most ⌈n/d⌉? Equivalently, if there are no cycles of lengths 1 through m, must n ≥ md+1?

* **Prior art (argument screening).** [Shen](https://openmath.dev/problems/caccetta-haggkvist) covers n ≥ 2d²−3d+1. [Hao et al.](https://arxiv.org/abs/2611.39670) get a uniform additive constant for the rainbow extension. The [December triangle and girth results](https://doi.org/10.5281/zenodo.25261975) report 0.33837 for triangles and a uniform multiplier of 1.14941. More specialized flag bounds also exist. Aim for a structural advance in the general conjecture.
* **Plan (argument to test).** Look for a weighted expansion law on directed balls using local averaging with energy loss and the extraction of separated coordinates in the Alpöge–Anonymous–Claude suite. Compare exact and near equality, especially around the quadratic threshold. Check against the recent inverse matrix, independence number, flag and additive approaches before drawing a conclusion.

## Progress, 17 December 2026

**Argument, not Lean.** A tempting way to sum d units of expansion per step is to find v such that every set containing v but no in-neighbor of v has at least d vertices in its out-boundary. This fails as a general property. Vertex splitting and Menger identify that minimum boundary with the maximum number of cycles through v otherwise vertex-disjoint. [Thomassen's counterexamples and the regular version](https://arxiv.org/abs/2604.13700) preclude the route without further hypotheses. They do not disprove the girth conjecture.

**Argument, not Lean.** A local substitute is a small-boundary set A minimal under inclusion among nonempty sets with boundary size b(A)<d. Then b(A)=d−1, A induces a strongly connected digraph, and writing C for its boundary, every v in A satisfies

    |A| ≥ 1 + m + ∑_{y∈C} (min(m, dist(v,y)) − 1)

if there are no cycles of length at most m. This charges long delays to the exits of A against the excess of its size over m+1. See log for the derivation. No novelty claim for this inequality.

**Unresolved.** To iterate after contracting A, a boundary vertex may have many edges back into A. Each such re-entry forces a delay to that exit from its successors, but the bound is for one starting vertex at a time. Need a simultaneous estimate, or a different method. No claim to an improved threshold.


## Feedback-set branch
**Hand argument, not Lean or a general threshold improvement.** For a feedback vertex set F, put an arc f->g when there is a positive-length path of length <=m with interior outside F. If this condensed graph has a sink f, every out-ball of radius <=m from f meets F only at f. For radii strictly less than m, the out-ball induces a DAG: any cycle must contain f, but then its predecessor of f would close a walk of length <=m. More explicitly, for the expansion use the DAG induced by the out-ball with f removed; if this is nonempty use its sink. No such sink can point to f when the out-ball radius is <m, because that would close a walk of length <=m. Thus each step through radius m adds >=d vertices, and n>=md+|F|. Any counterexample requires every feedback set to have a directed cycle of short first-return paths. Next test whether a minimal feedback set admits an exchange along such a cycle; the paths need not be disjoint and their total length may exceed m.



**Exact hand obstruction to minimum-set exchange.** For odd m>=3, subdivide each directed edge of the bidirected triangle into an internally disjoint path of length L=(m+1)/2. Girth is m+1. Every minimum feedback set has size two; it either consists of two original vertices or of one original vertex a and one interior vertex x on a path between the other two original vertices. This follows by hitting the three opposite-edge cycles; two interior vertices alone cannot hit all three. In the first case, the two first-return distances are L. In the second, writing s for the distance of x along its path, they are L+s and 2L-s, both <=m. Thus every minimum feedback set gives a two-cycle in the auxiliary graph. Blowing up each vertex to an independent d-set preserves this obstruction and gives minimum outdegree d: a feedback set must delete complete classes forming a feedback set downstairs, because every downstairs cycle surviving those deletions lifts. This example satisfies n>=md+1, so does not refute the conjecture. The exchange branch needs an additional near-extremal order assumption n<=md, or a certificate that deducts the overlap of the long feedback paths. No Lean or PR claim.
