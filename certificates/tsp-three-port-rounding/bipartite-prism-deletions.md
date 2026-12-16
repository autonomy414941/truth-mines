# Robust prism lifts after bounded-degree bipartite deletions

The complete-bipartite-column argument can tolerate a prescribed forbidden
graph. Let the two parts each have size r, delete a bipartite graph of
maximum degree h>=1 from K_{r,r}, and call the allowed graph W. Let

    C = ceil((2r-2)/3) - 4(h-1),
    B = 2/(r-1) + 8h/((r-1)C) + 1/(r(r-h)).

Suppose r>=24h+4. Give two identical copies of W common horizontal
weights w_e >= (3/8) B. At each copy of vertex i give the exterior
attachment group weight gamma_i=1-deg_w(i), with 0<=gamma_i<=1/4
and sum_i gamma_i=1 (one column). Join corresponding vertices
by prescribed unit pairs. The prism is fractionally feasible and
has a connected-interior lift of every robust exterior law in the
sense of the complete-column prism theorem. In particular, for
h-regular deletions one may choose uniform horizontal weights
w_e=(2r-1)/(2r(r-h)), so each gamma_i=1/(2r). For one perfect
matching deleted, the uniform conclusion also holds for r>=23
by the sharper scalar inequality below.

**Relevance to the general metric problem.** This removes the
complete-support requirement from a fixed-boundary parity-rounding
module, showing how to repair missing edges while preserving both
the entire exterior law and per-edge four-thirds budgets. General
degree atoms still need a repair bound when the permitted graph is
sparse or irregular beyond this regime; no decomposition of
arbitrary subtour points into these prisms is asserted.

## Projected connected parity law

Given an even odd set O, first work on the complete bipartite graph.
If both parts have odd odd-counts, give degrees 2 outside O and
independently on each side choose an equiprobable subset of (ell-1)/2
of its ell odd vertices to have degree 3; the remaining odd vertices
have degree 1. Sample a bipartite labeled tree with these prescribed
degrees. If both parts have even odd-counts, first choose an allowed
edge uniformly, toggle its endpoints, and use the same tree law.
After all repairs, add that edge back to attain O. The latter
extra edge contributes at most 1/(r(r-h)) per allowed edge. The
two degree laws need not be independent after toggling: the
conditional bipartite tree marginal formula in the complete-bipartite
note gives marginal at most (d_i-1+d_j-1)/(r-1); each vertex has
expected d_i-1 at most 1 even conditional on the toggled set.
Thus every edge initially has marginal at most 2/(r-1).
All sampled degrees are at most 3.

## Repair

Repair forbidden tree edges in any fixed order, skipping those
already absent. For f=(u,v), u left and v right, delete f and root
its two components A and B at u and v, respectively. Choose uniformly
from eligible edges e=(x,y), x left and y right, that have their
right endpoint as child in A or their left endpoint as child in B.
Delete e and add (u,y) and (x,v); require both new edges allowed.
In the first case deleting e separates a child branch containing y
from the u-rooted tree containing x; the new edges join the three
pieces without forming a cycle. The other case is symmetric.
Neither new edge was previously present: one crosses the f-cut,
and the other crosses the e-cut on its own side. Degrees are unchanged.

There are |R intersect A|+|L intersect B| candidate edges before
testing allowedness. This number is at least ceil((2r-2)/3):
the degree cap implies |L intersect A|<=2|R intersect A|+1 and
|R intersect B|<=2|L intersect B|+1 by the edge counts of the
two component trees. A particular potential right endpoint y!=v
is a child in A at most once, or a parent of left children in B
at most twice, since y is not the root in B. The symmetric statement
holds for x!=u on the left. Excluding f itself, at most h-1 forbidden
neighbors of either endpoint can cause a new forbidden edge, so
at most 4(h-1) candidates are rejected. At least C survive.
Repairs cannot introduce forbidden edges, hence any processed
forbidden edge was already present in the initial tree.

A given allowed edge can be added only during repairs of forbidden
edges incident with one of its endpoints, at most 2h such repairs
in all. For each such forbidden edge, its initial inclusion
probability is at most 2/(r-1), and the conditional probability
of adding the target edge in that repair is at most 2/C. The
repair contributes at most 8h/((r-1)C) in expectation. Ignoring
any deletions gives the projected B above. Every projected
outcome is connected and has odd set O.

## Budgets and feasibility

For r>=24h+4, C>=r/2, and multiplying B by r(r-h) yields at most
2r+16h+1 <= 4(2r-1)/3. This is the needed bound B<=(8/3)w
for the stated regular uniform weights. If h=1, use
C>= (2r-2)/3 directly; the inequality holds for r>=23 because
4r^2-90r+14>=0 there.

For nonuniform weights, the definition already gives (8/3)w_e>=B.
A singleton column cut has weight 1-gamma_i, sufficient because
gamma_i<=1/4; use its complement for cuts with a singleton on the
other side. For any other cut take its smaller side of cardinality
2<=t<=r. At most t^2/2 incidences are lost to edges internal to
that side, so its allowed cut size is at least
(r-h)t-t^2/2. The concave lower bound is at least 2(r-h)-2
throughout [2,r], since r>=24h+4. Therefore the weighted cut
has value at least (2(r-h)-2)*3/(4(r-1))>=1. This gives the column
cut criterion from the complete-column prism theorem. That theorem's
fair column complement converts the projected connected parity laws
to full lifts, preserving the exterior law and charging horizontal and
vertical edges within their separate budgets.

## Prior work and limits

Degree-preserving switches are classical, including with forbidden
entries in bipartite degree-sequence sampling (see
[the bipartite degree-sequence sampling paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC6089458/)).
The switch here must stay inside spanning trees and controls a
specified edge's accumulated repair charge; no mixing-time claim is used.
The horizontal weights need not be half-integral, and the method
does not assume the all-cycle-cut hierarchy of
[Jin–Klein–Williamson](https://arxiv.org/abs/2211.04639).
