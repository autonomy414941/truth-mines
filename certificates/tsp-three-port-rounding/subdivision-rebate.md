# Exact weighted path compression and the stable-parity requirement

Let G_0 be a connected loopless multigraph on at least two core vertices.
Replace each edge e by a path P_e with disjoint internal vertices and
nonnegative edge costs. Let C_e be its length and w_e its maximum
individual edge cost. Length-one paths are allowed. Work with connected
spanning Eulerian multigraphs on the subdivided support (equivalently,
TSP in its shortest-path metric). In a general metric the resulting
Eulerian walks can be shortcut, so this supported minimum is an upper
bound, not necessarily equal to unrestricted metric TSP.

**Exact normalization.** Internal degree parity implies all traversal
multiplicities along one path have the same parity. An odd path can be
reduced to one copy per edge, preserving connectivity and parity. A fully
used even path can be reduced to two copies per edge. An even path that
omits an edge can omit no second edge, since the intervening internal
vertices would be disconnected. It consists of two doubled endpoint
branches (possibly empty) and can omit a maximum-cost edge, since this
does not change any connection between core vertices or leave an
internal vertex uncovered. This gives exactly three core modes with
costs C_e, 2C_e, and 2(C_e-w_e), respectively.

Let F be the odd-mode edges, an even subgraph of the core, including
isolated core vertices in its contraction. Among the full doubled
modes, only one spanning tree of G_0/F is needed to connect the odd
components, so all other doubled modes can switch to the omitted mode
without greater cost. Conversely every such F and quotient tree lift
to a connected spanning Eulerian multigraph. Thus the exact optimum
on this support is
    sum_e 2(C_e-w_e) + min_F [sum_{e in F}(2w_e-C_e) + MST_{G_0/F}(2w)].
A factor that favors long paths therefore has odd-selection rebates
2w_e-C_e; the connector price is only twice the maximum constituent
edge w_e, not twice the entire path. This reformulation alone does
not provide an efficient optimizer over all even F.

For a fixed distribution on core modes let r_e be the odd probability
and p_e the full doubled probability. Lift every omitted path by
dropping a designated maximum edge. Each nonmaximum constituent then
has expected use 2-r_e, whereas the designated maximum has expected
use r_e+2p_e. Total expected path cost is
    (2-r_e)C_e - 2(1-r_e-p_e)w_e.
Hence a fixed modular law that offers <=4/3 usage on every charged
nonmaximum constituent has to have r_e>=2/3 on every such core edge.
For a cubic core, requiring this for *every* edge implies equality
and almost-sure degree two in the odd subgraph, by summing at each
vertex. It is precisely a spanning 2-factor law with r_e=2/3.
An ordinary 8/9 bound on r_e+2p_e alone does not imply this stable
subdivision guarantee. This is a statement about a fixed lift law
with constituent budgets, not that all edges simultaneously
subdivided admit a subtour point supported on those edges.

**A sufficient weighted Held–Karp transfer condition.** Suppose a
subtour point x is supported on the subdivided cubic graph; on
a path of length at least two, all path edges have x_e=1 because
every internal vertex has degree two and x_e<=1. If the core has a
uniform 2-factor plus doubled-tree law with r_e=2/3,p_e<=1/9,
the cost contributed by subdivided edges is <=
sum [4C_e/3-4w_e/9]; direct edges cost at most 8c_e/9.
Thus it suffices that
    sum_{direct e} (8/9 - 4x_e/3)c_e <= (4/9)sum_{subdivided e} w_e.
More flexibly use the actual connector probabilities in the exact
formula. For instance if the degree-two paths correspond to a
perfect matching of the core and the residual factor has x_e=1/2,
the displayed condition is sum_{direct} c_e <= 2 sum_path w_e.
This sufficient condition does not settle all subcubic weighted
instances, and existing half-integral theorems may already cover
some examples. Its role is to identify which local parity law and
connector cost can survive reintroducing degree-two vertices,
rather than requiring a projected 3-edge-connected spanning support.

Primary comparisons to check further before a novelty claim:
Boyd–Sitters–van der Ster–Stougie, [On the Traveling Salesman Problem
on Cubic and Subcubic Graphs](https://theory.cs.uni-bonn.de/ftp/reports/cs-reports/2013/85338-CS.pdf)
treats graph TSP on cubic and subcubic graphs; Haddadan–Newman–Ravi
[Shorter tours and longer detours](https://arxiv.org/abs/1707.05387)
studies weighted uniform core covers. The formula above distinguishes
maximum-edge path rebates and required odd-probability information;
no priority is asserted. Independent shortest-path Held–Karp
replay matched the exact expression in 80 weighted K4 subdivisions,
up to fourteen vertices.
