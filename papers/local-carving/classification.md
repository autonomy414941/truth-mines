# Proof at polynomial alphabet size

[Theorems](README.md) · [Local records](cuts.md) · [Quantitative comparison](expansion.md)

We give the changes and the full comparison for [the robust width criterion](../robust-carving/README.md). The computation field and the graph can vary along the sequence. Logarithms are in bits except $\ln$.

## 1. Reductions and network types

**Reduction to graph ports.** Use the [anchor and paired-port reductions](../robust-carving/comparison.md#1-starting-with-the-selected-table). We recall their costs. On the one-hot promise, anchored differences give a component retaining at least $M/2^n$ hits with support ratio at most $6^nR$. An omitted position gives a free cylinder of incident assignments. For $v$ omitted incidences, there are at most $q^{v/2}$ valid assignments in a cylinder of $q^v$ words. Thus the number of omitted positions is at most $2\log_q(6^nR)=o(n)$. The affine substitutions and multiplication by linear sums give the positive-exponent coefficient model with $o(n)$ excess, at $O(n)$ extra size. For programs append the sums in series. The reduction is linear on tables for each choice of component, including in closure.

For unbounded degrees, apply [the rank argument](../robust-carving/comparison.md#7-no-initial-vertex-degree-bound). For a cut of $t$ vertices the output flattening has rank at most $2^{n+h}(2s+2)^{t+h}$ by expansion in the input affine forms, and at least $q^{|\partial U|-o(n)}$ by the sparse diagonal submatrix argument. Consequently $|\partial U|\le A_0 t+o(n)$ uniformly for a fixed constant $A_0$, since $n\le q^{1/\alpha}$. A uniform random subset of the vertices of degree greater than $4LA_0$ cuts at least half the edges incident to them in expectation. The bound forces only $o(n)$ such edges. Pin those edges, keeping the associated singleton positions where necessary. From now on degrees are bounded and only $o(n)$ positions can be isolated.

Put $p=\operatorname{lcm}\{\binom j2:2\le j\le L\}$, $u=\lfloor(\log q)/p\rfloor$, $Q=2^u$. Keep a subset of $Q^p$ letters at each hyperedge with at least the original relative hit rate in the smaller alphabet, possible by expectation. The factor lost on support inflation is at most $(q/Q^p)^{O(n)}=2^{O(n)}$. Split a kept letter into $p$ registers of size $Q$ and divide these equally among the unordered pairs in the hyperedge. At each vertex retain just the registers incident to that vertex. Apply this map on the **table indices**, sending each basis letter to its new basis letter times a generic scalar indexed by vertex and original letter. Every previously nonempty fiber has a nonzero coefficient polynomial in these scalars, since its words give distinct monomials. Over the algebraic closure all such fibers can be kept simultaneously. The valid words correspond bijectively to valid assignments of the new graph. Thus cancellations in the computation field cause no difficulty.

Write $G$ for this multigraph and $\Delta$ for a fixed degree bound. Deleting one graph edge and then deleting the original hyperedge containing it costs at most one hyperedge. An intact crossing hyperedge contributes at least one crossing graph edge. Connected components are preserved by the pair replacement.

We will also restrict to subgraphs by keeping a selected set of graph edges. If $M$ and $R$ are the current parameters, bin the hits by all discarded edge labels, considering only words consistent on the discarded edges. For some bin the relative hit rate is at least half the old one and the new support ratio is at most $2R$. Indeed bins with less than half the average hit count contain fewer than half the hits. Average the support-to-hit ratio over the remaining bins weighted by hits. This is the [two-count pinning argument](../sparse-table-screening/README.md#4-shortening-with-errors). Selecting this bin is a product of local operations. The **active** vertices of the retained graph carry its remaining ports. Other slots can still occur in the calculation but have no output cost. With $e$ retained edges write
$$
 M=Q^{e-\theta},\qquad \rho=\log_Q R .
$$
All reductions preserve $\theta+\rho=o(n)$, including after a fixed number of such pinnings. In each instance the linear maps are chosen on the limiting table, then applied to the corresponding network family.

**The expansion.** For a positive exponent pattern, leave repeated variables in the coefficient ring. There are at most $2^{n+h}$ patterns, at most $h$ repeated positions and at most $2h$ copies at those positions. For all other slots use [the ordered tree, path and nested address expansions](../robust-carving/comparison.md#2-network-expansions).

* A circuit gives a binary tree with one slot per clean position and edge labels of size at most $s$. Internal factors depend on the gate names. Contract the one-sided splits as in [the ordered tree proof](../repeated-sites/aggregation.md#1-a-fixed-ordered-tree-before-any-bijection).
* A program gives an ordered path with one slot per clean position, recording the selected affine edges. Sum locally over intervening paths at the empty clean coefficient. The edge labels again have size at most $s$.
* Balance formulas to depth $H=O(\log(s+2))$ first. Use the binary split tree and nested address expansion of [Chapter II, Theorem II.5.1](https://hexagonmath.org/abs/2612.02958v3). A path to a first split has a binary address. At each split share the address with its entire descendant slot set. Put all path signs and empty multipliers at a designated descendant and check consistency locally. Each slot knows its chain of addresses and can identify the term for its sole letter. The sum of lengths on any slot is at most $H$.

In each case fixing the internal labels leaves a product of local factors whose only dependence on the assignment of clean positions is through the separate slots. Exact factorization before relaxing the vertex tables is important.

**Replacing the permutation count.** Give each position a record containing its active status, port directions and any fixed local data used to choose the placements below. Suppose there are at most $C_0$ records. For each tree or path specify the record at each clean slot, with no choice of actual position yet. Compute the placement of every table from this data alone. Suppose that all possible suppliers are from a set of size $S_0$. Now specify for each clean **position** its supplier. For the sums with these specifications, impose the record checks at each slot. Sum over all bijections from the slots at one supplier to its assigned positions, independently at each supplier. This reproduces every global bijection exactly once, by [the regrouping identity](../repeated-sites/aggregation.md#3-one-packet-on-each-link). Here we pay for the map from positions to suppliers directly, which is convenient for multiregister vertex letters.

Allocate repeated powers to suppliers after this regrouping, and send a copy of each repeated letter from the origin to each supplier receiving a positive count. The total number of incidences is at most $2h$. Their log dimensions in base $Q$ are bounded by a fixed constant $D_0$ by the bounded initial degree after pinning and alphabet selection. One can first restrict the available input letters locally before extracting these coefficients. Then apply the indicated local port maps. Including inactive positions, all operations at a supplier can still be contracted there. These facts remain true with repeated occurrences of the same operation or independent address choices at different nodes.

The resulting fixed type list has logarithmic length bounded by
$$
 H_0=O\big(n(1+\log C_0+\log(2+S_0)+\log(2+H))\big),             \tag{6}
$$
where the last term is omitted except for formulas. In fact there are fewer than $4^n$ shapes, at most $(1+H)^n$ address length choices and at most $(1+S_0)^{2h}$ allocations. Sizes of the original scalar tables do not enter. In particular, when $C_0,S_0$ are fixed, $H_0/u=o(n)$ because $\log s=O(u)$ and $u\to\infty$.

## 2. A comparison with coincident edge sites

Assign a label to each edge, possibly repeating it on many edges. Put the two ports of each edge at opposite coordinate vectors for its label. Use $W$ for the Gaussian width of the output set, at most $\sqrt{4\pi\ln(2C_1)}$ for $C_1$ edge labels, and $W_y$ for a uniform upper bound on the width of the supplier sites including the origin. Here width is $\sqrt{2\pi}$ times the expected maximum of the heights under a standard Gaussian vector.

Suppose every type in the preceding expansion has a placement, respecting the prescribed assignments, of cost at most $2e-S$. Include all labels, repeated letters and port wires in this cost, in units of $u$ bits. Every $Q$-dimensional two-terminal link costs its length. More generally a common label costs the width of its sites times the log of its dimension in base $Q$. We claim, for $e>0$,
$$
 S\le W(\theta+2e/n^2+\log_Q(1+n^{-2}))
       +W_y(\rho+2\log_Q n+1/u)+ W H_0/u.                         \tag{7}
$$

First screen the simultaneous differences of the two ends of all edges by a binary linear map of range $P$, the least power of two at least $\max\{1,n^2R\}$. A choice keeps all hits and at most $M/n^2$ errors, by expectation. This test is a sum of contributions by the suppliers of the actual ports. The [shared additive test](../repeated-sites/aggregation.md#5-imposing-a-common-test) costs one label of size $P$, including in characteristic two by a removable degeneration. Its cost is at most the middle term of (7). The screen and pinning steps are fixed maps on the final support, so the enlarged network-sum containment applies in closure.

Now use ZR Theorem 2.1, Lemma 2.3, Proposition 2.4 and Theorem 5.1. On transferring powers with $N$ copies to prime fields, normalize prices by $Nu$ and take $N\to\infty$ at fixed finite parameters. The upper bound is $2e-S$ plus the last two terms of (7) and $o_N(1)$ by the grouped network comparison. The entropy lower bound uses the uniform law on the actual screened support, up to $o_N(1)$ by [entropy after transfer](../repeated-sites/information.md#1-a-finite-comparison).

Almost surely the positive-height ports consist of one end per edge. Order the heights decreasingly with ties resolved by any fixed rule. The joint entropy of these first $e$ registers divided by $u$ is at least $(1-n^{-2})(e-\theta)$, by conditioning on a hit and using that one end per edge determines the valid word. Total normalized entropy is at most $e-\theta+\log_Q(1+n^{-2})$. Each successive conditional entropy in these units lies in $[0,1]$. Relative to ideal increments one on the first $e$ positions and zero on the rest, the sum of absolute errors is at most $\theta+2e/n^2+\log_Q(1+n^{-2})$. Multiply by the maximum absolute height, whose normalized expectation is $W$ because of the opposite sites. The ideal normalized price contribution is $2e$, since each edge contributes one absolute standard normal. This proves (7) with no independence requirement on the heights of different edges.

In particular, for a fixed finite palette and fixed finite supplier set, any saving linear in $n$ contradicts (7) under (1). The possibility of repeating labels without losing the lower price is what makes the reduced type count useful.

## 3. Circuits and branching programs

Fix $A\ge1$ with $\log_Q s\le A$, allowing for all reductions. Use the cap $K=\lceil(4A+1)^2\rceil$. Write $a_U$ for the sum of the port site vectors at a set $U$. By the square-root tangent inequality, moving their supplier from zero to $y$ decreases total output length by at least
$$
 \langle a_U,y\rangle-\tfrac12\operatorname{vol}(U)\|y\|^2,         \tag{8}
$$
where volume counts the active ports there. If at most four tree edges leave a moved piece the additional cost is at most $4A\|y\|$. This charge remains valid for disjoint pieces moved simultaneously, by the triangle inequality. If $B(U)>K$ then $\|a_U\|>4A+1$. Moving in this direction by $1/\operatorname{vol}(U)$ saves at least $1/(2\operatorname{vol}(U))$ after the gate costs. Sites of norm at most one make the additional repeated-letter cost at most $2hD_0=o(n)$.

Use [the tree partition](../robust-carving/comparison.md#4-circuits-and-branching-programs) for any fixed sufficiently large $l$. It gives at most $32n/l$ connected clusters of at most $l$ nodes each, with at most three tree edges leaving each cluster. It follows by merging adjacent clusters subject to both caps. In a terminal quotient tree at least half the clusters have degree at most two. Every such cluster of size at most $l/2$ has only neighbours of size above $l/2$, and any large neighbour accounts for at most three of them. Thus at least an eighth are large, giving the count. Use intervals of length $l$ on paths.

In each cluster test its whole set of active clean leaves and all descendant sets internal to the cluster, rooting at its highest node. For a path use the whole interval and its prefixes. Empty tests can be ignored. A test piece has at most four outgoing edges. If any test has $B(U)>K$, call the cluster wide and choose one such piece by a deterministic tie rule. Otherwise call it narrow. All choices depend only on the records at the slots. For fixed $l$ there are finitely many possible $y$ in (8). A linear number of wide clusters is impossible by (7), because each saves at least $1/(2\Delta l)$.

### Peeling small sets

Fix $0<\epsilon<1$. Choose a fixed $l>128K/\epsilon$ and repeatedly remove a nonempty vertex set of size at most $l$ with at most $\epsilon$ times its size in crossing edges in the current graph. Delete these crossing edges. This costs at most $\epsilon n$ edges in total. The remaining graph has expansion greater than $\epsilon$ on sets of size at most $l$.

If the remainder contains at least $\eta n$ vertices on a subsequence for some $\eta>0$, keep just its edges by pinning the others. The fraction $\eta$ could be arbitrarily small. Instead of paying for all $n$ slots in the cluster count, first prune the circuit tree to the active clean slots or take the induced active path. Suppress degree-two chains. The resulting binary tree or path has at most $2n'$ nodes, where $n'$ is the order of the remainder. Use the **original** cap $l$ with at most $32n'/l$ clusters.

Here is the placement on the original type. In the minimal subtree spanning the active slots, suppressed chains can be given the site of one endpoint up to the last edge. Each pays at most the same link charge as the new edge. Assign off-tree vertices to the site of their unique attachment, including any initial stem, as they have no active clean port. For the path use the same rule on intervening intervals. The extra repeat incidences are still bounded by $2hD_0$. The pruning depends on active flags among the records, and introduces no new sites.

Apply [cut resolution](cuts.md) with test size $l$ to the remainder. Each narrow cluster has at most $K/\epsilon$ active clean slots. Together those cover at most $32n'K/(l\epsilon)<n'/4$. At least $n'-h$ active slots are clean. Thus there are linearly many wide clusters, a contradiction. The remainder contains only $o(n)$ vertices, whose incident edges may be deleted.

### Small components with large width

Split each removed set into its connected components. There are only finitely many isomorphism types, since $l$ and $\Delta$ are fixed. If any connected type $F$ of width greater than $K$ occupies a linear number of vertices on a subsequence, keep only those copies of $F$. Label all copies by the same oriented edge names in $F$. Record the role of each vertex in $F$, including enough data for all ports of that role.

Take the pruned tree or path as above. This time the cluster cap $l'$ can be as large a fixed constant as needed. A narrow cluster whose slots cover all roles would give an overlapping hierarchy on $F$ with boundary cap $K$, by [the support inequality and uncrossing lemma](cuts.md#5-uncrossing-supports-of-repeated-copies). Indeed the internal descendant tests restrict to a binary hierarchy after pruning empty nodes. Uncrossing gives a genuine carving layout with the same cap. For paths the prefix test and first occurrences give a genuine linear order. Either conclusion is impossible.

So every narrow cluster misses a role. By connectedness and (5) of the cut proof, a narrow cluster has at most $K|V(F)|$ active slots. Choose $l'>128K|V(F)|$. The same counting and movement contradiction applies. Deleting the edges of all exceptional types therefore costs $o(n)$ for fixed $\epsilon$. Joining the other components by a tree above their roots, or concatenating their orders, preserves the width cap. The cost to attain this fixed cap is at most $\epsilon n+o(n)$ for **every** $\epsilon>0$. It follows that the minimum deletion cost is $o(n)$. The cap itself never depended on $\epsilon$.

## 4. Formulas

Increase $A$ if necessary so the balanced depth bound satisfies $H/u\le A$. Suppose the graph components of order above a fixed power of two $k$ occupy $n'\ge\eta n$ vertices along a subsequence. Keep just these components. Use the exact records of [cut resolution](cuts.md) for size $k$, so every nonempty set of at most $k$ active vertices has $\|a_U\|\ge1$. The reason is that each genuine nonempty level set in (2) is too small to contain a whole component.

Use the [multiscale placement](../robust-carving/comparison.md#5-formulas) on the $B\ge n'-h$ retained clean leaves. Give discarded leaves the site of the leftmost retained leaf in their smallest ancestor subtree meeting the retained leaves. A descendant set with no retained leaves now has width zero. For all others the set of sites is exactly the set of retained sites there. Restrict to the pruned binary tree for constructing the sites. The path address budget is unchanged.

For each $s=1,2,4,\ldots,k/2$ take maximal rooted subtrees of at most $s$ leaves. Greedily collect them into consecutive groups of at most $2s$ leaves, so every group except possibly the last contains at least $s$. No descendant set of at most $s$ leaves is split. Give leaf $v$ the vector
$$
 z_v=\sum_s\frac{s}{k}\frac{a_{U_s(v)}}{\|a_{U_s(v)}\|},
$$
where $U_s(v)$ is its group at scale $s$. All directions exist by the preceding paragraph, $\|z_v\|\le1$, and the set of possible vectors is finite for fixed $k$. Summing the inner products group by group gives
$$
 \sum_v\langle a_v,z_v\rangle\ge B(\log k)/(2k).
$$
For a descendant interval with $l$ retained leaves, all scales $s\ge l$ contribute only a translation. At each smaller scale it meets at most $2+l/s$ groups. By subadditivity of width of sums of lists and the Gaussian maximum estimate,
$$
 W(\{z_v:v\text{ in the interval}\})\le
 \sum_{s<l}\frac{s}{k}\sqrt{4\pi\ln(2+l/s)}
 \le C_* l/k
$$
for an absolute $C_*$. The last estimate sums a geometric sequence times a square root of its index.

Move to $t z_v$ for $0<t\le1$. The shared address charges sum to at most $C_* t A B/k$ by summing their lengths over the retained slots. The quadratic losses in (8) sum to at most $\Delta B t^2/2$. Choose a fixed $k$ with $(\log k)/2>C_* A+1$ and $t=1/(\Delta k)$. The net saving is at least $B/(2\Delta k^2)-o(n)$, contradicting (7). Thus only $o(n)$ vertices are in components of order greater than this cap. Delete their incident edges.

This completes all the necessary conditions of Theorem 1. As usual the fixed positive tolerance follows by contradiction, taking a subsequence with all normalized losses tending to zero if there were no such tolerance. One can choose the cap by the fixed size bound, before considering the fraction of edges that must be deleted. This order of choices is necessary to obtain one cap for the entire sequence.
