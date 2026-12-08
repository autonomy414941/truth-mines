# Total coloring with prescribed base colors and one-factorizations of independent blowups

Replace each vertex \(v\) of a finite simple graph \(G\) by an independent set of \(b_v\) vertices, and each edge \(uv\) by all \(b_ub_v\) edges between the two sets. Write \(G[\mathbf b]\) for this graph, \(G(t)\) if all \(b_v=t\), and
\[
 d_v=\sum_{u\sim v} b_u,\qquad D=\max_v d_v.
\]
All multiplicities are positive integers. An empty graph can be colored vacuously. A **block list** assigns a finite set of permitted colors \(L_{uv}\) to each base edge. Every edge in its complete bipartite block receives the same list. A total coloring is proper on vertices and on edges, and each edge differs from both endpoints.

**Theorem 1 (even multiplicities).** If every \(b_v\) is even, every block-list assignment of size at least \(D\) admits a proper edge coloring of \(G[\mathbf b]\). Every proper precoloring of \(G\) from a palette of \(D+2\) colors extends to a total coloring of the blowup using that palette, with each fiber retaining its base vertex's color. In particular all double graphs \(G(2)\) satisfy the Behzad–Vizing bound for arbitrary base graphs.

**Theorem 2 (sharp regular threshold).** Fix integers \(r,t\ge1\). The following are equivalent.

1. Every connected, even-order, \(r\)-regular simple graph \(G\) has a proper edge coloring of \(G(t)\) from every assignment of block lists of size \(rt\).
2. Every such \(G(t)\) has a one-factorization.
3. Either \(t\) is even or \(t\gcd(r,2)\ge r\).

In the positive range every proper base vertex precoloring from \(rt+2\) colors extends to a total coloring as in Theorem 1. In the negative range one may even choose a base with a perfect matching. These thresholds concern a guarantee over **all** bases for the edge-list and factorization conclusions. The cut examples do not refute total coloring with two extra colors.

Two consequences answer the questions at the end of Truszczyński's paper. For every cubic base \(G\) and every \(t>1\), the graph \(G(t)\) is one-factorable (each connected cubic component has even order). The proposed converse from a single perfect matching to a one-factorization fails already for a connected 5-regular base on 14 vertices with \(t=3\). [Truszczyński (1983), p. 759](https://doi.org/10.1515/dema-1983-0318)

## Reusable core and next barrier

* **Reusable verified machinery.** The [Lean formalization](../../TruthMines/TotalColoringIndependentBlowups/README.md) covers the transfer, detachment and both main theorems. (1) The bipartite-multigraph transfer plus balanced-detachment reduction (Galvin's list-coloring theorem + König's line-coloring theorem + Bahmanian–Rodger balanced detachment), converting any slot-balanced bipartite multigraph of maximum degree at most \(D\) into both a block-list \(D\)-edge-coloring and a prescribed-base-vertex \((D+2)\)-total-coloring of \(G[\mathbf b]\); (2) the even-order \(r\)-regular imbalance orientation and half-integral Euler correction for odd \(t\) with \(t\gcd(r,2)\ge r\); (3) the explicit two-lobe odd-cut obstruction family (retaining a base perfect matching) for all odd \(t\) with \(t\gcd(r,2)<r\); and (4) the stdlib-only constructive (`verify.py`) and independent CSP (`independent.py`) verifiers.
* **Exact remaining barrier / next rung.** The general Behzad–Vizing Total Coloring Conjecture for arbitrary graphs (\(\Delta\ge 7\), or tightening Molloy–Reed's \(\Delta+10^{26}\) additive constant) remains open. On independent blowups specifically, the next rungs are: (i) non-block list edge-coloring where lists vary independently *inside* complete bipartite blocks \(K_{b_u,b_v}\); (ii) total \((rt+2)\)-colorability of \(G(t)\) in the odd-cut regime \(t\gcd(r,2)<r\) (where 1-factorization fails, but two extra colors are not blocked by the odd cut); and (iii) an independent high-RAM full-kernel replay of Wu–Peng v2 (`doi:10.5281/zenodo.24879538`).

## Transfer from a bipartite multigraph

A *slot* is a vertex labeled by its owner \(v\). Suppose a bipartite multigraph \(H\) of maximum degree at most \(D\) has exactly \(b_v\) slots of each owner, in total across both sides. For each base edge \(uv\) require exactly \(b_u b_v\) edges of \(H\) between slots owned by \(u,v\), and allow no other edges. We claim that every block-list assignment of size \(D\) colors the edges of the blowup. One can shorten longer lists arbitrarily.

First color \(H\) from the lists attached to its owner pairs by Galvin's bipartite multigraph theorem. For completeness, take a reference proper edge coloring with ranks \(0,\ldots,D-1\) by König's line-coloring theorem. At left endpoints prefer smaller rank, at right endpoints larger rank. Each edge has at most \(D-1\) distinct more-preferred rivals over its two endpoints. Process each list color once. On the still uncolored edges permitting that color, take a stable matching under these preferences and give its edges that color. Such a matching exists even with parallel edges as distinct contracts: free left vertices propose in preference order and each right vertex keeps its favorite proposal so far. Each rejection permanently removes a proposal, and any unselected edge has an endpoint with a preferred partner at termination. Each time an edge misses a permitted color a more-preferred rival therefore leaves. Different misses require different rivals. No edge can miss \(D\) colors. König's theorem here also follows by padding a bipartite multigraph with isolated vertices and extra edges to a balanced \(D\)-regular one, then removing perfect matchings by Hall's theorem. The edgeless case needs no ranks. [Galvin, *The list chromatic index of a bipartite multigraph* (1995)](https://kostochk.web.illinois.edu/math581/galvin.pdf)

Merge all slots of each owner, retaining edge colors and multiplicities. Each hue now occurs at most \(b_v\) times at \(v\). Split the owners, one at a time, as follows. When splitting \(v\), put its edges into bins by their opposite endpoint. The bin at an unsplit neighbor \(w\) contains \(b_v b_w\) edges. A bin at a single copy of a split neighbor contains \(b_v\). Partition each bin arbitrarily into groups of size \(b_v\). Make an auxiliary bipartite multigraph with a left vertex per group, a right vertex per hue, and one edge from the group to the hue of each original incidence. Its maximum degree is at most \(b_v\), so König gives a proper coloring by copy indices \(1,\ldots,b_v\). Move each incidence to the corresponding copy of \(v\), **retaining its original hue**. Every group sends one incidence to each copy. A hue sends at most one. This establishes the stated bin sizes for the next split, maintains properness at previously split copies, and does not change the hues incident to unsplit owners. At the end each desired pair of copies has exactly one edge, properly colored from its block list. This argument is a special case of balanced detachment. [Bahmanian–Rodger, Theorem 3.1](https://arxiv.org/abs/1710.03836)

If only some base vertices have prescribed colors, complete the proper coloring greedily. Each vertex has at most \(\Delta(G)\le D\) neighbors. Delete both endpoint colors from each edge's palette. The remaining block lists have size \(D\). The resulting edge coloring respects every prescribed vertex.

## Even fibers

Put \(b_v/2\) slots of each owner on each side. For each ordered adjacent pair \(u,v\), join every left slot of \(u\) to every right slot of \(v\) by two parallel edges. Both orders together contribute exactly \(b_u b_v\) edges. Each slot owned by \(v\) has degree \(d_v\). The transfer proves Theorem 1. This includes highly nonuniform sizes and bases of unbounded chromatic number.

The additive two in the total-coloring conclusion is sharp on this family. Take \(K_{t,t}=K_2(t)\) with even \(t\). In a hypothetical total \((t+1)\)-coloring, for any hue the number of vertices of that hue on either side equals \(t\) minus the size of its edge matching. The two vertex counts are equal, yet a hue used on one side is forbidden everywhere on the other. This would leave every vertex uncolored.

## Odd multiplicity and regular bases

For odd \(t\) write \(g=\gcd(r,2)\), and suppose \(tg\ge r\). Orient \(G\) so that at each vertex the outdegree minus indegree is \(g s_v\) for some \(s_v\in\{-1,1\}\).

* For odd \(r\), join one extra vertex to every vertex. All degrees are even. Orient an Euler circuit and delete the extra vertex. Each original vertex loses one incoming or one outgoing edge.
* For even \(r\), follow an oriented Euler circuit. Mark one departure occurrence of each vertex. The number of marks is even. Read them cyclically and reverse the subtrails from mark 1 to 2, from 3 to 4, and so on. Their edges are disjoint. Each internal occurrence contributes zero change in imbalance, including visits to vertices marked elsewhere. Each marked endpoint changes by exactly \(2\) in absolute value.

Replace each oriented edge by \(a=(t^2+tr/g)/2\) arcs in its forward direction and \(b=(t^2-tr/g)/2\) in the reverse direction, initially allowing half-integers. These quantities are nonnegative. If they are half-integers, \(r/g\) is even, hence \(r\) is even. Independently orient an Euler circuit of the original graph and add \(1/2\) along it and subtract \(1/2\) in the reverse direction on each edge. Both original weights were at least \(1/2\). This makes the counts integers, keeps \(t^2\) copies per edge, and preserves every vertex's total outgoing and incoming weights.

At vertex \(v\) the outgoing weight is
\[
 \tfrac r2(a+b)+\tfrac{g s_v}2(a-b)
    = rt\,(t+s_v)/2.
\]
The incoming weight is \(rt(t-s_v)/2\). Group outgoing arc ends arbitrarily into \((t+s_v)/2\) left slots of size \(rt\), incoming ends into \((t-s_v)/2\) right slots of size \(rt\). Each arc joins its assigned left and right slots. This is the bipartite multigraph of the transfer lemma, with \(t\) slots per owner. A zero slot count on one side is allowed. Thus (3) implies (1), also for even \(t\) by Theorem 1. Using identical lists gives (2) since each color meets every vertex of an \(rt\)-regular graph exactly once.

### A perfect matching without a factorization

Suppose \(t\) is odd and \(gt<r\). We construct two isomorphic odd-order lobes with exactly \(g\) edges between them.

* For odd \(r\ge3\), start each lobe with \(K_{r+2}\). Choose three distinct vertices \(z,u,v\), delete \(zu,zv\), and delete a perfect matching on the remaining \(r-1\) vertices. Join the two copies of \(z\). Only \(z\) had a degree deficit, of one. Within a lobe with \(z\) removed, a perfect matching exists: on the remaining even number \(r+1\ge4\) of vertices, the deleted edges form a matching. Extend that forbidden matching to a pairing. In the cyclic ordering \(x_1,y_1,\ldots,x_k,y_k\) of its pairs, use \(y_i x_{i+1}\) cyclically instead. Together with the bridge these matchings cover the base.
* For even \(r\ge4\), start each lobe with \(K_{r+1}-uv\). Join the two copies of \(u\) and the two copies of \(v\) across the lobes. Match the two copies of \(u\) across and pair up the remaining \(r\) vertices of each lobe, which induce a clique.

These bases are simple, connected, \(r\)-regular and even-order. A base perfect matching lifts to the blowup by matching equal copy indices. The copies of one lobe form an odd set with just \(gt^2\) outgoing edges. Each perfect matching uses at least one of those edges, so a decomposition into \(rt\) perfect matchings would need \(rt\le gt^2\), contrary to hypothesis. This gives (2) implies (3). For \(r=5,t=3\), a 21-vertex shore has nine outgoing edges for fifteen required factors. The obstruction concerns decomposition even in the presence of a perfect matching.

## Extension to irregular bases

Let \(G\) be connected with maximum degree \(r\ge1\). In the positive range of Theorem 2, the block-list and total precoloring conclusions also hold whenever \(G\) has a vertex of degree less than \(r\). Take two disjoint copies of \(G\) and join each deficient vertex to its twin. The new graph is simple and connected, its maximum degree is \(r\), and its largest degree deficit decreases by one. Repeating this operation produces a connected \(r\)-regular graph of even order containing \(G\) as an induced subgraph. Extend the given block lists arbitrarily to the added edges, use Theorem 2, and restrict to \(G(t)\). For a prescribed base vertex coloring, apply the list result after deleting the two endpoint colors on the original blocks. An \(r\)-regular component of odd order really does prevent the common-list conclusion when \(t\) is odd: a regular graph of positive degree on an odd number of vertices admits no one-factorization.

## Prior work and scope

Mohar and Pisanski proved ordinary one-factorability for several cases, including a cubic base and an even multiplier. Mohar, Pisanski and Shawe-Taylor also studied regular products in the proceedings of the 1981 Eger colloquium. Truszczyński's 1983 theorem gives a **single** perfect matching under the same sufficient numerical thresholds and exhibits graphs without any perfect matching outside them. His two final questions concern a factorization. Our transfer gives the entire factorization and block-list extension in the positive range. Our two-lobe examples retain a perfect matching throughout the negative range. [Mohar–Pisanski (1983)](https://geodesic.mathdoc.fr/item/PIM_1983_N_S_33_47_a21/), [Truszczyński (1983)](https://doi.org/10.1515/dema-1983-0318), [Mohar's bibliography, *Edge-coloring of composite regular graphs*, pp. 591–600](https://www.sfu.ca/~mohar/Bibsci1.html)

Himelwright, Wallis and Williamson explicitly exclude an edgeless second factor of odd order in their sufficient composition theorem. Pisanski, Shawe-Taylor and Mohar also obtain a factorization when the base is already one-factorable. The negative examples here have bases with a perfect matching. [Himelwright–Wallis–Williamson (1982)](https://doi.org/10.1002/jgt.3190060108), [Pisanski–Shawe-Taylor–Mohar (1983)](https://eprints.soton.ac.uk/259862/1/1FactorisationOfTheCompositionOfRegularGraphs.pdf)

Tian and Chen recall an ordinary edge-coloring theorem for uniform even-order class 1 fibers (Theorem 1.7). Their Corollary 3.3 and Theorem 3.6 also treat regular class 1 fibers. Their introduction assumes connected graphs, and every positive-degree regular class 1 fiber has even order, since each color is a perfect matching. Extending the latter conclusions to odd edgeless fibers under the convention that their chromatic index is zero would fail by the 42-vertex example above. [Tian–Chen (2024), §§1 and 3](https://www.aimspress.com/aimspress-data/math/2024/6/PDF/math-09-06-774.pdf)

For total coloring of the double graph, Vignesh–Geetha–Somasundaram's Theorem 8 assumes the base satisfies the total coloring conjecture and gives additional information by type. Theorem 1 removes the assumption on the base and allows the vertex colors to be prescribed. It proves a structural case of total coloring, without changing the universal additive constant for arbitrary graphs. Block lists allow different palettes on different complete bipartite blocks. Independent changes to the lists inside a block are outside the statement. [Vignesh–Geetha–Somasundaram (2018), §4](https://www.mdpi.com/1999-4893/11/10/161)

Sandhiya, Geetha and Somasundaram treat other lexicographic total-coloring cases. Their Theorem 1 has complete fibers and a type I base. Theorem 3 permits a bipartite base and a total-colorable second factor. [Sandhiya–Geetha–Somasundaram (2024), Theorems 1 and 3](https://doi.org/10.22049/cco.2022.27736.1333)

## Verification

Run the constructive replay and the independent finite controls with Python's standard library.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```
