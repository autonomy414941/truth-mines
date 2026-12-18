# Reconstruction of simplicial spheres from their facet-ridge graphs

Status: open

## Target

Resolve the Blind–Mani question and Kalai conjecture that a simplicial sphere is determined by its facet-ridge graph. See [Yang, Problem 1.1 and Theorem 1.2](https://arxiv.org/pdf/2401.04220#page=1) and [Ceballos–Doolittle, Section 7](https://arxiv.org/pdf/2206.15461#page=21) for related reconstruction questions.

## Central gap

The graph gives the facets and ridges. Each codimension-two face gives an induced cycle of facets. Recovery of those cycles suffices since a turn determines the vertex correspondence across the shared ridge. Shelling orientations give one sink on each such cycle and bound all competitors, but two arbitrary sphere triangulations need not come with shellings. [Vaseghi](https://doi.org/10.5281/zenodo.24621915) uses cycle packing for shellable codimension-two costars. [Ceballos–Doolittle, Lemma 4](https://arxiv.org/pdf/2206.15461#page=7) detect a wrong cycle through homology of the complementary facet union. The difficult case is a non-shellable competitor even when one reconstruction is polytopal.

## Ruled out

* Argument. The shellable case alone cannot suffice by reduction to shellability of all spheres. [Nonpartitionable spheres](https://github.com/tomato414941/truth-mines/pull/559) in particular cannot be shellable.
* Argument. Recognizing vertex stars in dimension three via planarity, connectivity, regularity and nonseparation alone fails by [Doolittle's counterexample](https://arxiv.org/abs/1809.00662).
* Argument. When the competing reconstruction is balanced and flag, a genuine cycle of length four or six cannot change. An outside facet touches at most one member of a genuine cycle, since it must miss exactly one fixed vertex and its two remaining vertices uniquely specify the member. Write a balanced facet as a tuple ordered by color. A graph step changes one coordinate, consecutive steps have different colors, and any used color occurs at least twice on a cycle. Two colors force a genuine cycle by connectivity of the link. Three colors on a hexagon must occur in the order abcabc since aba would create a chord. This is a hexagon on a binary cube. Its projections onto every pair are full, so flagness fills the two remaining tuples. These outside neighbors each touch three members, impossible. Long cycles remain possible.

## Next

For a constructible sphere, try the binary tree of gluings as a substitute for one shelling order. Every genuine cycle meets the leaves of a descendant cluster in a circular interval by connectedness of links in that cluster. Thus it crosses every tree cut zero or two times. The total crossing count of all cycles at each cut is fixed by the graph. The unsolved step is to force an equally good competitor to respect these intervals, or to deduce a bound on cycle count from the cuts.

## Branch / PR

No submission. Pausing to work on tensor geometry.


## Balanced edge-label rigidity with two unknown colors
**Hand argument, not Lean.** Suppose two balanced simplicial spheres of dimension >=2 have an identified facet-ridge graph and their dual edge colorings agree outside two labels i,j. On each connected component of the i,j subgraph the second coloring either keeps or swaps the two labels. Fix a third label k. Each i,j,k component is the facet-ridge graph of a simplicial two-sphere link, for either sphere; the component is graph-invariant under this restricted recoloring. Its cubic dual is 3-connected planar, so Whitney uniqueness fixes its facial cycles. Any old j,k cycle must therefore still be bicolored; since k stays fixed, all of its j edges either swap or stay together. The swap bit on facets is constant along i,j edges by definition and k edges by the j,k cycle, for each k. Connectivity then gives only a global relabeling. Recovering the vertex classes as components after deleting one edge color shows that the identified graph map is simplicial. If three labels are unknown, the same triple-link argument compares them up to a permutation per component. A four-cycle using one unknown label and one fixed label forces agreement on that unknown label between the adjacent triple-components. Next: find an intrinsic way to identify all but two colors or force compatibility without enough squares. No general or unbalanced result, no PR.


**Barycentric subclass, hand argument.** If one original is the barycentric subdivision of a simplicial sphere and the other is a balanced flag simplicial sphere, a facet-ridge graph isomorphism preserves all genuine codimension-two cycles. In the subdivision the cycles correspond to two omitted ranks. Nonconsecutive omissions give a 4-cycle, and consecutive omissions except the top pair give the six maximal flags of a Boolean three-step interval in cyclic adjacency. Only the top pair can have length above six. The short-cycle rigidity of balanced flag competitors therefore identifies at least all but one turn at every facet. Every remaining cycle is then forced: follow its turn, and at the next facet exactly one as-yet unassigned turn uses the incoming edge. This identifies all remaining cycles in both lifts and determines the vertex matchings. Includes the comparison of two barycentric subdivisions, without a shared color identification hypothesis. No novelty certification, Lean, or submission. Next: try to remove balanced/flag assumptions on the competitor by proving that the special Boolean hexagons are intrinsic without those conditions.

---

[Lean, finite supporting lemma only] On [fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/proof/kalai-hexagon-check/research/kalai-barycentric-rigidity), Hexagon.lean fully checks the six Boolean switch bits under zero monodromy and monochromatic alternating subsequences. The hand proof archived at 7c4ff339 uses automatic balance of the competing sphere (its dual is bipartite), rather than assuming it flag. Translating rank-label transport and link connectivity into a complete checked sphere reconstruction theorem remains open; no PR.

---

[Argument, broader source class] The rank-transport proof at 7c4ff339 works for the order complex of any pure simplicial poset whose order complex is a simplicial sphere. Intervals below each element are Boolean, so every pair of nonconsecutive ranks gives a square (the top swap uses thinness of the order complex) and consecutive non-top ranks give the same Boolean hexagons. The competing simplicial sphere is not assumed to be an order complex, flag, or equipped with the original rank coloring. This strictly enlarges the ordinary barycentric subdivision source class: doubly gluing a tetrahedron along its whole boundary gives a regular CW sphere whose order complex has balanced class sizes (4,6,4,2). A balanced coloring is forced up to renaming by adjacent facets, and no simplicial 3-sphere has a rank with just two faces. This example is itself polytopal, so it is only a witness to the difference between the two subdivision classes. Ceballos--Doolittle (2025) prove reconstruction within spherical subword complexes and explicitly ask in Question 7.4 about comparison to spheres outside their class. Independent novelty review and the full Lean bridge from spheres to the color-transport model remain open. The Lean local one-change lemma is archived at dc3536b10; no PR.

---

[Argument, non-simplicial cells] The interior-rank edges need a Boolean hexagon with some adjacent interior rank, not with both neighboring ranks. In dimension d>=3 the pairs (1,2),...,(d-2,d-1) cover all interior ranks 1,...,d-1; every such interval has nonempty lower endpoint and bounded upper endpoint. It is therefore enough that face intervals with nonempty lower endpoint inside any maximal cell be Boolean. All regular CW spheres with the face posets of simple polytopes as maximal-cell closures satisfy this, including cubical spheres. Rank-two thinness, including across a top ridge, supplies the nonconsecutive commuting squares. Thus their order complexes may be used as the reconstructible source against arbitrary simplicial spheres, assuming the same balance and link-connectivity steps; dimension two is covered by Whitney. This eliminates lack of rank transport for this extended family but does not address general spherical triangulations. Argument only; no full Lean theorem or PR.

---

[Argument, transport of missing local witnesses] A rank-i switch bit is equal on opposite edges of any nonconsecutive i,j square. The monodromy equation is s_i^a s_j^b s_i^c s_j^d=1 for two distinct transpositions (a boundary label allows only the identity). Permutation sign rules out odd length; two different transpositions cannot cancel in length two, and length four uses all bits. Thus a=c and b=d. A single fixed edge per component of the opposite-edge transports suffices, rather than one hexagon for every edge. In dimension three this gives an explicit nonsimple-cell extension: for every vertex-in-2-face incidence some incident 3-cell is simple at that vertex; for every edge-in-3-cell incidence some endpoint is simple in that cell. These conditions provide a hexagon in each transport component: rank one transports across a top swap, rank two across an endpoint swap. This allows the boundary of a 4-pyramid over a square pyramid, where the two square-pyramid cells have distinct nonsimple apices; the example is polytopal and only witnesses strictness of the cell hypothesis. The reconstruction outside this source family remains open; no full Lean check or PR.
