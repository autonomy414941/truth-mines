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
* Computation. Local star recognition stays false in small cases even with nonseparation. Call a facet set H a candidate star if it is connected in the facet-ridge graph G, every member has exactly three neighbours in H, and G - H is connected (every vertex star of a closed 3-manifold competitor has these properties). Candidates that are not vertex stars occur in 744 of the 249,015 ten-vertex 3-manifolds of Lutz's census and in none with at most nine vertices; they are planar and 3-connected. For surfaces the analogous peripheral-cycle test is exact for every 2-sphere (Tutte) and fails for every non-sphere surface with at most nine vertices. Rigidity seen below is therefore a global exact-cover phenomenon.
* Computation. Transferring surface pairs to dimension three by products or thickenings: any triangulation of prisms over triangles records the surface's vertex structure in the dual graph, and staircase products of the Ceballos–Doolittle torus pair already have non-isomorphic graphs. Joins and suspensions transfer pairs but create singular vertices.

## Next

For a constructible sphere, try the binary tree of gluings as a substitute for one shelling order. Every genuine cycle meets the leaves of a descendant cluster in a circular interval by connectedness of links in that cluster. Thus it crosses every tree cut zero or two times. The total crossing count of all cycles at each cut is fixed by the graph. The unsolved step is to force an equally good competitor to respect these intervals, or to deduce a bound on cycle count from the cuts.

For manifold competitors (see the section at the end): find any closed 3-manifold K whose facet-ridge graph G has [Aut G : Aut K] > 1; Ceballos–Doolittle's Strategy 6.1 (subdivide a facet F in one copy and its image in the other) would then very likely give a non-isomorphic pair. A promising source is a 3-manifold V with boundary whose dual-graph automorphism acts on boundary triangles as a simplicial automorphism γ of the boundary that does not extend to V; gluing by φ and by φγ gives two closed manifolds with one graph, possibly of different topology. Gluings of two rings of tetrahedra have at most ten vertices by the lower bound theorem and are already covered by the census. Second, run the competitor search to completion on dual graphs of girth at least 5 (the RP^3 quotient of the 600-cell, A15 tori); short edge links are rigid, so these are the least biased tests. Third, find a manifold-specific lower bound f_0(K) >= f_0(S) for competitors of shellable spheres, which by the reduction below would settle Kalai's conjecture for them against all closed 3-manifolds.

## Branch / PR

No submission. Experiment scripts and the census summary are on [fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/research/kalai-manifold-competitors/research/kalai-manifold-competitors).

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

---

[Argument, extra dimension-three transport] At a fixed vertex v of a regular polyhedral 3-sphere, the potential rank-one switch bits on incidences (v,F) indexed by 2-faces F are a mod-two cocycle on the spherical link of v: its faces are the vertex sections of 3-cells and each alternating (1,2) monodromy has even rank-one switching parity. Hence the bits are differences of a Boolean potential on incident original edges. No singleton among colours in the (1,2) walk implies no singleton among these Boolean potentials around any link face. This is insufficient alone: a cube link has a nonconstant bipartition with two vertices of each Boolean value on every face. There is an additional constraint coupling different links: if F is a quadrilateral, its (0,1) octagon has four rank-zero edge colours, controlled by the successive partial sums of four rank-one bits. No singleton forces even parity of those four states. Together with zero monodromy this says the switch bits at opposite vertices of F coincide. Thus triangular-face or simple-vertex zero seeds propagate across quadrilateral diagonals, in addition to square opposite-edge transport. No unrestricted reconstruction claim; the existing Lean incidence endpoint is archived at 24d906d13.

---

[Argument and finite exact enumeration, global obstruction to colour-only tests] In the rectified 4-cube, use integer vertices given by permutations of (0,+/-1,+/-1,+/-1). Facets are the eight fixed signed coordinate planes (cuboctahedra) and the sixteen signed coordinate sums equal to three (tetrahedra). Every edge joins two midpoint vertices from edges meeting at a unique original tesseract corner. At a flag, swap ranks 0 and 2 exactly when that corner has odd parity. Rank-one transitions change the bit precisely at square 2-faces, and rank 0,2,3 transitions leave the underlying edge fixed. Therefore this gives a proper four-edge-coloring of the same dual graph; the alternating rank-two closure and no-singleton tests do not force it to be the standard coloring. It is not a counterexample to reconstruction: exact coordinate enumeration (1152 flags and 2304 adjacencies) gives colour-deleted component counts 40,96,40,24 and no duplicate reconstructed facets, but after deleting vertex colour 1 there are 96 ridges contained in four facets, alongside 384 ordinary degree-two ridges. The other three missing-colour classes each have 576 degree-two ridges. Hence separately imposing ridge thinness on the reconstructed facet tuples is a substantive constraint absent from the transport and monodromy tests. Next: explain the fourfold ridge geometrically and determine whether thinness forces remaining switch bits to vanish in dimension three. No PR or full Lean verification.

---

[Argument and exact local check] The fourfold ridge in the rectified-cube alternative colouring is already forced within one cuboctahedral cell. On an alternating (1,2) octagon around a vertex, let the four rank-one switch bits be (1,0,1,0) and all rank-two switch bits zero. The two switched rank-one edges, each now of colour 1, are connected to each other by the two arcs through unswitched rank-one edges. One arc uses only new colours {0,1}, the other only {1,2}, since the rank-two colour changes between arcs exactly at the switched edges. Both avoid colour 3. Consequently the four distinct flags on the two switched edges have the same vertices of colours 0,2,3. In a candidate simplicial sphere this would contradict ridge thinness. Integer enumeration confined to the 96 flags of one cell detects 12 fourfold reconstructed pairs. This gives an explicit local forbidden pattern beyond monodromy, not a general thinness theorem. The next case is when rank-two switches also occur on the octagon.

---

[Consequence of the verified octagon test] A quadrilateral (0,1) cycle has no rank-zero switching (endpoint rank). Thus thinness forces the four rank-one bits to be all zero or all one: the alternating two-switch case is forbidden. This couples every vertex link incident to one quadrilateral, not just opposite vertices. Dually a (2,3) octagon around an original edge of cell-degree four forces all its rank-two bits to agree, because rank three cannot switch. The two-sided (1,2) cycle admits 16 bit pairs before thinness, and eight are excluded by identical triples on four flags, as checked in [the exact small checker](https://github.com/autonomy414941/truth-mines/tree/d06d9261a/research/kalai-barycentric-rigidity). Every remaining nonzero pair has some rank switching on all four edges. This is a constraint toward global rank recovery, not a proof that the remaining patterns vanish.

---

[Argument, arbitrary cycle lengths and planar elimination] In an alternating residue cycle where only one rank can switch, exactly two switches are impossible in a thin simplicial competitor. The other rank's edge colours split into two runs. The two switching edges at the run boundaries share one reconstructed coordinate via each of the complementary runs and share all other relevant coordinates, forcing four distinct facets on one ridge. Thus each nonempty switch set on such a residue cycle has size at least four. In a polyhedral 3-cell with no rank-two switches, draw the active rank-one (vertex,2-face) incidences as an edge subgraph of the simple planar bipartite radial graph of the cell boundary. At either endpoint the degree counts switches on a one-sided residue cycle, hence is zero or at least four. Euler's bipartite planar edge bound excludes every nonempty active component. Dually, on a vertex link with no rank-one switches, its rank-two switches vanish. Therefore a global nonstandard thin reconstruction in this class must involve coupled active families of both ranks, not just a single-rank change. This directly removes the one-rank obstruction for arbitrary polygon sizes; coupled switch patterns remain open. No full Lean check or PR.

---

[Argument, mixed-switch core] In a 3-cell with some active rank-one switch, use its bipartite radial subgraph of active incidences. Every non-isolated face vertex has degree at least four, and degrees on the original-vertex side are positive and even. For each nonempty component Euler gives sum(4-degree)>=8. Therefore at least four original vertices have degree two. At each such vertex the (1,2) cycle must also carry a rank-two switch, otherwise the one-sided two-switch ridge obstruction applies. Dually, a vertex whose link has an active rank-two switch lies in at least four 3-cells with mixed activity. The graph of mixed (vertex,3-cell) corners therefore has minimum degree four if nonempty. This gives a pruning obstruction: every mixed corner lies in the 4-core of the full vertex-cell incidence graph; if empty, no nonstandard switch can survive. General incidence graphs need not be planar or have empty 4-core. The argument does not rule out mixed cores.

---

[Argument using the verified octagon] If each vertex-in-cell corner has valence at most four, mixed activity can occur only at valence four. The exact octagon test excludes (2,2) switching counts there. Thus a mixed corner with rank-one count two cannot also pay a rank-two count-two demand. The two Euler arguments require at least four distinct count-two corners per active cell and per active vertex, with demands at opposite sides disjoint. Every nonempty mixed component must then satisfy |E|>=4|V|, not merely minimum degree four. Hence a full corner incidence graph of maximum average degree below eight excludes this mixed obstruction in the valence-at-most-four class. The unrestricted question and higher-valence mixed cases are not settled.

---

[Argument and exact enumeration, two-by-two mixed switches] If each rank switches twice in an alternating corner cycle, thinness forces the pairs of switches to interlace in cyclic order. Otherwise the two rank-one switches have the same edge colour; the arc with no rank-two switch avoids the other rank-one colour, and the two complementary arcs each avoid one of the two rank-two colours. The four boundary flags therefore share a ridge. Additional exact enumeration through valence seven tested positions of two switches in each rank and computed deleted-colour reachability. At valence 4, 5, 6, 7 the numbers passing the no-singleton condition were 4, 25, 81, 196; of these 4, 25, 78, 182 force a thick ridge. At valence six, switches at zero-based positions {0,3} and {1,4} give colour word 101030323212, a surviving local pattern. Thus the earlier density obstruction |E|>=4|V| extends from valence at most 4 to at most 5, but this local test cannot extend it to 6. No sphere realization of any surviving pattern is claimed.

---

[Argument, global variables for dimension three] After normalizing at a base flag, the incident colour permutation at every flag is a product of powers of the commuting transpositions (0,2) and (1,3). The first exponent changes only across a rank-one edge and is therefore constant on the star of each original 1-cell e (flag connectivity after deleting rank one); the second is similarly constant for each original 2-cell F. Thus any competing labelling must have the form p(e),q(F), two Boolean assignments to the original middle ranks, rather than independent choices per flag. For a given pair compute the whole candidate by recolouring every adjacency, taking components after deleting each colour, and rejecting duplicate facets, graph mismatches, or ridges of degree other than two before inspecting spherical links. This reduces global searches for surviving mixed patterns to explicit cell-incidence constraints. Not a general reconstruction argument or a sphere realization.

---

[Argument, global transport through triangular residues] An original edge of cell-degree exactly three gives a (2,3) hexagon. The hexagon obstruction fixes every rank-two switch there, hence all original 2-faces incident to that edge have the same q value. Therefore if the graph of 2-faces joined across cell-degree-three original edges is connected, q is globally constant. The one-sided radial-graph argument then forces p constant. Dually, if the graph of original edges joined by co-occurrence in triangular 2-faces is connected, (0,1) hexagons force p constant first and q follows. Either graph condition gives reconstruction with the prior balance/link hypotheses, even where the vertex-cell mixed-core bound alone cannot. This is a hand extension, not a proof of reconstruction for arbitrary polyhedral spheres and not fully Lean checked.

---

## Manifold competitors: census evidence and surfaces

[Computation, not Lean] Method. A competitor of a pure d-pseudomanifold S is a labelling of the d+1 corners of each facet node of G such that across each dual edge the d shared corners carry equal label sets and the two opposite corners differ, and non-adjacent facets share at most d-1 labels. An incremental SAT search (CaDiCaL) with value-precedence symmetry breaking enumerates all of them. The label bound is the lower bound theorem, f_d >= d f_0 - (d+2)(d-1) for closed manifolds, so competitors with any number of vertices are covered. A manifold mode adds lazy cuts making every vertex star connected in G, then checks that links are spheres. Positive control: on the Ceballos–Doolittle torus it recovers their second torus and the index-4 extra graph automorphisms.

[Computation] No closed-manifold competitor was found in any of the following.
* All 1,344 closed 3-manifolds with at most 9 vertices and all 249,015 with 10 vertices (Lutz). Fifteen 9-vertex and 3,393 ten-vertex 3-spheres do have pseudomanifold competitors, all non-isomorphic. At 9 vertices each one merges two vertices of S. In a random sample of 5,000 ten-vertex spheres, all 74 competitors of the 69 affected spheres have exactly f_0(S) - 1 vertices. In 72 of them the merged vertex's link is two 2-spheres pinched at a common neighbour; in 2 it is two disjoint 2-spheres. In both cases the vertex star is disconnected in G. A complete rerun allowing only competitors whose vertex stars are connected in G found none among all 249,225 3-spheres with at most 10 vertices. So every competitor of a census sphere has a vertex whose star is disconnected in G.
* Independently, nauty canonical forms show that the facet-ridge graphs of these 250,359 manifolds are pairwise non-isomorphic.
* Knotted trefoil spheres (single, double, triple) and the Barnette sphere. The Poincaré homology sphere (16 vertices). The suspension and double suspension of the trefoil sphere. The 18-vertex non-PL 5-sphere, unique even among all complexes.
* All 196 vertex-transitive spheres and all 215 vertex-transitive non-sphere manifolds of dimensions 3–6 in Lutz's lists. For these, |Aut G| = |Aut M|.
* 3,371 Freudenthal quotients of R^3 (3-tori with 15–30 vertices), where |Aut G| = |Aut T| in every case.
* Random bistellar descendants: 4,722 of the knotted trefoil spheres (56–122 facets; the walks keep the knotted triangles, so these stay non-shellable), 11,684 of the boundary of the 4-simplex (40–90 facets), and 196 of RP^3, L(3,1) and (S^2 x S^1)#(S^2 x S^1).
* Graph-first enumeration of all closed 3-manifolds with a given dual graph:
  * Torus grids C_a x C_b with 3 <= a <= b <= 7 each carry exactly one, the join of two polygons.
  * The 52 connected circulants C_n(s,t) with n <= 44 that occur each carry exactly one.
  * Among 82 sampled Cayley graphs of permutation groups of order at most 160, the three carrying a closed 3-manifold carry exactly one each, with index 1. The extra automorphisms seen (index 2 and 4) occur only on non-manifold pseudomanifolds with connected vertex stars; one of them has RP^2 links.

Ceballos–Doolittle (Section 7) write that they know no pair of k-manifolds with a common facet-ridge graph for k > 2 and expect that this "is likely due to a lack of searching". This search makes the opposite alternative, reconstruction of 3-manifolds among 3-manifolds, look much less crazy. It is evidence, not a theorem.

[Computation, independently rechecked] Surfaces behave differently. Among the 43,138 triangulated surfaces with at most 10 vertices there are 37,375 graph classes, 4,477 non-isomorphic collisions, and 616 collisions between different surfaces. This answers their Question 7.5 ("two simplicial complexes with the same facet-ridge graph whose realizations are different manifolds") affirmatively in dimension 2. In each pair below, facet i of the first is adjacent to facet j exactly when the same holds in the second.
* An 8-vertex torus and an 8-vertex Klein bottle: 012 013 024 035 045 125 134 146 156 246 257 267 347 356 367 457 and 045 035 024 013 012 456 357 347 346 247 256 267 157 136 167 125.
* A 9-vertex torus and a 10-vertex projective plane (Euler characteristic 0 versus 1): 012 013 024 034 125 136 145 147 167 235 237 248 278 347 356 458 567 578 and 024 034 012 013 246 349 268 368 389 467 167 125 157 136 479 258 789 578.

Not proposed for merge. This is a census lookup answering a closing question, and the question stays open for d >= 3.

[Argument] Question 7.6 is negative in dimension 2. Let K be a closed simplicial surface sharing its facet-ridge graph with a 2-sphere S. Each vertex star of K is an induced cycle of G, since two triangles through x meeting in an edge without x coincide. It is non-separating, since removing an open vertex star from a connected closed surface leaves a connected surface with boundary, which is strongly connected. By Tutte, the induced non-separating cycles of the 3-connected planar graph G are its faces. So every star of K is a vertex star of S, and counting the three stars through each node gives K = S.

[Argument] Shellable spheres admit only competitors with fewer faces. Let S be a shellable simplicial (d-1)-sphere. Let K be any pure complex identified with S along G whose face costars induce connected subgraphs (true for closed manifolds and normal pseudomanifolds). Take any acyclic orientation O of G. Send each j-face of K to a sink u of its costar together with the d-j costar edges at u, all of which point into u. This map is injective, so f_j(K) <= sum_u binom(indeg_O(u), d-j) for every j. A shelling orientation of S attains f_j(S), so f_j(K) <= f_j(S) for all j. If f(K) = f(S), every orientation minimizing f^O (Yang, Proposition 3.4) gives each costar of K a unique sink. Then K's costar families are compatible star-like k-systems in Yang's sense, and his Section 5 argument identifies them with S's costars, so K = S. Hence, for shellable S, Kalai's conjecture and its version against arbitrary closed-manifold competitors are equivalent to excluding competitors with strictly fewer faces. For closed 3-manifolds f = 1 + 2 f_0 + 4 f_3, so this means strictly fewer vertices. The singular competitors found in the census are of exactly this kind (one vertex fewer), so the exclusion must use the manifold condition. Open: a manifold-specific lower bound on f_0(K).

[Argument, identities numerically rechecked] The excess must spread evenly. Let K be a closed 3-manifold sharing its facet-ridge graph with a shellable 3-sphere S, and let O be any shelling orientation of S. Write A, B, C for the excess numbers of sinks of vertex stars, sources of vertex stars, and sinks of edge-link cycles of K:
* A = sum over vertices x of K of (#sinks of star(x) - 1);
* B = the same sum with sources;
* C = sum over edges e of K of (#sinks on the cycle of e - 1).

Three facts give the result.
* The star of x induces a planar cubic graph, dual to the link sphere, whose faces are the edge cycles at x. The switch formula for acyclic orientations of plane graphs gives A + B = 2C. This step uses that the links are spheres.
* The alternating count over pairs (u, A ⊆ in(u)) gives C - A = #sources - #sinks of O, which is 0.
* The sink count above gives f(S) - f(K) = A + C.

Hence f_0(S) - f_0(K) = A = B = C for every shelling orientation of S simultaneously. Both identities were checked on 1,000 random orientations of census manifolds. The singular competitors are not covered: a vertex whose star splits into two components of G picks up an extra -2 in the switch formula.

[Argument, numerically rechecked] Short edge links are determined by the graph. In any pure 3-complex with connected edge links whose facet-ridge graph is G, triangles of G are exactly the links of degree-3 edges and induced 4-cycles are exactly the links of degree-4 edges.

Proof for 4-cycles. Let the cycle be u1 u2 u3 u4, with u1 = abcq and u2 = abcp. Then u3 must drop one of a, b, c (otherwise the ridge abc lies in three facets); say u3 = abpr, with r ≠ q because u1 u3 is not a chord. Adjacency to both u1 and u3 without a chord to u2 forces u4 = abqr. So all four facets contain ab and form its whole link.

This matched all 1,500 sampled ten-vertex manifolds. Consequently every manifold competitor shares, as facet cycles, all edges of degree at most 4. Small triangulations are full of such edges, so the census is biased toward rigidity. Triangulations with all edge degrees at least 5 (dual graph of girth at least 5) are the natural place to look next.

[Computation] Girth-five and other larger families.
* The 600-cell and its antipodal RP^3 quotient (60 vertices, all edges of degree 5) have |Aut G| = |Aut M| = 14,400 and 7,200.
* Seven 3-torus quotients of the A15 tetrahedrally close-packed Delaunay triangulation have |Aut G| = |Aut T|. They have 64–96 vertices, 368–552 tetrahedra, and edge degrees 5 and 6 only.

So Strategy 6.1 has no starting point there either. The full competitor search on these (300+ tetrahedra) did not finish within the session. CP^2 (9 vertices), RP^4 (16 vertices) and SU(3)/SO(3) (13 vertices) from Lutz's library are unique among manifolds.

[Argument] Why the identities alone do not exclude one missing vertex. Suppose f_0(K) = f_0(S) - 1. Then for every shelling order of S, exactly one vertex star of K has two sinks, at facets t_a < t_b. Exactly one edge pq has a link cycle with two sinks, and p and q are the vertices with two sinks and two sources. Build K in the same order. The step at t_b attaches a tetrahedron along a triangle plus at least the already present vertex p, typically a 1-handle. The second sink of the cycle of pq attaches along a disk plus the edge pq, a 2-handle that can cancel it. So Euler and Morse-type counting is consistent with such a K. Any exclusion must use finer information, for example how these steps move as the shelling order varies.

---

## Short edge-link transport in dimension three

**Argument; author computation, not independently checked.** An induced pentagon in the facet-ridge graph of a closed combinatorial 3-manifold is an edge link. Across five facet exchanges at most five distinct nonconstant vertices enter. If the common intersection is empty, incidence counting forces five facets on five vertices, with chords. If the common intersection is a single vertex, the five varying three-sets must use five vertices, and their complements form a pentagon on those five vertices. Every pair of varying vertices then occurs in one of the three-sets, giving a nonplanar complete graph on five vertices in the common vertex link. The remaining case is a shared edge. Two known short links crossing a shared triangle determine its three corner identifications. One can repeat forced identifications, rejecting any proposed matching whose closure identifies two corners in a common tetrahedron, or an opposite corner with any corner of its neighbor.

Checks on published nonshellable 3-spheres: the 56-facet and 74-facet examples in [Lutz, Tables 1 and 2](https://doi.org/10.1137/S0895480103430521) give respectively 13 and 24 initial corner classes; the latter closes to 17 by propagation alone. [Hachimori's explicit 1,928-facet sphere](https://infoshako.sk.tsukuba.ac.jp/~hachi/math/library/nc_sphere_eng.html) starts with 830 classes and closes to 381; all 15 unresolved components had one solution in 6,119 checked search states, with no cutoff. Graph-derived initial short transports matched incidence-derived transports on all 3,856 dual edges in the latter example. These are explicit reconstructions without a shellability assumption, not a theorem for all spheres. Work remaining: a standalone verification certificate and its audit, and a general reason for uniqueness of the unresolved components.

---

**Follow-up: reusable checks, still work in progress.** The [fork backup](https://github.com/autonomy414941/truth-mines/commit/c47b0355c5f4882dd2cbe3443c1fc938651135dd) includes a graph-only replay of the Hachimori sphere. Pair consistency (reject an option if every option at an interacting face gives a forbidden corner equality) resolves the 407 remaining faces in two passes, 366 then 41, without branching or an orientability hypothesis on competitors. The same backup gives a separate distance obstruction: by an argument about planar vertex-link regions and a finite check of 157 support types, all edge-connected components of a changed transport between two combinatorial 3-spheres have at least 13 triangles. The finite kernel tested 16,989 local region choices and permits all five nonidentity triangle permutations. This does not exclude larger components. Verification is author computation and standalone replay, not independent review or a general uniqueness theorem.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### A one-sided obstruction to a competing 3-sphere

* Argument, not independently reviewed. Comparing the two facet transports defines a partner graph on each sphere: a changed permutation contributes its off-diagonal vertex pairs. If either partner graph is subcubic, the transports agree. A moved partner edge has exactly four motion events and gives a square in the reverse partner graph, with constant anchor along the old link. These old edges form a matching. Their reverse squares are linearly independent over the two-element field by dual-cut preservation, even when a four-face boundary is missing. A good vertex outside the matching cannot meet a matched neighbor: the spherical-link parity condition would force both movement and fixation of the opposite endpoint in the same triangle. Then summing the reverse motion squares over all matched edges cancels every tag, contradicting independence unless no edge moves. See the [hand-proof checkpoint](https://github.com/autonomy414941/truth-mines/blob/8c26f5923/research/kalai-short-link-certificates/edge-motion.md). This narrows the first possible discrepancy to partner degree at least four in both comparisons; it does not prove that arbitrary comparisons have bounded degree. No submitted proof.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Further restrictions on the first possible discrepancy

* Argument and finite check, independent review pending. Same facet transports follow if both partner graphs have maximum degree four and are triangle-free. The short-motion verifier exhausts order and tag-parity patterns for four to six events, leaving anchored four- and six-event words and one canceled six-event family. An anchored motion would force two distinct intersecting unanchored reverse six-event edges, forbidden by endpoint saturation. A canceled six-event word requires an adjacent anchored four-event edge by stability of its repeated tag image. The remaining stable-tag case embeds a triangle-free 4-regular component into an apex link sphere, impossible by Euler's planar bound. Separately, the directional hypotheses maximum degree at most d and reverse girth at least 2d-4 suffice for d at least five, by the token-exchange and saturated-tag arguments. [Checkpoint and finite replays](https://github.com/autonomy414941/truth-mines/tree/36215614a/research/kalai-short-link-certificates). These conditions concern a comparison with a hypothetical competitor, not proved properties of all comparisons; the general problem remains open. No submitted proof.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Subquartic asymmetry and the first nonswap face

* Argument and exact candidate replays, independent review pending. If both partner graphs have maximum degree four, triangle-freeness of just one direction suffices. The asymmetric quartic replays exclude forward six-event motions; the remaining four-event anchors force a reverse dirty graph with only two-edge and three-edge path components. The three-edge case contradicts the finite six-event gap test, the two-edge-only case contradicts the stable tag labels around any cycle of the induced component map, and the no-dirty case contradicts alternating sector signs in the spherical apex links. Separately, for a common graph without nontrivial four-edge cuts and both degree bounds four, a changed triangle cannot use a 3-cycle permutation: the two-direction replay leaves four local placements, every one forcing three distinct actual tetrahedra on one triangle. [Unsubmitted checkpoint](https://github.com/autonomy414941/truth-mines/tree/2c2167f5f/research/kalai-short-link-certificates). The remaining subquartic prime case uses swaps and has triangles in both partner graphs; unrestricted reconstruction remains unresolved. No new PR.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Dirty-boundary obstruction and a nonshellable family

* Lean (abstract incidence core, standard axioms): on identifying the facet dual graph of two closed combinatorial 3-manifolds, under the stated local telescope and source exactness hypotheses every moved target vertex gives a nonzero mod-two boundary supported on tainted partner edges. In particular a stable pair in each source ridge forces identical corner transports. The file does **not** formalize the geometric short-cycle recognition or derive exactness from simplicial homology.
* Argument: a source with zero mod-two second homology is reconstructible against any closed combinatorial 3-manifold if every ridge has an edge of degree at most five. The tainted-edge obstruction also proves reconstruction after relative derived subdivision leaving a matching of protected original edges in each original tetrahedron. Keeping the three edges of a nontrivial knot leaves a nonshellable class, outside Yang's shellable theorem. Neither statement covers arbitrary spheres before subdivision.
* Computation (independent stellar replay; whole-instance conservative boundary filtering): Benedetti–Lutz Table 11, retaining the triple trefoil's edges, gives 2,982 tetrahedra and nine all-long ridges; the dirty-candidate graph becomes empty. A second test with opposite protected edges yields 2,984 tetrahedra and eight all-long ridges, with the same elimination outcome. Numerical replay checks these two finite inputs, not the general topology.
* [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/629feee5c/research/kalai-short-link-certificates). Next: connect the abstract Lean hypotheses to true edge links and formulate a global dirty-core pruning theorem, retaining the distinction between one-sided and two-sided homology.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Marked reductions and all-edge propagation

* Argument: one can split a nontrivial dual four-cut and reconstruct capped marked pieces independently; any four-face closed support is a tetrahedral boundary. A dual four-clique is a degree-four stellar vertex. On a degree-three edge of two mod-two-homology-zero realizations, legality of the 3-to-2 move transfers through four-cuts without prior port agreement. If the ports also agree, the marked move is synchronized. The finite untwisted-versus-twisted boundary step and four-clique set classification are checked in Lean (standard axioms); topological lifts and full termination are not.
* Argument + finite certificate: the port split is forced if the three central ridges allow at most one swap (the stable pair has even swap count), or by a cut witnessing an external membrane of at most five triangles. The twisted seven-edge boundary cannot be filled by five external triangles after excluding the opposite triangle; the normalized finite replay shows why seven triangles cannot be excluded this way. A minimal marked counterexample must admit a sign cut that is nonmonochromatic on every legal degree-three dual triangle.
* Computation: applying the four-event minimum to all potential taints, not just the dirty partner graph, resolves the seeded original 50-vertex and 70-vertex tests up to 1,183 facets one-sided without bistellar moves. It does not always terminate: the 240-facet punctured-cross-polytope plugging example has minimum dirty rank 17 with no decreasing 3/4 move, but its marked four-cut decomposition closes it into one-sided validated pieces. Exact checks also cover the published unmodified Benedetti–Menara nonshellable 61- and 74-facet spheres and check their spherical vertex links and second homology separately.
* [Checkpoint](https://github.com/autonomy414941/truth-mines/tree/52ede1331/research/kalai-short-link-certificates). The remaining central issue is whether a genuinely prime marked obstruction can survive all-edge peeling and proven dual-preserving reductions; no termination theorem or Ready PR is claimed.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Fragmentation and synchronized rigid caps

[Argument plus exact finite checks; no general theorem or PR.] In each connected actual changed-ridge component D of a nonidentity marked 3-dimensional homology-sphere comparison, beta_2(D) is at least 7, exactly the increase in the number of dual components when its ridges are deleted. The source-homology-zero bound versus arbitrary closed combinatorial 3-manifold targets is 6. The counting bound is beta_2(D) >= |V(D)|-1+ceil(t/4), where t counts three-cycle face comparisons. The two-sided improvement uses anchored four-event words and rules out the six-vertex equality case via an impossible four-vertex tournament. A rigid spherical bond can be capped in both graphs; stacked boundaries admit synchronized caps with m-3+r tetrahedra, where r counts colliding interior triangles successively removed by 2-to-3 flips. Six-face caps cost 2 or 3; the eight-face octahedral case also has a four-tet cap when the retained side has a two-triangle equatorial disk. Exact stacked-cap finite check: 7,680 collision patterns. The ten-face singular-bond example remains an obstruction to unconditional spherical-boundary recognition, including a prime high-valence example without a three-cut-face local shortening. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/cf8034d75/research/kalai-short-link-certificates). Main gap: force an identifiable reducing chamber/bond from general nonidentity transport, or construct an actual competing realization; fragmentation alone does not give such a chamber.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Long-link ambiguity survives small-cut reduction

[Argument plus exact finite checks; not a Kalai counterexample.] Induced six-cycle tetrahedron sequences are true edge links, zero-apex configurations whose dual complements have three components, or single-apex bands; the spherical vertex link excludes the Moebius band, leaving triangular annuli. The global six-port checker can freeze a true six-link in the two-sided homology-zero case by excluding every annulus-hole assignment (four additional certified links on the 57-tet example, whose comparison was already certified). It does not extend directly at degree seven: cyclic four-polytope boundaries realize zero-apex induced cycles with connected dual complements for every length at least seven. True and false links have identical prescribed-radius dual neighborhoods under outside-only refinement. For the hexagonal examples, a final round of exterior flips removes all nontrivial four-cuts and all six-cuts with both sides of size at least four, without losing the fixed-radius ambiguity. The newest-center classification proves the small-cut assertions; the exact checker verifies the relevant finite patterns and the 108/432/1728-tet hexagonal examples. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/9e51aa683/research/kalai-short-link-certificates). Next would require genuinely global transport or a larger rigid boundary; adding radius or reducing only four/six cuts cannot be the general link-recognition theorem. No full dual-graph matching of nonisomorphic spheres is asserted.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Octahedral bowtie reductions and exact obstruction

[Argument and finite checker; no general solution or PR.] A five-tet octahedral side is exactly a dual bowtie of two degree-three edge stars on opposite central-tet edges. Conversely its induced bowtie graph forces that octahedral shape even in an arbitrary closed combinatorial 3-manifold. If either arm's short-tag transports are inactive, shrink the five-ball to four tets around the other arm's axis; its unknown swaps send the two ports of each leaf to the same new tetrahedron, and the new marked reconstruction extends back. The current checker uses this reduction. In the 432-tet normalized example, arbitrary-target residual rank dropped from 145 to 54 after 36 bowtie reductions; with zero target H2 the updated checker resolves it using 19 bowties and no other reductions, whereas the old checker already resolved it by a longer sequence. For the two-sided arbitrary marked question the general fixed-boundary and transport gaps remain. The exact boundary checker tests all six five-tet and three four-tet fills on the labeled octahedral sphere and all 256 ordered pairs of abstract port assignments. If both arms are nonidentity, no four-tet caps can have coincident port-labeled graphs, including alternate axes. This obstruction is local only. Resume by sourcing an exterior condition that forces one arm inactive, or by using larger nested/overlapping regions; the three cap choices alone are exhausted. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/94ec17a03/research/kalai-short-link-certificates).

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Vertex-star reductions versus exact enlarged-patch obstruction

[Argument and exact finite checks, not full reconstruction.] Every induced triangular prism in a dual graph of a closed combinatorial 3-manifold is intrinsically the star of a degree-five vertex (two normalized four-set expansions). Its graph supplies the six-port grouping for a smaller two- or three-tet cap, and the four-face equator cut synchronizes the cap choice for two-sided homology-zero comparisons. The present-equator branch also works against arbitrary closed targets. A degree-six star with stacked link is fully marked by short turns and can be shrunk with at most five tets. A degree-six octahedral star need not be locally shrinkable even with all corners identified: three disjoint 2-to-3 moves in one cone give a 19-tet sphere with all three opposite chords in the retained side of the other cone. Every cap tet then must use an interior vertex, so each covers at most one of the eight ports. No smaller cap at that boundary exists. The implementation gives both prism-cap branches on explicit fixtures; the 432-tet comparison resolves by 13 one-arm bowtie reductions and six stacked-star reductions. Separately, the first distinct-apex overlap of two bowties is a seven-tet ten-port ball. Eleven relaxed caps of at most six tets exhaust the finite face-incidence search; none synchronizes any of the 27 abstract assignments moving all three arms. The overlap obstruction is local; no such full competing realization was constructed. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/86ba7ef5e/research/kalai-short-link-certificates). Resume by forcing a larger safe boundary or a global transport constraint; smaller caps at these proven obstructions are exhausted.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Octahedral expansions: positive reductions and saturated-fan limits

[Argument with exact finite check; no general reconstruction theorem.] An octahedral degree-six vertex star becomes a rigid stacked-boundary nine-tet patch when an outside tetrahedron has two ports, allowing a synchronized smaller cap. Two adjacent octahedral degree-six centers give a fully marked 12-tet join of a 4-cycle and a three-edge path; coning its boundary gives an 8-tet cap even with an arbitrary closed target. The cycle case is the already identified 12-tet join C4*C3. Thus minimal two-sided nonidentity comparisons have independent octahedral centers and no double-port outside tetrahedron at one. In the 70-tet seed for the separate negative construction, all twelve outside edge fans have length at least two and all seventeen involved vertices reach the same 33-tet external component. Relative PL edge insertion can saturate their missing chords while keeping the fans; the checker certifies the seed, not a final exhaustive list of the added tetrahedra. All single full or partial fan enlargements then provably cannot shrink, and an explicit 25-tet sphere independently witnesses the full two-tet-fan obstruction. Over all 4,096 whole-fan subsets, exact graph-cut bounds rule out 2,440 shrinks including every subset of size at most two. The three first size-three candidates each have 21 tetrahedra and precisely four possible 20-tet cap graphs under saturation, and each admits a local interchange of two ports at a single old tet for which no such cap synchronizes. Actual global realization of any such bad comparison remains unproved. The problematic two ports in every case meet a degree-three edge whose other two incident tetrahedra lie just outside the patch; the next exterior-transport test has a concrete locus. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/6bcfbcb19/research/kalai-short-link-certificates).

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Intrinsic stacked stars and the next exterior-arm obstruction

[Exact finite reduction plus structural argument, no general solve.] The induced dual flat-stacking graph (K4 with k distinct nodes expanded to triangles, 1<=k<=4) forces a common apex without ambient homology assumptions: two normalized 4-set realizations per k. For nested stacking, an induced cubic star candidate with connected exterior in a homology 3-sphere has zero H2 on every facet subset (all remaining inside nodes have a direct outside neighbor). Using this exact filter, all stacked-link types through six steps are recognized, with 1,1,3,7,24,93 shapes and no node-budget hit. The six-step final-only run discarded 5,584 complete non-apex assignments; the independently rerun partial-H2 variant discarded 120,736 early branches and 68 complete candidates. The 16 sampled seven-step shapes out of 434 also closed, but are not an exhaustive result. Whitney identifies the spherical link marking; the stacked caps reduce all these certified star types, tested on a nested ten-tet star. The previous stacked-ambient Perles theorem does not assume only a stacked candidate link. An arbitrary-depth finite-state idea is recorded: along three-port stacking-tree cuts retain frontier F2 boundary subspaces (after removing unique free faces) and corner-state data, combining pieces by row identifications and newly glued port columns. No state closure theorem yet.

[Local cap limit.] Completing the exterior degree-three arm in the three first octahedral multi-fan candidates gives 23-tet patches. All 24 possible 22-tet cap graphs per case were checked under saturation. If exchanging the two new outside leaves, only simultaneous reversal of both leaves' ports can synchronize; the other three local assignments cannot, and even that one fails when the old equator occurs outside. No global counterexample asserted. Short-edge K4 contacts can anchor corners with recognized longer links, but with only degree <=5 edges are provably redundant by analyzing the four triangular disks in a vertex link. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/3a10df786/research/kalai-short-link-certificates). Concrete remaining alternatives: global exterior constraint on both arm bits, or the arbitrary-depth frontier-state closure. No Ready PR.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

## Executed frontier-state recognition through eight stacking operations

[Argument and exact finite certificate; arbitrary depth open.] The rooted stacked-link graph is a ternary three-port substitution grammar. Encode corners, frontier edges and relative F2 boundaries, pruning closed chains after each merge. For final testing cut the stacked filling tree at a leaf: the true degree-three star on that side has complete frontier graph K4 or K5, and its faces fill every frontier cycle. Thus any surviving comparison must have zero relative boundary space W in the opposite rooted piece. The separate coarse verifier established two invariants through rooted size eight: every frontier cycle is fillable using internal faces and three ports, and zero parent W never arises from a nonzero child W. With all three zero-W children in the base K4 type, the exact 216-way merger test also forces their common corner to agree whenever the parent again has zero W. Hence the root recursion identifies every stacked star through 20 tetrahedra. The optimized certificate used 1,522 port orbits or 8,510 ordered states, no failures of either invariant; there are 1,007 new orbits at depth eight, so this is not a closed all-depth theorem. The updated reducer exercised both 20-tet stars of an explicit 40-tet nested suspension.

[Concrete proof obstacle.] The lower-bound inclusion antichain alone cannot prove no thaw: a fully specified abstract three-piece merge with parent K4 has child cycle ranks (3,3,3); add one child chord with a private endpoint and the ranks become (3,4,3), the three necessary port dependencies remain exactly three, and the parent still has zero W. The pattern is a relaxed obstruction, not known reachable in the real grammar. The exact diagnostic and rank calculation are on the branch. A proof of all depths would need richer conditional forbidden-chord constraints or exact edge-link frontier states, rather than forgetting all extra edges. The related saturation side can be tested via path substitution and a cycle basis for optional frontier edges. [Fork checkpoint](https://github.com/autonomy414941/truth-mines/tree/676035cae/research/kalai-short-link-certificates). General Kalai reconstruction remains open; no PR or full Lean verification.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Homology-only stacked-star obstruction (computation)
A reproducible 30-tetrahedron chart has the dual graph of a stacked sphere (13 triangle contractions), no common apex, and zero second mod-2 homology. The relative cycle ranks of two 13-tetrahedron children and their 27-tetrahedron parent are 4, 4 and 0. Both children have explicit odd orientation holonomies, so this is not an example in an orientable ambient manifold, and does not refute the manifold statement. This rules out unbounded recognition by frontier homology alone. Certificate: unsubmitted fork branch research/kalai-short-link-certificates, 910311f57. Resume by tracking induced signs on the three ports; if needed keep the cyclic orders of marked arcs in planar partial vertex links. No general solution or PR.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Actual obstruction inside a 3-sphere (exact computation)
Unbounded stacked-star recognition is false: a certified 85-tetrahedron combinatorial 3-sphere contains a 30-tetrahedron induced cubic dual patch, with connected outside and 13 triangle contractions to K4, but no common apex. A standalone finite checker verifies all vertex links, triviality of the fundamental group, and 190 elementary collapses after removing one facet. The earlier 8-step recognition range is unchanged. The fixed exterior-corner-map replacement is also impossible: the minimal outside chart has boundary dual with three triangles, versus seven in the induced inside dual. A same-full-dual counterexample to Kalai has not been constructed. Next concrete route: change the exterior corner identifications, seeking two exterior completions with the same port-labelled tetrahedral dual but different boundary dual types. Closest known planar Perles example (Doolittle arXiv:1809.00662 §3) has a nonstacked dual; Haase–Ziegler assumes a stacked ambient polytope, not stacked patch dual. No novelty or minimality claim beyond these comparisons. Exact unsubmitted fork certificate e16ff8fc8.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Full dual of the false-star example is rigid (independent computation)
The 85-tetrahedron example cannot be promoted into a same-whole-dual counterexample by reinterpreting either its exterior or interior. The marked checker with arbitrary target reaches rank zero without graph moves; an independent checker starts at dirty rank one, removes 58 modes, and reaches zero. The source is the previously certified sphere, but the target is any closed combinatorial 3-manifold, without orientability or homology assumptions. This supersedes the conditional central-patch enumeration and closes this particular whole-dual candidate, not Kalai's question. Certificate/status: fork 105734144. All 109 legal one-move neighbors also close under independent peeling. A useful new candidate must survive the one-sided test or use different gluing constraints to produce genuinely different full realizations.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Vertex deficit for shellable 3-sphere sources (argument)
A same-dual closed combinatorial target has no more vertices than a shellable source, by the 3-frame sink count. If the vertex counts agree, Euler gives equal edge counts, so every source good orientation gives one sink per target edge/vertex star. The target supplies Yang's compatible star-like systems, and his uniqueness proof applies without assuming the target is a sphere. This yields reconstruction against arbitrary targets if the source has n vertices and at most n-3 missing edges. The exact case left open has positive target vertex deficit r.
For a transferred shelling order, split prefix vertex copies by connectivity through shared old edges. Identifying the copies and killing the extra-edge loops gives an argument that the target fundamental group needs at most floor(r/2) generators. The cyclic 9-vertex stacked bundle attains the order-based bound, and its dual is itself rigid by short-link transport. Non-spherical targets therefore require r>=2, so are ruled out if the shellable source has at most 2n-6 missing edges. The inequalities do not establish simplicial isomorphism at positive deficit. Proof with precise Yang comparison and finite calibration is on the unsubmitted fork at c7624a73a. No new PR and no solution of Kalai's general question.

---
# CLAIM
worker=w-c842
claimed_at=2026-12-18T19:10:50Z
expires_at=2026-12-18T20:10:50Z
last_worker=w-c842

### Edge-link word propagation closes the rank-241 benchmark (exact computation)
A 960-tetrahedron sphere from three free binary-icosahedral orbits of bistellar moves on the 600-cell leaves dirty rank 241 in both earlier one-sided tests, with no smaller graph reductions. The entire marked dual graph nevertheless reconstructs it against arbitrary closed combinatorial 3-manifold targets. For each old edge cycle the new verifier enumerates local facet-gluing words and excludes words whose forced corner quotient collapses a facet or creates an unmarked adjacency. Propagating the surviving tables across shared ridges removes every nonidentity mode. Independent implementations use rollback-style corner gluing and an open-path development followed by a closing seam; both replay the fixed point 1080 -> 317 -> 0. This does not assume group-equivariance or target homology. The test is complementary to small-cut reduction: it alone leaves 32 modes undecided in the earlier 240-tetrahedron inflation, which has a four-cut decomposition. Generator, proof of soundness and independent checks: unsubmitted fork 157921001. No general theorem claiming all dual graphs pass. Next extend table propagation through larger edge links or find a prime example that genuinely survives both tests.
