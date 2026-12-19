# Safe small-link reductions for a marked dual graph

We work with an identified graph, asking if its identification is induced by a simplicial isomorphism; this is stronger than the two realizations merely being isomorphic. A counterexample below means a counterexample to the marked property.

## Degree four vertices

Any clique of four in the dual graph consists of all tetrahedra in the star of one degree-four vertex. Indeed let A,B be two of the tetrahedra and D=A intersect B, a triangle. A third tetrahedron C outside A union B shares three vertices with each of A and B. The presence of a vertex outside their union forces these shared triples to be the same, namely D. This contradicts two tetrahedra per ridge. All four therefore lie in the same five-element union. They omit four different vertices, so their common point has link containing the whole boundary of the tetrahedron on the four omitted vertices. In a connected closed vertex link that boundary is the whole link (it is already closed across every edge). There are no more incident tetrahedra.

Unless the sphere is already the five-tetrahedron boundary of a 4-simplex, the four external ports thus obtained go to distinct tetrahedra. If one outside tetrahedron touched two ports, it would contain the union of two distinct boundary triangles, and hence would be the whole central replacement tetrahedron: together with the four original tetrahedra it would form the entire connected closed 4-simplex boundary.

Thus a given isomorphism of dual graphs can contract its identified dual K4 in both realizations. Any simplicial isomorphism lifting the contracted identification extends across the same stellar subdivision. A minimal counterexample to the marked problem contains no dual K4. This reduction by itself is not a theorem about the existence of a degree-four vertex; the hard cases can have no such vertex.

## Degree three edges and the remaining port problem

An induced triangle in a facet-ridge graph of a closed combinatorial 3-manifold is the link of an edge uv, say with transverse vertices a,b,c. The 3-to-2 bistellar move is legal if abc is absent. Suppose H_2(K; F_2)=0 and all dual 4-edge cuts are trivial (have one side a single facet), and there is no dual K4. If abc were present, the four triangles of the boundary of uabc would be a closed mod-two 2-chain. Exactness turns it into a dual cut consisting of exactly their four dual edges. Triviality of this cut would make uabc an actual tetrahedron, adjacent across its three triangles containing u to the three tetrahedra on uv. That gives a dual K4, a contradiction. Thus in this graph class the 3-to-2 move is legal in each mod-two homology sphere realization.

The adjacency map after the move is generally not furnished by this argument. At each of the three original tetrahedra the two outside ports must be split, one in each of the two new groups; a simultaneous switch of all three pairs represents the same split. An external path of length two or three between facets of the original link triangle whose union with the direct edge is an induced cycle fixes the relative match of the two used ports: the short cycle is an edge link, and the primal edge in both ports cannot lie in their intersection if opposite apices u,v were used. If these constraints connect the three original tetrahedra, the same 3+3 split is forced for both realizations and the move preserves the marked dual graph. There is no general argument here that enough such paths exist.

## Exact failure of the short-cycle port shortcut

Conversely a dual cut of size four gives a mod-two closed chain of four distinct triangles. Each of the three edges of one triangle abc must occur in a different one of the other three triangles (distinct triangles cannot share two different edges). Thus these three triangles are abx, acy, bcz, with x,y,z outside abc. Edge parity on ax and bx forces x=y=z. So this cut comes from a tetrahedron boundary, and if its side is not a single facet, the enclosed tetrahedron is missing. Consequently counting missing tetrahedra is an exact test for the nontrivial 4-cut obstruction on the mod-two homology spheres used below.

Use `node research/kalai-short-link-certificates/make-pachner-benchmark.mjs 19 30 3500 /tmp/example.dat` and then `node research/kalai-short-link-certificates/verify-three-link-ports.mjs /tmp/example.dat`. This 371-facet input has no degree-four vertex and no missing tetrahedron. Of its 96 degree-three edges, 55 have disconnected short-cycle port constraints. For edge 6,8 on the three tetrahedra 6,8,14,18; 6,7,8,14; 6,7,8,18 the port graph has no edge. A second disconnected case is seed 17, edge 1,2, where just two of the three tetrahedra are connected. Across seeds 17, 19, 21, 31, 41, 67, 113, 117, 181, 191, 371, 706 all inputs lack both relevant obstructions, and all have 37 to 58 unresolved edges. The replay refutes the sufficiency of this port test, not reconstruction.

`FourClique.lean` checks the abstract finite-set classification of the four tetrahedra, with only the standard Lean axioms. The interpretation of their common point as a stellar vertex still uses the elementary spherical link argument above. `verify-short-cycle-shapes.mjs` independently exhausts all induced 3-, 4-, and 5-cycle sequences of four-sets up to first-use labelling; the only one-common-vertex shapes have length five and force all ten edges between five vertices of a spherical link. This check does not formalize the planar exclusion.

## Iterative certified switching without short-path port coverage

The conservative link/forced-class propagation can certify a 3+3 port split even when the short-path port test alone cannot. Each of the three ridges on uv contains the degree-three pair uv, so the only nonidentity possibility is its transposition. The number of actual such transpositions is even, by tracking u around the common edge link. If the checker leaves this transposition possible at at most one of the three ridges, all three transports must be the identity, and the three-by-three partition into u-ports versus v-ports is thus fixed in both realizations.

For legality in the target, it suffices to check just one group of three port edges: if the opposite triangle abc existed in the target, its dual edge together with the group of three port edges through u would form a four-edge cut by target mod-two H_2=0. The check deletes the given three dual edges and requires that the remainder be connected and bridgeless; this rules out any one-edge completion to such a cut. Repeat the argument using the v-group if the first test fails. Unlike the previous blanket no-4-cut assumption, this partial-cut test can still succeed after unrelated nontrivial four-cuts arise elsewhere.

After a certified simultaneous move the identical shortened graph retains one identified inverse 2-to-3 move (the edge between the two new tetrahedra). Any simplicial lifting of the shortened marked graph identification therefore lifts back across the move. For a degree-four vertex use the dual K4 contraction, whose marked inverse is the identified stellar subdivision. Mod-two homology zero is preserved by both legal moves. The resulting induction closes when the dirty graph becomes a forest. All applied moves and their checks are recomputed by `verify-marked-pachner-reduction.mjs`; the script does not assume that every nonterminal graph provides an eligible move. It compares two homology-zero realizations, not an arbitrary target.

### Cut transfer removes the local bridge condition

The connectivity/bridgelessness check was a sufficient test used in the initial implementation; the replacement checker no longer needs it. Suppose the three matched ports for one apex are uab,uac,ubc in the source. If the target has abc, its three corresponding triangles and abc form a closed two-chain. Target H_2=0 turns it into a dual cut. In the source the same four dual edges give the boundary of a set of tetrahedra, so the same chain is closed. Three triangles of that chain are source uab,uac,ubc; their boundary sum is the three-edge cycle ab+ac+bc. The fourth triangle of the chain in the source must therefore be abc. Thus absence of abc in the source transfers once the port split agrees, even if nontrivial four-cuts are present. This replaces the initial check; it does not remove the target H_2 assumption or solve the split problem.

The initial more restrictive checker already closed all ten of the 30-vertex instances on which the strengthened dirty transport checker alone stalled. In seed order 17,19,31,67,113,117,181,191,371,706 it used 1,80,24,122,10,12,31,58,8,51 synchronized 3-to-2 moves respectively, no 4-to-1 moves. Seeds 21 and 41 close before any move. These counts refer to the initial cut-completion variant, so the simplified checker may choose other legal moves.

## A small external membrane fixes the port split

In fact the existence of the opposite face transfers between two realizations with zero mod-two second homology **without** assuming port agreement. If it exists in the target, the four triangles formed by that face and the three ports of a target apex are a dual cut, as above. In the source, either the three selected ports form the same apex fan, whose boundary three-cycle requires the same opposite face, or they form a mixed set of two ports through one apex and one through the other. In the mixed case the boundary has seven edges, which a fourth triangle cannot cancel. Thus absence transfers, and if the opposite face exists then the split is recognized from the cut.

Suppose it is absent and the source contains an external mod-two membrane of at most five triangles on the opposite three-cycle abc. External means no member is one of the six port triangles or contains the central edge uv. The membrane and one source apex fan give a closed two-chain, hence a dual cut. For a twisted split, up to interchanging apices and naming the omitted sector, the target three-port boundary is {ab,ac,bc,bu,cu,bv,cv}. The exterior chain of the same size would have to fill it without using abc (by absence transfer), any port, or any face containing uv. The independent finite verifier `node research/kalai-short-link-certificates/verify-twisted-membrane.mjs` exhausts these chains with at most five triangles and finds none.

For completeness of the finite enumeration, if a partially chosen chain has uncanceled boundary, any completion includes an as-yet unused triangle on its first odd edge; its third vertex has an existing name or can be given the next fresh name. The number of odd edges is at most three times the remaining triangle count. These are the only branching and pruning rules. The five-triangle enumeration without the missing-opposite condition **does** have a solution; with absence and seven triangles, coning the seven edges to a new vertex also gives a solution. Therefore neither the omitted-face hypothesis nor the area cutoff can be dropped from this purely incidence argument.

The synchronous reducer searches first for a three-face cone, and with `MARKED_FIVE_MEMBRANE=1` optionally searches source faces for a membrane of at most five. Neither computation presupposes existence for arbitrary triangulations. This condition is independent of short dual paths and parity-based singleton removal.

## Graph cuts instead of explicit membrane search

The alternative `MARKED_GRAPH_MEMBRANE=1` checks a cut of cardinality at most 6 (or 8 if five-face membranes are allowed) in the primal facet dual. Pin all three central tetrahedra and the outside neighbors of one port group to one side, and pin the other group's outside neighbors to the opposite side. The three latter ports must be cut; none of the other three or the three internal ridges is cut. Cutting at most five extra edges therefore produces precisely the membrane certificate. The potential bound is implemented by a capped integral max-flow with unit undirected edge capacities and terminal arcs of capacity one more than the cap. The reachable-side witness is checked directly. A cut is already a closed triangle chain in either realization; no conversion via source homology is required in this graph-native version.

With homology zero on both sides, both manifolds are orientable by mod-two Poincare duality (H_2=0 implies H^1=0, hence w_1=0). Comparing coherent facet orientations via the per-facet corner bijections gives one sign per dual vertex, and a face comparison is odd exactly when the two signs differ. Contracting the graph edges whose domains have only even modes therefore forbids every odd mode whose ends fall in the same class. The marked Pachner reducer uses this two-sided propagation, while the standalone one-sided checker does not assume parity when the target is arbitrary.

A fixed 461-tetrahedron remainder of the 771-facet Pachner example (seed 41, 50 vertices, 6000 proposed moves) had no degree-four vertex, no missing tetrahedron, and 88 degree-three edges, none of which was recognized by the short-cycle port rule. The initial synchronous reducer stopped after 2 stellar contractions and 304 3-to-2 moves, at dirty rank 117; requiring simultaneous feasibility of each possible pair of degree-three transpositions or allowing five-face membranes did not change that outcome. On this fixed remainder, two-sided orientation/fixed-star propagation leaves rank 101, but now enables one synchronized legal move; the resulting 460-tetrahedron sphere has dirty rank zero. This table is evidence about concrete reductions, not a termination proof.

## Minimal marked counterexamples and joint sign patterns

A minimal marked counterexample cannot have even comparison on all three link ridges of any legal degree-three inverse move. This is true even if no particular such move can be chosen before knowing the target: one witness would give a smaller marked counterexample. Hence all legal degree-three triangles in its dual graph must be bichromatic under the binary facet signs. Identifying facet signs along forced-even ridges gives a finite not-all-equal constraint system. `verify-minimal-sign-cut.mjs` checks satisfiability by exact Boolean branching and propagation (with a finite cap reported separately). Unsatisfiability excludes minimality, not by itself the existence of a counterexample of any size. Satisfiability does not produce a triangulation. On the first dense benchmarks, dropping the singleton contradictions makes the remaining sign constraints satisfiable: the collective test did not independently close those examples.

`ThreePortCut.lean` proves the finite triangle-incidence core of legality transfer using only the standard Lean axioms: the untwisted fan forces its opposite triangle, while a mixed fan cannot be closed by adding any one triangle on an arbitrary vertex type. The homology-to-cut identification and Pachner/transport layer are still outside these Lean declarations.

## All-edge taint propagation

The at-least-four-events lemma concerns every tainted old edge (without assuming it is a partner), including pairs that can never contribute to a detecting boundary. This is materially stronger as pruning than merely removing such an edge from the dirty-boundary graph. If fewer than four incident ridges can potentially taint a given pair, remove every mode tainting that pair, and repeat after each update. The lemma is valid for arbitrary closed combinatorial 3-manifold targets. This change closed the 461-tetrahedron remainder and the original four 50-vertex benchmarks outright in the one-sided checker (742, 771, 805, 760 tetrahedra), without Pachner moves or target homology. The two 70-vertex seeded benchmarks, 1,183 and 1,134 tetrahedra, likewise closed.

This one-sided propagation is not universal. Replace each tetrahedron of a cross-polytope boundary by the complement of one facet in a new cross-polytope boundary, identifying the tetrahedral boundary. This gives 240 tetrahedra, with no degree-three edge and no degree-four vertex; the old triangular skeleton survives entirely as the 32 all-long ridges and initial propagation stalls at dirty rank 17. The old tetrahedral boundaries are missing 4-sets, furnishing genuine four-edge cuts. Splitting and capping along such a cut works for arbitrary targets: its support is a closed four-triangle chain in either realization and is necessarily a tetrahedral boundary. The four marked cap ports force the boundary identifications to agree after reconstruction of the individual capped sides. The source H_2 zero condition survives capping. The recursive checker splits this example eight times, leaving only one-sided resolved pieces. Replacing *pairs* in the 16-cell by pairs removed from a 16-cell yields a distinct 112-tetrahedron benchmark with no missing tetrahedron and no possible decreasing 3- or 4-move; its one-sided dirty rank is zero initially. Neither benchmark supplies a marked counterexample.

### Recognized ball replacements with no new edges

The same cut transfer applies to a marked family of recognized 3-ball subcomplexes with spherical boundary. Suppose the source and target identify each full boundary combinatorially and the source balls can be replaced simultaneously by fillings using only boundary vertices and boundary edges. Any internal triangle to be added has all three of its edges on the boundary sphere, so its mod-two boundary bounds a boundary 2-chain C. If the target new triangle equals an outside existing triangle, C plus that triangle is a closed two-chain; target H_2=0 makes it a dual cut and so the source has the same closed support. This forces the same outside triangle in the source. If two different balls would insert overlapping new triangles, apply the same argument to the sum of their two boundary chains; the two new source triangles must have the same edge boundary and hence coincide. These are exactly conflicts already excluded by the legal source replacement. Tetrahedron repetition is excluded by the triangle test unless all faces lie on the boundary, in which case the four matched boundary ports would already force the repetition in the source. Thus the synchronized fills give the same marked dual graph. This does not certify how to recognize suitable balls in general; the local 3-to-2 move is the elementary special case.

For the twice-punctured cross-polytope plug, all its interior ridge transports are fixed by two short edges. Its marked boundary is therefore recognized collectively: each antipodal pair of its original eight vertices lies in two different surviving tetrahedra having the same other three vertices, so identifying the pair would incorrectly identify distinct target facets. All nonantipodal pairs occur in a common surviving tetrahedron. Thus the plug is recognized injectively as a ball; replacement by the original two tetrahedra is an instance of boundary-edge-only synchronized filling. This can remove a large plug beyond explicit degree-three/four tests but relies on having found the block.

## Rigid boundary cuts and the sharp 8-face threshold

A closed mod-two support of six distinct triangles is necessarily the boundary of a triangular bipyramid. An edge of incidence four would require eight spoke edges to be canceled by the two remaining triangles; incidence six is also impossible. So all incidences are two. There cannot be two components under triangle adjacency, since each closed nonempty component has at least four triangles. Splitting disconnected vertex links normalizes the support to a connected closed surface with nine edges and six triangles. It has at least five vertices even before splitting, since nine distinct edges cannot live on four vertices. Hence Euler forces exactly five vertices and no splitting; it is the triangular bipyramid.

More generally, a closed eight-triangle support is either a sphere on six vertices or a sum of two tetrahedral boundaries. If an edge ab occurs four times, the remaining four triangles must cancel all eight spokes, at most two per triangle. There must be two triangles through a and two through b, pairing the same four other vertices at both ends to cancel their two outer edges. This is precisely the sum of two tetrahedral boundaries sharing ab. Higher edge incidence is impossible. If all incidences are two but facet adjacency is disconnected, it is again a disjoint sum of two four-triangle boundaries. Otherwise normalization gives a connected closed surface with twelve edges, eight triangles and at least six vertices, forcing exactly six and no splitting. On either realization with H_2=0, when the marked graph has no nontrivial four-edge cuts, the two tetrahedral boundaries in the nonsurface alternative must be actual facets. They cannot be adjacent (the support would have six faces), so their union is not one connected side of a bond. Thus every eight-edge bond in this two-sided prime class is a spherical cut.

If all internal transports of one side are fixed, the spherical boundary vertices are transmitted by vertex-star connectedness on that side. The six-edge case above, or the prime two-sided eight-edge case, guarantees the target boundary has the same vertex count and therefore that this transmission is injective. For larger cuts it suffices to verify directly that every pair of distinct old boundary vertices remains distinct (same tetrahedron, two tetrahedra differing only at those vertices, or two boundary ridges differing only at those vertices). Then the same cut is a marked spherical boundary in both realizations, and coning it to a fresh apex on each side gives the same smaller marked graphs whenever both sides initially have more tetrahedra than cut faces. For an arbitrary target the six-face and the explicit-injectivity clauses do not assume target homology. In the 112-tetrahedron pair-plug test, eight such six-cut caps reduce to independently verified 20- and 48-tetrahedron pieces.

The threshold eight for the blanket prime bond statement is sharp. `verify-ten-cut-shapes.mjs` checks the repeated-edge case of a ten-face support and finds twelve normalized irreducible supports that admit integer signs. `find-ten-bond-witness.mjs` realizes one in the boundary of C(6,4), with nine tetrahedra and no missing tetrahedron. The ten-face cut is a genuine bond, with connected sides of five and four tetrahedra; edge 01 occurs on four of its faces. Thus no mere bound of ten on a prime cut can justify capping a spherical interface. This is a counterexample to a reduction shortcut, not to graph reconstruction.

### The singular ten-face normal form and a safe shortening

The irreducible repeated-edge ten-face support can also be classified by
hand. Write ab for the fourfold edge and x_i for its four outer
vertices. The remaining six triangles must cancel the eight spokes
a-x_i and b-x_i. If a fresh vertex w occurs, each face through it covers
at most one spoke, while other faces cover at most two. The link of w
in the support is an even graph, so at least three faces contain w, and
the spoke bound permits at most four. With four it is a quadrilateral
of spoke edges, necessarily on a,b and two external points. The other
two triangles pair the unused two points at both a and b, extracting a
proper tetrahedral boundary. With three it is a triangle with at most
two spokes; equality is necessary, those spokes share one of a,b, and
the other edge joins their outer endpoints. The remaining apex
matchings again share an outer edge, extracting a tetrahedral boundary.
Thus an irreducible support has no fresh vertex. The outer-edge graphs
at a and b each have four odd-degree vertices, at most four edges, and
therefore are a two-edge matching or a three-edge star (the degree
sequence 3,3,1,1 is impossible on four vertices). A star shares an outer
edge with the other apex graph and extracts a proper tetrahedral
boundary. The remaining case has two distinct matchings; their
symmetric difference is a quadrilateral filled by the final two
triangles. This gives the twelve first-use-normalized shapes.

The two matchings are noncrossing in the cyclic order of the four
marked events around ab: each can be drawn as two triangles sharing
its apex in the other endpoint's spherical link, and interleaving at
that apex would violate separation there. Since they are distinct,
their union consists of the consecutive pairs in this event order.
If the true degree of ab is at most seven, at least one of the four
event-to-event gaps has length one. Its tetrahedron therefore has three
cut faces: the two event faces through ab and the face through the
associated apex and the consecutive outer pair. A bond cannot have
four cut faces at this tetrahedron (it would already be a singleton
side). Moving the tetrahedron to the opposite side turns the ten-cut
into an eight-cut, and preserves both sides' connectedness because
the removed tetrahedron was a leaf of its old induced component.
If that side was internally rigid it stays rigid; if the tetrahedron
enters the rigid side, the three matched incident faces identify all
four corners and preserve rigidity. The code implements this optional
10-to-8 move on prime two-sided comparisons when both capped sides
remain smaller than the initial complex. The cyclic C(6,4) example
has repeated edge degree four and supplies a direct exact repair
example. If the four gaps are all at least two, this shortening
argument no longer applies.

### A genuine prime high-valence obstruction to the local repair

In the cyclic six-vertex witness, each of the four tetrahedra on the
repeated edge has one noncut ridge to a different same-side neighbor.
Replace those four pairs by twice-punctured cross-polytope balls, using
boundary triangles 123,145,034,025 as the four paired interfaces. The
old ten cut triangles survive. Exact replay gives a normal
mod-two-homology-zero 57-tetrahedron sphere with no missing tetrahedron,
a 29/28 bond, repeated edge degree twelve, and no tetrahedron incident
to three cut faces. The direct one-sided dirty-boundary checker still
reconstructs this example, so this is an obstruction to the specific
local repair, not to reconstruction. Reproduction:

```sh
d=research/kalai-short-link-certificates
PLUG_MATCH_FACES='1,2,3;1,4,5;0,3,4;0,2,5' node "$d/make-double-plug.mjs" "$d/cyclic6-ten-bond.dat" /tmp/high-ten.dat
node "$d/verify-high-ten-bond.mjs" /tmp/high-ten.dat
node "$d/verify-closed-h2.mjs" /tmp/high-ten.dat
```

A single gap of the repeated-edge link is the wedge ab * (x0,...,xk).
Its boundary-edge graph is the join of the two-vertex edge with a
path. The only 4-cliques are the original tetrahedra; no filling using
only boundary edges can shorten it. Moreover the endpoint shortcut
x0 xk, when k>1, already exists outside the wedge: the two matchings
of a singular ten-cut use precisely all consecutive event pairs, so
the corresponding a- or b-triangle is a cut triangle outside this
wedge. It cannot be added as an interior edge while leaving the rest
unchanged. Shortening these examples by recognized surgery would have
to move a larger region, for instance one including enough of the
outside chord star. No general extraction or legality theorem for
such a region is established here.

## Small caps for a rigid six-edge bond (two-sided homology)

Assume both closed manifolds have zero mod-two H2 and we have identified all
corners on the triangular bipyramid of a six-edge bond. Denote its apices
by u,v and its equator by abc. In either manifold the two sides of the
bond have H1 zero: apply Mayer–Vietoris over F2, as the separating
boundary is S2 and the whole manifold has H1=0 by duality. If a retained
side contains abc as a triangle, that triangle is properly embedded in
the side, with boundary the equatorial cycle. It separates: its relative
class in H2(side,boundary;F2) is zero by Poincare–Lefschetz duality,
whereas a nonseparating properly embedded hypersurface pairs to one
with a closed transverse path. The two boundary hemispheres lie on
opposite sides of this disk, as is seen in a collar at the equator.
Thus that retained side cannot contain the edge uv.

Existence of abc transfers in either direction. If it exists, its dual
edge together with the three port faces at u gives the closed
tetrahedral boundary of uabc. This is a dual cut, and its counterpart is
closed by the other manifold's zero H2; the missing triangle is
necessarily abc. Whether it is in the selected side is known from its
two incident dual vertices, since abc is not a port of the original
bond. If abc is absent in the retained side, fill using the two tets
uabc and vabc; the only newly introduced non-boundary face is abc. If
abc is present, fill with uvab, uvbc, uvca; the only introduced
non-boundary lower-dimensional simplex not using uv would be a
boundary simplex, so the absence of uv excludes all collisions. The
cap dual graphs and ports agree. These smaller caps can reduce a
minimal comparison when both sides have at least four tetrahedra.
This is a two-sided reduction, not a guarantee for an arbitrary target.

## Stacked rigid boundaries: vertex-free caps, with synchronized repairs

The small-cap argument extends to any identified stacked boundary S.
Take its canonical stacked ball B, with m vertices, m-3 tetrahedra,
no interior edges and m-4 interior triangles. Each interior triangle
is a properly embedded separating disk whose boundary divides S into
two disks. For each such triangle T, whether T occurs in an adjacent
retained side transfers between the two realizations. Indeed T together
with one of those marked disks is a closed mod-two support, hence a dual
cut in one realization. In the other realization the same support is
closed, and the sole non-port triangle has exactly the three boundary
edges of the marked disk. Its selected side is known from the endpoints
of its dual edge in the original graph bond.

Process exactly the interior triangles that occur in the retained side,
performing a 2-to-3 flip at each. At its processing time the triangle
is still present and is still properly embedded, since earlier flips
removed only their own triangles and did not change the triangulated
boundary. Its two opposite vertices lie on opposite open components
of the boundary minus the equatorial cycle: the two opposite tets
occupy opposite local sides of the separating disk, and all vertices
are boundary vertices. Their joining edge is absent in the current
ball. It is also absent in the retained side, because this same disk
separates the retained side by relative duality (H1 of that side is
zero by Mayer–Vietoris). The flip is therefore legal in the ball and
all its newly introduced interior simplices are safe to glue: each
contains the new edge, absent throughout the retained side. This holds
at each step; interior triangles already introduced cannot be
selected later as they contain edges not on the boundary. Thus the
result has no collision with the retained side and uses m-3+r tets,
where r is the number of selected triangles. The choices agree on
both graph realizations. Caps are independently chosen for the two
opposite sides of the bond. The reduction applies as soon as each
cap replacing a side is strictly smaller than that side.

In particular a nonoctahedral eight-triangle spherical boundary is
stacked (a degree-three vertex removes to the five-vertex bipyramid);
its synchronized caps cost 3–5 tetrahedra. This does not establish that
a nonidentity comparison has a completely identified stacked boundary.

For an octahedral eight-face boundary there is a separate sufficient
condition for a four-tet cap. Select an opposite pair u,v. If the
retained side contains a disk of two triangles on the equatorial
four-cycle, that disk separates its two hemispheres, so uv is absent.
The cap around the axis uv uses four tetrahedra. To transfer the
condition, add the two disk triangles to one marked hemisphere and
use the dual cut as before. In the other realization the two non-port
triangles have mod-two boundary the equatorial four-cycle. Each has
three edges and the total boundary has four, so they share one edge
and their remaining four edges are the specified cycle. Thus they
again form such a disk; the diagonal itself need not be identified.
The selected side again transfers from the dual endpoints of the two
triangle edges. Absent these disks, no reduction for general
octahedral boundary is asserted.
