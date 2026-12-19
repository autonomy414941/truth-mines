# Short-cycle homology of a marked relative dual graph

This is a necessary-condition test for an actual triangulated solid torus with
the seven-vertex boundary and its 14 identified ports (see
[solid-torus-rotation.md](solid-torus-rotation.md)). It does not assume the
rotation lifts to a simplicial map. It can exclude a prescribed graph without
recovering its unknown corner charts or choosing an integral meridian.

## Relations valid in every realization

Use the ordinary geometric placement of the dual graph, by tetrahedron and
shared-face barycenters. A cycle of adjacent tets whose cyclic polygon can be
triangulated by diagonals such that each triangle of indices corresponds to
three tets containing a common vertex is nullhomotopic in their union.
Indeed the corresponding simplex faces form a nerve of the cover by the
tetrahedra: every nonempty intersection is a simplex. Equivalently the
dual walk can be filled by drawing each diagonal through the intersection
of its two tetrahedra, and filling each triangle through the triple
intersection; affine interpolation within the tetrahedra and their faces
makes these choices compatible. No regularity assumption about a
complement is needed.

For lengths 3 through 6, every induced cycle admits this triangulation. For
length 7 the sole exceptional type, up to names and cycle order, is the
seven cyclic windows of four consecutive vertices. The exact enumerator
starts with four named vertices. Each consecutive tetrahedron deletes one
vertex and adds either a previously seen vertex or the next fresh label.
It imposes intersection size at most two on nonneighbors and intersection
three on the closing pair. All possibilities after fixing the first four
names are therefore covered. A polygon dynamic program certifies a disk
by splitting at the triangle incident to a specified outer side. The
counts, with fixed first tetrahedron and no quotient by permutations of
its labels, are (16,16), (12,12), (36,36), (396,396), (2748,2724) for
(total, with a disk). All 24 exceptions have the seven different supports
of four successive tetrahedron indices.

An exceptional cycle can have nonzero mod-two class only if every external
dual node has at most one neighbor in it. Its seven cyclic windows are the
usual seven-tet solid torus: in the infinite stack the tetrahedron windows
are indexed by consecutive integers, and taking the period-seven quotient
gives this triangulation. Its core circle generates first homology. The
complete graph of its seven vertices has a mod-two representative for the
nonzero core class: lift an oriented edge by the unique step between -3
and 3 with its residue modulo 7, and take the wrap number modulo 2.
A triangle charge is zero precisely when the sum of the three steps is
zero (the possible sums are -7, 0, 7). The only four-sets on which all
triangle charges vanish are exactly the seven core tetrahedra. If the
exceptional cycle is nonzero in a filling, the restriction of the ambient
nonzero class to the core is this class. Thus an outside tet has at most
three core vertices, else all its faces would force a permitted four-set
already in the core. At most one adjacency is then possible, since only one
core tetrahedron can have its shared boundary triangle. This proves the
extra length-seven relations. The finite four-set test is in the Python
checker. We use these relations only over F2; no homotopy claim is made
for the exceptional case.

## Boundary restriction without corner charts

For a boundary edge, its tetrahedral carrier in a triangulated solid torus
is an induced dual path between the two triangle ports, possibly length
zero. Intersecting with the boundary gives the endpoints, and every tet
containing this edge lies on the path because the edge link is an interval.
An adjacency of two tets containing a fixed edge must use a face containing
it, so the path is induced. For a given boundary edge, a one-port tet can
occur only if that port contains both labels; a two-port tet has exactly
the four known boundary labels. A tet with four boundary vertices always
has two ports: the only possible four-sets are the seven cyclic windows
up to rotation of the three norm-one meridians, as established in the
relative boundary analysis. Other meridians admit no such four-set.
Thus a port-free tet cannot lie in paths for two disjoint boundary edges.
For edges sharing one endpoint, the common tets must contain their union
triangle. For a boundary triangle there is exactly its unique port tet;
otherwise there are at most two, which must be adjacent if both present.
These pair constraints are necessary, not a claim of sufficiency.

Any ambient cohomology class determines a linear functional on the cycle
space of the dual graph, trivial on the certified relations above.
Surjectivity of dual graph first homology onto manifold first homology
follows by adding the dual 2- and 3-cells of interior faces, or by moving
loops off the primal 1-skeleton in the interior. Compute a graph cochain
representative by evaluation on the fundamental cycle for each edge
using one root path per vertex. Evaluate it along each candidate boundary
edge path. This is the resulting cochain on the boundary dual graph, up
to gauge at the triangle ports: a genuine path can be pushed to the
crossing of this boundary edge in its star, relative to its port ends.
The seven boundary dual faces require this assignment to be closed. Mod
gauge, an actual solid torus gives a nonzero restriction class. Rank zero
in the graph quotient or no surviving nonzero boundary class therefore
excludes a solid torus. More generally on a graph with the marked
rotation, the set of admissible nonzero boundary classes is invariant,
since the graph relations, route lists and conditions are equivariant
(the choice of root paths changes only the gauge). The rotation is a
3-cycle on the three nonzero classes; a nonempty admissible set must
contain all three.

The enumerator uses BigInt elimination and only asserts rejection when
path and assignment enumerations are complete. A capped search is
inconclusive. Its minimal 7- and asymmetric 40-tet calibration recover one
nonzero class each, not exclusions. The 40-tet case has graph cycle rank
34 and 33 independent imposed relations; pair compatibility reduces every
one of its 21 edge route domains to a singleton. On the same 628 distinct
marked graphs used by the earlier collective CNF, the independent
graph-and-homology method excludes all 628: 455 have no pair-compatible
route family, 166 have quotient rank zero, and the last 7 (ranks two or
three) have no nonzero boundary class. That last set has no compatible
nonzero *closed* boundary class even without invoking rotation. None of
these bounded counts decides the existence of a marked symmetric solid
torus in general.

```sh
python3 verify-short-homology-carriers.py
node verify-relative-short-homology.mjs
```

## Relative cuts and a limitation of short-cycle rank

Adjoin one exterior node, joined to each tetrahedron by its marked boundary
ports (possibly parallel edges). For any set of tetrahedra the augmented
edge cut lists the actual faces of the boundary of that mod-two 3-chain,
including its boundary triangles. A nonzero closed triangle support has
at least four faces. With exactly four it is the boundary of a
tetrahedron, by the four-face argument in [reduction-small-links.md](reduction-small-links.md).
The exterior-rooted side of such a cut is a ball. To see this also
when the sphere uses some original boundary triangles, first add an
exterior collar to the solid torus: the sphere is now interior, separates
off a ball by irreducibility of the solid torus, and the collar lies on
the other side. An interior sphere bounds a ball, for instance by lifting
to the universal cover (a solid cylinder), using PL Schoenflies there
and projecting its bounded side. Deck translates of the bounded ball
have disjoint boundaries, hence either disjoint interiors or nested
ones; proper nesting is impossible because translation preserves volume.
The bounded balls lie in the cylinder since its complement connects to
infinity. The side not containing the collar consists exactly of the
tetrahedra separated from the augmented exterior.

Two such tetrahedral spheres share at most a face, edge or vertex
unless equal. Each sphere minus that intersection is connected and lies
on just one side of the other sphere. Their enclosed interiors are
therefore disjoint or nested, so the corresponding graph sides are
laminar. Maximal nonsingleton sides can be replaced simultaneously by
one tet with their inherited ports; a duplicate outside tet on the
same four vertices would close up a spherical component and cannot
occur in this connected solid torus. Thus crossing four-cuts or
sub-four cuts obstruct realizability, and the simultaneous quotient
is safe and equivariant under a marked graph symmetry. The script
uses fundamental-cycle edge signatures: a subset is a cut iff their
xor is zero. Four-cuts are paired equal two-signature sums.

However no fixed bound on cycle length ensures that the quotient rank
equals the true first Betti number, even *after* relative four-cut
reduction. Start with the seven-tet torus, remove the interiors of two
adjacent tets together with their common face, and replace their
bipyramid by the complement of the analogous pair in the sphere
`C_m * C_n` for arbitrarily large `m,n`. Match the three equatorial
vertices and both apices. The latter complement is a 3-ball, and there
is no extra face on its five marked vertices: the two different apices
are at cyclic distance two in one factor and have no edge between them.
The marked torus and its true homology are unchanged.

The sphere dual is the toroidal grid. The new graph contains that grid
minus an adjacent pair; projection of any dual walk to the original
grid fixes grid edges, collapses the five old tets to one removed
endpoint, and replaces either of the interface edges by a path of
length at most two using the removed edge. Thus when `m,n > 2L` neither
coordinate winding changes on a cycle of length at most `L`. Complete
rows and columns avoiding the removed pair give two independent winding
numbers, independent of the actual torus homology since these loops
lie in the inserted ball. Consequently killing any selection of
universally null length-at-most-`L` cycles leaves rank at least three.

This example has no nonsingleton augmented four-cut. In the full
toroidal grid any four-cut isolates a vertex: a partial row or column
contributes at least two crossing edges, so either the cut has more
than four edges or there is only one partial row and column, forcing a
singleton on one side. If the candidate augmented cut in the glued
graph contains only grid tets, its cut size equals that of the same
set in the original grid. If it also contains old tets, those form a
five-node path, with two exterior ports at each node. Two or more old
tets already contribute at least four ports and an extra path edge
(or at least six ports), so at most one can occur. A single old tet
with a nonempty grid set has cut size at least four plus the grid cut
size minus two, hence at least six, since it has at most one interface
edge. This proves the obstruction remains after every relative
four-cut collapse. The two-tet replacement is itself a six-cut; this
does not preclude a stronger method based on larger cuts or joint
boundary constraints. The standalone script also contrasts a one-tet
replacement, where the extra two directions disappear under exactly
one four-cut collapse.

```sh
node verify-relative-four-cut-reduction.mjs
```

For the six-cut obstruction one does not need to group the six ports
into the two sides of a bipyramid. A six-face closed support is always a
triangular bipyramid boundary (classification in
[reduction-small-links.md](reduction-small-links.md)). Thus the augmented
exterior-rooted side is a ball by the same collar and irreducibility
argument. Every internal dual cycle in that side is null, so add its
cycle space to the universal linear constraints without contracting
anything and without assuming the six ports are individually
recognizable. Overlap of six-cut sides causes no conflict: each cycle
relation is independently valid. For small graphs the script enumerates
six cuts by pairing disjoint triples of edges with equal xor signature;
it also accepts an explicitly checked six-cut on larger calibrations.
The bipyramid replacements above have rank one after adding the 6-ball
relations. Applying all six-ball relations to the 628 suite did not
improve its rejection counts. It remains open whether any bounded-cut
version would suffice after including global boundary route constraints.

### Rank-free boundary restriction and reducing a six-port block

The updated route solver adds two constraints on a completed route family.
If paths force both endpoints of a boundary edge into a tetrahedron,
then that tetrahedron must be on the route of that edge. Also all cycles
in the graph induced by tetrahedra known to contain a fixed boundary
vertex are trivial: the graph embeds in that vertex's entire star.
These give graph cohomology relations particular to the route family.

For the seven closure conditions around boundary faces, and the additional
star relations, reduce the gauge-normalized boundary evaluation rows
modulo their span. The dimension of the resulting evaluation space is
at most two because the boundary is a torus and we have imposed all
seven face relations. Enumerating its at most four possible output
classes, rather than all functionals on the entire graph quotient, removes
the quotient-rank cap. Route-family search still reports its cap
separately. This refined checker independently rejects the same 628
graphs: 541 by route consistency, 86 by quotient rank zero and one by
absence of a nonzero boundary class at rank three. The previous more
elementary split was 455, 166, seven respectively.

A recognized six-cut can also simplify the route search itself. Replace
the inside ball by the cone on the bipyramid sphere, with a new interior
apex. Its six tetrahedra have the triangular-prism dual. The six face
ports can be matched by ten unordered partitions into triples and six
bijections pairing the two triples, for 60 possibilities. Every true
replacement occurs in this list without knowing its corner assignments.
The capped graphs preserve the original marked boundary and its
restriction class whenever their replacements are actual. Therefore if
an exact test rules out a class in all 60, it also rules it out in the
original graph. A marked symmetry of the original graph need not lift
to an individual capped graph, so the comparison takes the union of
all surviving classes in fixed boundary coordinates before using symmetry.
For the explicit two-tet replacement family, the 8x8 graph defeats the
direct search cap. Among its 60 small graphs, 59 fail the route
conditions, and the remaining graph yields precisely the true class
of the original seven-tet torus. The same 60 capped graphs arise for
every grid size in the family.

```sh
node verify-relative-six-cap.mjs
```

## A prime-scaffold survivor of the edge-only test

The stored 40-node fixture has a verified port rotation. If one tests
joint boundary-edge carriers and cohomology without testing boundary
**vertex** carrier degrees, precisely one route family survives, but
all three nonzero cohomology classes are possible. Thus uniqueness of
the routes alone, in higher quotient rank, does not force the meridian.

This graph is not realizable. The routes force boundary vertex 1 into
node 14 and all four neighbors 7, 13, 17 and 19. These assignments
follow directly from the routes for boundary edges (1,5), (1,6), (1,3).
However node 14 has no boundary port, and must have exactly three
neighbors in the carrier of a known vertex. In general the tetrahedron
on a boundary vertex yields one triangle in its link disk; its degree
in the induced carrier is three minus the number of port triangles
containing that vertex. Thus the degree is forced by the marked graph,
not by an unproved chart choice.

The updated test propagates these degree equations and carrier
connectivity from labels forced by each completed edge-route family.
The fixture is rejected, and the 628 cases are again independently
rejected (620 without a route family passing the vertex checks and
eight by rank zero). Both genuine positive calibrations and the
six-cut regression give the same nonzero boundary classes as before.
Separately, two larger necessary-condition CNFs for this same
40-node fixture, based on corner charts and global boundary routes
respectively, were independently DRAT-verified UNSAT. The inexpensive
regression relies only on the standalone graph test.

```sh
node verify-relative-star-degree.mjs
```

### Bulk encoding of the length-six relations

For every unordered pair of graph vertices use one bit for the parity of
an active walk of length at most three between them. Each active edge
and each active two-edge path determines its pair bit. For a pair with at
least one active two-edge path, extending its pair bit by an active edge
determines the parity bit of the new pair. Two-edge connections are
aggregated before extension, so the construction does not enumerate all
three-edge paths separately.

For fixed selected edges, the projection to the original edge bits is
exactly the annihilator of the simple circuits of lengths 3 through 6.
In one direction, splitting a circuit at two vertices into two paths of
length at most 3 gives equal parities. In the other direction, the
concatenation of any two such walks is a closed walk of length at most
6, a mod-2 sum of simple circuits in that range after canceling
backtracks. Thus its parity is zero and the pair bit is well-defined.
The bit can be arbitrary when no active walk constrains it. Auxiliary
bits record existence of two-edge paths and enforce the chosen parity
with gated XOR clauses. No length 7 or longer relation is implied
solely by circuit length.

See `short-path-parity.mjs` and `node verify-short-path-parity.mjs`.
The latter checks odd/even parities on the 6-cycle and an odd parity on
the 7-cycle with SAT witnesses and DRAT. This is a general encoding of
the already proved short relations, not a new geometric obstruction.

### The calibrated 8-circuit anchor vanishes on its own orbit

For the seed-4 action the anchor and its images, in traversal order, are

```
12 22 17 29 30 20 28 26
14 37 39 27 28 20 35 17
16 25 26 36 35 20 30 39
```

If the anchor is present in a graph invariant under this action, the
union of these edges is present before imposing any other support.
Inside that union the first row is the mod-2 sum of the following
three circuits (closing each row):

```
12 22 17 35 36 26
17 29 30 20 35
20 28 26 36 35
```

Each is null in any simplicial filling by the length-six theorem.
The rotated decompositions prove the same for the other two rows.
Thus no circuit in this specific orbit can be the nonzero solid-torus
class. Unlike the earlier bounded SAT anchor test, this argument has
no radius, deletion budget, extra required orbit, or SAT assumptions.
It does not exclude different anchor circuits or a filling whose
nonzero class is represented elsewhere. The edge identity and action
can be replayed with `node verify-anchor-orbit-xor.mjs`.
