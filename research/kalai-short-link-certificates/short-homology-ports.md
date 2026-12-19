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
