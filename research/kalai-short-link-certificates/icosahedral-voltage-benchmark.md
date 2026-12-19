# A symmetric 960-tetrahedron obstruction to current one-sided reconstruction

The binary icosahedral unit quaternions act by left multiplication
on the 600-cell vertices and tetrahedra. The generator
`verify-icosahedral-voltage-benchmark.mjs` represents twice the
quaternion coordinates in Z[phi], and verifies the supporting
hyperplane of every facet of the original convex 600-cell in exact
integer arithmetic. Its 600 tetrahedra have five free orbits;
their quotient dual is K5.

The script applies three equivariant 2-to-3 moves (one orbit of
120 lifts each), giving a sphere with 960 tetrahedra and 8 facet
orbits. Each lifted move is legal: its two source facets are in
different orbits, its opposite edge is absent, and the new edge
orbit has size 120. Thus the lifted supports are interior-disjoint
within a simultaneous step and their new edges are distinct.
A fixed quotient face is specified by its tetrahedron endpoints,
opposite corner indices and the group element used for its lift.

### Reproduction

```sh
node verify-icosahedral-voltage-benchmark.mjs
node verify-icosahedral-voltage-benchmark.mjs --emit > /tmp/icosahedral-960.txt
python3 verify-taint-peel.py /tmp/icosahedral-960.txt
node verify-marked-pachner-reduction.mjs /tmp/icosahedral-960.txt --arbitrary-target
```

The last two commands report residual dirty rank **241**. The marked
checker makes no reduction or split in the arbitrary-target mode.
Thus this is an actual sphere that survives those reconstruction
tests, unlike the earlier 85-tetrahedron example and the tested
Pachner variations near it. Residual rank is not evidence that a
distinct realization exists.

The first command verifies a complete finite negative result within
the subgroup-invariant search: if the face-corner comparisons are
constant on each of the binary-icosahedral orbits, the only
realization with the given marked facet dual graph is the initial
one. Here a marked corner of a tetrahedron is determined by its
opposite ridge. The set of admissible permutations on each face
comes from the forced short-edge marks (Section on small links in
`reduction-small-links.md`). There are 49,152 combinations of these
quotient permutations. The checker exhausts them with rollback
of corner-equivalence merges: it rejects a partial assignment if
two corners of a tetrahedron would become identical. For a completed
assignment it checks distinct tetrahedra, all face multiplicities,
and the entire facet dual graph. It visits 878 branches, rejects
440 partial ones, and retains only the identity comparison.

This does **not** establish reconstruction for this example against
arbitrary targets: one cannot assume the group's graph automorphisms
lift to the unknown target triangulation. A candidate would have
to break this symmetry. In a separate unrestricted prototype a
global corner-merging search hit its 50,000-branch limit; the exclusion
of orbit-constant comparisons does not justify skipping that search.

## Why the voltage setup is useful

For a face-pairing multigraph, use one sign-consistent group voltage
per oriented dual edge, with tree-edge voltages normalized to the
identity. Changing the tetrahedral corner maps changes which
dual cycles are links of primal edges, not the voltage-labelled graph.
If both realizations give identity voltage on all their edge links,
the same dual graph cover extends across their two-skeleta and
closed vertex links. To obtain a Kalai counterexample, both lifted
complexes must be genuine simplicial complexes and one must be
a 3-sphere. Compatibility of the edge relators alone is insufficient:
small cyclic-voltage searches produced compatible cases with
identically labelled or repeated tetrahedra in the lifts.

## Full arbitrary-target reconstruction by edge-link word propagation

The fixed-point taint tests leave rank 241, but the example is in
fact rigid against arbitrary closed combinatorial 3-manifolds. The
following additional constraint is independent of source or target
homology.

For each source primal edge, take its cyclic list of incident
tetrahedra. The corresponding dual graph on these tetrahedra is
exactly an induced cycle: a shared ridge of two tetrahedra both
containing the edge necessarily contains the edge. A potential
target assigns a permutation to every dual ridge, relative to the
marking of corners by the omitted ridge. For a word in the modes
on this particular old edge cycle, identify the face corners
using only the prescribed cyclic glueings. These identifications
must hold in every actual target; the actual target can identify
additional corners, but cannot unidentify any of these. Reject a
word if this minimal quotient collapses a tetrahedron corner,
identifies two consecutive tetrahedra as the same tetrahedron,
or makes nonconsecutive tetrahedra share a whole ridge. Each of
these obstructions persists under further vertex identifications.
Consecutive tetrahedra already share the prescribed ridge, so
a surviving quotient realizes exactly their marked cycle
adjacencies on this subgraph.

Keep the surviving words as a finite table for the edge. A
face mode must extend to at least one surviving row of every
table incident to the face. Repeatedly delete all modes without
such support. This never deletes a mode of an actual marked
realization. If only the identity remains at every face, corner
transport in each connected vertex star forces precisely the
original global vertex identifications and the marked graph
identification lifts to a simplicial isomorphism.

On the 960-tetrahedron source there are 1,080 nontrivial tables.
In a deterministic Gauss-Seidel ordering the number of undecided
faces is 1080, then 317, then zero. The JavaScript program joins
corner copies recursively and checks cyclic adjacency. A second
Python implementation develops each open link path from scratch,
then closes the last face and independently computes the tables
and their propagation. It returns the same three decisive
rounds. Neither program assumes the target symmetry, orientability
or homology. This supersedes the above unresolved unrestricted
prototype for this particular benchmark, not the general conjecture.

```sh
node verify-icosahedral-voltage-benchmark.mjs --emit > /tmp/icosahedral-960.txt
node verify-edge-link-word-peel.mjs /tmp/icosahedral-960.txt
python3 verify-edge-link-word-peel.py /tmp/icosahedral-960.txt
```

### A nearby benchmark that also survives edge-word pruning

Adding `--hard` applies a fourth equivariant move, now a legal
3-to-2 orbit, to the 960-tetrahedron sphere. Each epicycle of
three old tetrahedra has its vertices in three distinct facet
orbits, its opposite triangle is absent, and the new triangle
orbit has 120 members; thus the lifted supports are disjoint
and the constituent moves preserve the sphere. The resulting
sphere has 840 tetrahedra and seven facet orbits.

The older arbitrary-target marked test ends at rank **361**.
The edge-link word verifier leaves **1680** face domains ambiguous
from its first round and makes no individual-mode deletion.
Nevertheless the orbit-constant search again proves uniqueness
within its scope (147,456 quotient choices before pruning).
The individual-table test does not settle the arbitrary-target case.

```sh
node verify-icosahedral-voltage-benchmark.mjs --hard
node verify-icosahedral-voltage-benchmark.mjs --emit --hard > /tmp/icosahedral-840.txt
node verify-marked-pachner-reduction.mjs /tmp/icosahedral-840.txt --arbitrary-target
node verify-edge-link-word-peel.mjs /tmp/icosahedral-840.txt
```

## Pair-link charts settle the 840-tetrahedron benchmark

Join the word tables of two incident primal edges on their
common ridges. For each agreeing pair of rows, impose all their
face identifications, and forced face identifications internal to
the union of their tetrahedra. If the minimal quotient collapses
a tetrahedron, repeats one, or introduces an unmarked dual
adjacency, reject the pair. Further equalities cannot repair
any of these violations. Delete a row if it has no surviving
partner. Multiple rounds revisit the affected pairs.

The 120 pair-orbit representatives are sufficient: a deleted
row translates to an impossible row under each action on the
source. Transport conjugates the ridge permutations by the
corner actions, and inverts the permutation if the oriented
ridge is reversed. This only exploits invariance of the set of
compatible assignments, not invariance of individual assignments.
Both implementations reconstruct the row transports explicitly.

Across eight edge-orbit row tables the JavaScript checker goes
496 to 14 to 8, the Python checker 496 to 10 to 8, with a
different pair visitation order. Each ends with the identity
word for every edge. Thus this benchmark is rigid with respect
to arbitrary closed combinatorial 3-manifold targets, without
any target symmetry, orientability, or homology assumption.
This is an exact benchmark result, not a general completeness
claim for pair charts.

```sh
node verify-icosahedral-voltage-benchmark.mjs --hard --chart > /tmp/icosahedral-840-chart.json
node verify-pair-link-word-peel.mjs /tmp/icosahedral-840-chart.json
python3 verify-pair-link-word-peel.py /tmp/icosahedral-840-chart.json
```
