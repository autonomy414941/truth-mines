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
