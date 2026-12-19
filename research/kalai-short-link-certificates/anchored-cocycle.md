# Cohomology constraints in a prescribed rotation scaffold

This is a finite obstruction, not a construction or a general reconstruction
theorem. It refers to the exact marked seven-vertex boundary in
[solid-torus-rotation.md](solid-torus-rotation.md). The genuine Pachner
calibration of 40 tetrahedra in that note has just one shortest induced
dual cycle on which the cohomology of the actual solid torus is nonzero.
Its length is eight, and its positions in the deterministic calibration are

    12,22,17,29,30,20,28,26.

We test graphs with the 14 fixed triangle ports of that calibration,
all with one port per marked facet, and a specified order-three
permutation of their 40 dual nodes. The permutation is obtained with
seed 4 by the documented deterministic approximation in the checker;
its order and prescribed port map are verified in the construction.
The optional edges are limited to orbits having an original graph
distance at most two for at least one orbit representative. At most
32 original internal edges can be removed. The **anchored subcase**
requires that all edges of the displayed cycle and its two rotates
are present, and that a nonzero filling cocycle evaluates nontrivially
on at least one of these three cycles. This condition does not require
the cycles to be induced in the candidate graph. The subcase is
empty by the independently checked propositional proof.

## Necessary local constraints

Let *y[t,v]* indicate whether tetrahedron *t* contains boundary vertex
*v*. A marked one-port tetrahedron has just its three port vertices,
and a portless tetrahedron has at most three boundary vertices, by the
complete-boundary argument in the relative notes. For an actual solid
torus every pair of boundary vertices is an edge of the marked
boundary. The tetrahedra on an edge make a path, with endpoints the two
ports for its boundary triangles. The internal degree of a member
of this carrier is 2 minus the number of its marked faces on that edge.
The CNF uses the degree equations without imposing connectedness;
this is a sound relaxation.

Choose a representative *c* for the restriction of the unique nonzero
mod-two filling class to the boundary, using the signed short increments
modulo seven for the baseline meridian. The prescribed marked rotation
acts transitively on the three nonzero boundary cohomology classes,
so one can normalize to *c* by rotating the marking. Transforming a
filling in this way can change which of the three cycles is nonzero;
this is why the anchoring is the disjunction over its full orbit.

In each tetrahedron a primal cocycle is a coboundary. Take potentials
*p[t,v]* on its vertices with that coboundary, then for two labels *u,v*
in that tetrahedron require

    p[t,u] + p[t,v] = c(u,v) .

A cohomologous filling cochain gives precisely the chosen boundary
edge representative (extend a boundary coboundary to the other
vertices arbitrarily). On two adjacent tetrahedra, the potentials
differ by a constant *lambda[e]* across their common face. If both
tetrahedra contain a particular boundary vertex, the vertex lies in
their common face, so the corresponding potential difference equals
*lambda[e]*. This dual edge cochain represents the filling class on
the geometric dual graph. Actual fillings therefore satisfy the
active-edge and membership-gated XOR clauses. No potential choices
or graph symmetry are assumed in the triangulation itself.

## Independently checked subcase

Each added guarded constraint is that a particular length-at-most-six
cycle has zero *lambda* sum, conditional on all its cycle edges being
present. The classification in [short-homology-ports.md](short-homology-ports.md)
proves this for induced short cycles; a noninduced short cycle splits
along its chords into shorter cycles, so the edge guard is sufficient.
The checker does not block any entire graph model as part of its proof.
It uses a first model only to select these universally valid constraints.
It then checks the terminal CaDiCaL derivation with an independent
DRAT checker. The successful run used 53,381 initial variables and
157,347 clauses; 55 guarded short-cycle relations followed by verified
UNSAT. It does not use the previous 41 port-patch mask table.

Dropping the anchoring nonzero disjunction leaves a much larger
search. In the related bounded run with the port-patch table retained,
25 graphs keeping the cycle edges were checked without finding a
filling, not an exhaustion. The first seed-2 action cannot keep that
cycle orbit at all, since it would require degree six at one portless
node; it is not evidence for a homology obstruction. Missing the
anchor edges, or a filling whose nonzero class evaluates trivially on
all three protected cycles, is outside this certificate.

```sh
node verify-relative-anchored-cocycle.mjs
```
