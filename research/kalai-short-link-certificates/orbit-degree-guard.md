# Positive orbit guard from boundary carrier degrees

This finite certificate concerns the same 40-node marked scaffold
and order-three node action as [anchored-cocycle.md](anchored-cocycle.md).
The entire optional graph in this certificate has radius two and at
most 32 original internal edges removed. It is **not** a test of
arbitrary realizations of the boundary or all 40-tetrahedron graphs.

The following eight selected edges (one from each orbit) are
incompatible with any solid-torus filling in that scaffold:

```
18,24   24,25   27,28   17,29
21,29   28,30   22,31   18,32
```

No other edge selections, exclusions, short-cycle cohomology
relations, or chosen meridian are assumed. The independent DRAT check
is run directly on the graph constraints and these eight positive
units. One precursor fixed all 343 edge selectors; after translating
the 73 chosen edges to 25 orbit representatives, the above guard was
extracted and rechecked. There is no claim that it is minimal.

## Why the formula is necessary

Every vertex pair on the marked boundary occurs as an edge. Inside
an actual triangulation the tetrahedra containing a fixed boundary
vertex form the dual of its disk link. At a tetrahedron in this
carrier, the internal carrier degree is three minus the number of
incident boundary triangles containing that vertex. For a fixed
boundary edge, use two minus that boundary-face count instead, since
this link is an interval. If two tetrahedra containing the vertex
or edge share a face, that face contains the vertex or edge: both
labels, when present, belong to both four-sets. Thus the degrees
are those of the induced carriers, and can be gated by simple
vertex-membership indicators.

For every triple of named vertices, a boundary face can occur in
only its designated port tetrahedron. An interior face can occur
either nowhere or in exactly two tetrahedra which are adjacent.
Beyond the scaffold graph constraints, the only fixed edge
selections are the eight orbits. No corner charts are fixed. The carrier
constraints do not require the induced sets to be connected, so
the proof excludes even that relaxation. Positive controls use
the actual named memberships in the genuine seven- and
forty-tetrahedron triangulations.

The counter used here represents “at least j true inputs” for a
processed prefix and encodes the equivalence at every step, including
the initial one-input row. A prior exploratory encoding omitted
the reverse implication of the initial row. That was a relaxation,
not a reason to exclude anything, but it permitted fake degree
assignments. The verifier here uses the corrected equivalence.

The deletion cap is material: removing it while keeping radius two
allows a satisfying assignment to these necessary conditions for
the same eight orbit facts. That assignment is not a certified
triangulation. Do not use this guard outside its exact scaffold
without checking the modified formula.

```sh
node verify-relative-orbit-guard.mjs
node verify-relative-orbit-guard.mjs --relaxed-cap
```

The checker also verifies an independent eleven-orbit guard obtained
on re-entering the same resumed candidate search. It is not needed
for the first eight-orbit result. Both statements have the same
scaffold restrictions. In a separate trial radius two without the
deletion cap allows candidate geometry; full chart checks on that
broader trial remained negative, including the distinct planar-link
obstruction described in [boundary-link-chart-compatibility.md](boundary-link-chart-compatibility.md).

### Exact deletion threshold for a third support

The fixed seed-4, radius-2 edge pool with these eleven orbit representatives
has a sharp separation between graph constraints and the necessary boundary
geometry relaxation:

```
17,25  1,27  9,27  10,27  11,28  12,28
20,28  26,28  22,31  10,32  31,32
```

| Constraints | Excluded by checked DRAT | SAT with all clauses checked |
|---|---:|---:|
| Dual degrees and order-three edge orbits | at most 28 deletions | exactly 29 |
| Same, plus the boundary geometry relaxation | at most 38 deletions | exactly 39 |

The budget tests are monotone, so checking the two adjacent budgets in each
row establishes the exact minimum for that particular relaxation. Run
`node verify-relative-orbit-threshold.mjs` here with CaDiCaL and DRAT-trim.
The second row is not a solid-torus existence statement. In particular the
returned 39-deletion representative fails the additional marked-edge path
constraints. No conclusion is claimed for a different edge pool, action, or
support.

The geometry threshold omits connectivity of the edge links. For the same
eleven representatives, nine certified cycle guards rule out the **entire**
support at cap 39 and at cap 40, not merely the returned cap-39 model.
Each guard forbids four active sides of a cycle all lying in tetrahedra
with the same marked boundary edge. Such tets belong to the edge's link
path, so they cannot induce or even contain a cycle. The guards use
conditional incidences, not fixed memberships or whole-graph blockers.
Run `node verify-relative-orbit-connected-links.mjs` for 39, or add
`--cap40` for 40. Both terminal CNFs were checked by DRAT-trim. The same
nine guards at 41 were not decided within the exploratory time allowance.

At cap 41, adding all 21,960 eligible four-cycle guards for just the
rotation orbit of marked boundary edges `{13, 26, 45}` also yields a
DRAT-checked contradiction. Reproduce with `--cap41`. This larger
certificate is distinct from the nine-guard certificates at 39 and 40.

DRAT core extraction reduced the cap-41 set to **79** cycle clauses
(including four of the nine seed guards). A fresh solve using only those
79 and the original local constraints, followed by independent DRAT
verification, also succeeded. The `--cap41` reproducer now uses this
sparse subset rather than passing the dense family to the solver.

The same 79 cycle clauses also suffice at cap 42 (`--cap42`),
with a fresh solve and DRAT verification. This only extends the exclusion
for the same fixed support and radius-two edge pool.

The same sparse certificate form also excludes cap 43 (`--cap43`).
The fresh proof required a longer checker allowance; DRAT-trim completed
with VERIFIED rather than relying on the solver's UNSAT exit status.

The same sparse constraints independently exclude cap 44
(`--cap44`); this does not make the exclusion budget-independent.

Finally the same 79-guard formula is UNSAT with **no deletion budget** at
all in the radius-two pool. Replay with `--uncapped`; the fresh proof was
accepted by DRAT-trim. This removes the budget hypothesis, but only for
this eleven-orbit support, seed-4 action, and radius-two pool, not for all
possible symmetric marked torus fillings.

### Full edge pool and calibration-anchor census

Two new supports of 16 and 18 positive orbit representatives were learned
from different high-rank no-path models. Both exclude the corresponding
subfamily with no deletion cap and **no radius bound** for the fixed
seed-4 action; replay with `verify-relative-orbit-full-pool.mjs`. Here
the full pool means every pair satisfying the marked-port restrictions
in its entire edge orbit. The finite baseline is connected, so a radius
of its vertex count removes the distance restriction.

For the earlier eleven-orbit support there is also a complete conclusion
on a specified set of anchors: none of the **291 length-seven through -ten
circuits induced in the genuine 40-tetrahedron calibration graph** can
carry nonzero parity in a compatible filling, if its edges are retained.
Orbit closure of the anchor plus the support exceeds a dual degree bound
for 255. Two seven-circuit candidates have an exterior double contact
(which also excludes the shortest essential seven-cycle when it has no
chord; a chord itself splits it into shorter null cycles). Four are sums
of circuits of lengths at most six already in the forced graph. The
remaining thirty cannot even be present with their required support:
the boundary geometry relaxation independently gives DRAT proofs. The
two length-eight cases use nine and six of the eleven representatives.
There is no radius or deletion bound in this census. Verify enumeration
and the two terminal formulas with
`node verify-relative-calibration-anchor-census.mjs`.

These exclusions do not cover circuits using new edges, circuits having
chords in the calibration that disappear in a synthesized graph, or
longer circuits. They do not settle the existence of a marked filling
for the given action.

### All cycles supported on calibration edges

Fix the same seed-4 action and eleven positive orbit representatives.
In the full admissible edge pool with no deletion cap, every mod-2
cycle supported entirely on retained calibration edges is null for
the relative boundary character fixed by the `cbit` rows. Thus it is
zero in solid-torus first homology over the two-element field in a
realization with that character. The marked rotation acts transitively
on the three nonzero boundary characters, so existence can be tested
with this normalization. For the other two characters the corresponding
rotated old-edge sets are null, not necessarily the unrotated set:
the calibration edges need not be rotation-invariant.

The reproducer enumerates all simple calibration cycles with the
orbit-degree condition, including cycles with calibration chords.
Adding edges never reduces forced degrees, so a path prefix that
exceeds a dual degree cannot extend to a feasible circuit. The exact
search finishes after 52,874 prefixes: 705 circuits pass the degree
filter, and 639 have parity not determined to be zero already by
the short-cycle span of the forced graph. A single CNF asks for one
of those 639, with all its edges active and its cochain evaluation
odd. The local boundary geometry, the relative boundary character,
the sparse edge-link guards, and all short-cycle parities are retained.
DRAT-trim verifies the result, both at radius three and without the
radius bound. Run `node verify-relative-baseline-cycle-obstruction.mjs`
(with `--rad3` for the smaller pool). Since simple circuits generate
the graph cycle space, this handles arbitrary mod-2 cycles on old edges,
not just the 291 short induced anchors.

In a realization with the chosen character, the nonzero ambient cochain can therefore be
gauged to zero on every retained old edge: integrate it on a spanning
tree of each component of the retained old-edge graph. Path
independence follows from the proved cycle condition. The remaining
obstruction concerns the quotient obtained by contracting those
components and keeping the new adjacencies. No filling or
nonexistence theorem for fillings has been obtained.

With the old-edge gauge fixed, a simple nonzero circuit with one new
edge consists of that odd edge plus an old-edge path connecting its
ends. An equivalent witness is an active old-edge subset whose only
odd-degree vertices are the two ends: the handshaking lemma forces
the two ends to be in the same component, which supplies a simple path.
For the new adjacency `13,35`, the full-pool formula with this witness
is UNSAT and independently DRAT-checked. Run the baseline verifier with
`--edge-13-35`. This excludes that edge as the sole new edge of such a
circuit, not its presence in a filling or the other new-edge cases.

### Shortest one-new-edge circuits

A second, independent exclusion handles length seven with exactly one
new adjacency, for the same action, eleven positive orbit representatives
and full pool. There are 710 candidate circuits after the orbit-degree
filter. Short-cycle spans eliminate 260. An exterior double contact
already forced on the candidate eliminates 396 more. For the remaining
54, the unique essential seven-cycle consists of the seven consecutive
four-vertex windows. A selected candidate assigns its named boundary
vertices injectively to window slots, and the resulting incidences agree
with the boundary geometry. The selected circuit and its rotated images
must be chordless and lack an exterior double contact: re-marking by
the given graph and boundary rotations transforms a realizable
essential circuit into an essential circuit for another relative chart,
without imposing the same cochain on rotated circuits in a single chart.

That disjunction is UNSAT by independent DRAT checking. The optional
`--outer` form adds the stricter exact three-vertex intersection
constraint for outside tets adjacent to the core, and forbids three
shared core vertices at a nonadjacency. The two forms were checked
independently. Replay with `node verify-relative-one-new-seven.mjs`.
This length-seven result uses no boundary character normalization.
No exclusion at length eight or above is implied here.
