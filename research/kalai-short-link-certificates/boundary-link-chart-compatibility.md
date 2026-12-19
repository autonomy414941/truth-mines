# Compatibility of relative vertex-link charts

Consider the marked dual graph of a solid torus with the fixed
seven-vertex boundary. The induced carrier of a boundary vertex is
the facet dual of a triangulated disk. Coning its boundary cycle
adds six triangles. In the dual this adds a six-cycle, with its six
nodes joined to the selected disk nodes via the appropriate marked
ports. The arrangement of the six ports follows the given boundary
triangles. The capped link is a simplicial 2-sphere, so its dual is
cubic, planar and 3-connected.

The planar embedding is unique up to a global reflection, and its
face boundaries are exactly its peripheral circuits (induced and
nonseparating); see [Whitney](https://doi.org/10.2307/2371086)
and [Tutte](https://doi.org/10.1112/plms/s3-13.1.743). One need not
choose compatible orientations between two different vertex links.
A face boundary in the dual names an actual vertex of the capped
link, other than the additional cone vertex when restricted to
original tetrahedra. At a triangle of the link, the corner named by
one of the three incident dual faces is opposite the graph edge
not used by that face boundary. Thus each link chart identifies
individual corners of the original tetrahedra by their omitted-face
slots. The boundary labels are known by matching the ring of
new triangles.

If two chosen vertex-link charts name the same original tetrahedron
corner, their names must be identified. This is true for a
boundary port slot as well as for an internal adjacency. It gives
an additional necessary condition beyond all disks separately
being planar. One may use just the corner opposite each marked
triangle: this is the interior tip of the port tetrahedron.

## An exact failure of separate link tests

One graph in the wider 40-tetrahedron experiment, without the cap
on original graph deletions, has rank seven in the short-cycle
quotient. Its boundary route family is unique and admits all three
nonzero mod-two boundary restriction classes. The disk carrier
degree conditions and ring planarity are simultaneously feasible:
for boundary vertex zero there are two candidate disk carriers
(of sizes 16 and 18), and for every other boundary vertex there
is exactly one. All are planar with the prescribed port cycle.

Nevertheless there is no compatible joint chart. Let the three
tip names be the interiors of the boundary port tetrahedra
indexed 5, 0 and 4, carrying faces 026, 346 and 013 respectively.
In the disk chart at boundary vertex 6, the first two tips are
the same link vertex. In the disk chart at vertex 3, the second
and third tips are the same link vertex. But in **both** charts
at vertex 0 the first and third tips are different vertices.
Thus the three requirements contradict one another. The program
enumerates the degree carriers, checks 3-connectivity, constructs
a spherical rotation system, checks its facial boundaries again
as peripheral circuits, and verifies this exact three-chart
conflict. The independently constructed corner-chart CNF for the
same fixture was also UNSAT with a checked DRAT derivation.
A positive verification reconstructs the chart slots and matches
their actual corner labels in the genuine 40-tetrahedron calibration.

This does not show that every marked graph passing the route tests
has unique disk charts, or that matching all boundary charts
determines internal triangulation data. It isolates the next
obstruction in a candidate which passes the individual tests.

```sh
node verify-relative-link-chart-compatibility.mjs
```

### The tip equalities can be guarded locally

An explicit facial circuit in the capped cubic link can be certified
without fixing the whole link. Require its cycle edges and its unique
external spoke at each cycle node, and give a tree outside the cycle
that connects all spoke endpoints. Require membership in the link for
the real tetrahedra used in this certificate; the cap vertices and
edges are determined by the boundary marks. Cubic degree now saturates
every cycle node, so no chord can exist, and every component of the
complement meets a spoke because the whole link is connected. The
exterior tree therefore makes the circuit peripheral in any compatible
completion. It must be facial. For the inequality at vertex zero only
one tip circuit is needed: the other port's tip is not that corner of
the circuit. Together with the equality circuits at 3 and 6 this
uses 35 or 38 distinct ordinary graph edges, depending on the two
possible vertex-zero profiles, as well as positive membership in the
respective link charts. These are conditional relations on geometric
membership variables, not unconditional 35- or 38-edge graph bans.
