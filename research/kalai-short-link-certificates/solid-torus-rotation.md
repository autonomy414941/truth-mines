# A relative solid-torus target for marked sphere reconstruction

A boundary port of a tetrahedral dual graph with boundary is a
boundary triangle and its incident tetrahedron. Consider two
simplicial solid-torus fillings A and B of the same boundary
triangulation T and with the same marked meridian m. Suppose their
dual graphs admit an isomorphism carrying the port of each
triangle t to the port of f(t), for a simplicial automorphism f
of T. The isomorphism need not come from a map of the fillings.

If m and f(m) have geometric intersection one, this gives a
pair with the same dual graph, one a sphere and the other not.
Double A by the identity, and glue the unchanged A to B via f
from the A boundary to the B boundary.
The first manifold is a product of S^2 with S^1; the second is
the genus-one Heegaard gluing with intersection one, hence is S^3.
The graph isomorphism acts by the given port map on one half
and by the identity on the other half.

There is also a direct target for marked sphere reconstruction.
If m and f(m) both meet some primitive slope l once, use the
same third filling with meridian f^(-1)(l) as the unchanged half.
Glue this half to A by the identity and to B via f, in both cases
mapping from the unchanged half. For the identity gluing the intersection is m with f^(-1)(l),
equal to that of f(m) with l. For the f gluing it is m with l. Both manifolds are S^3. An extension of the marked
dual isomorphism would carry the changing half onto the changing
half and induce f on its boundary, since the boundary triangles
are prescribed and each boundary vertex is the intersection of
its incident triangles. This is impossible: the kernels of the
two boundary-to-solid-torus homology maps are both generated
by m, and f does not preserve m. This would refute the marked
extension assertion of Ceballos--Doolittle Conjecture 1.2, though
not necessarily reconstruction up to unmarked isomorphism.
The sphere/non-sphere version addresses their Question 7.6.
See https://doi.org/10.1007/s00454-025-00733-6.

For either construction, first attach a simplicial product
collar to each filling. Over each boundary triangle use a
triangular prism; cone its four-corner side rectangles from their
centers, retain the two triangular ends intact, and cone the
boundary of the prism from its center. This is compatible across
shared rectangles and functorial for every simplicial automorphism
of T. After attachment the only simplices on the outer boundary
vertex set are boundary simplices. The closed gluings therefore
give genuine simplicial complexes with no accidental repeated
faces, and the port isomorphisms extend over the added collars.

## An explicit boundary and three slopes

Use the seven tetrahedra (i,i+1,i+2,i+3) on labels modulo 7.
They result from gluing the end faces (0,1,2) and (7,8,9)
of a seven-tetrahedron linear stack, which is an orientable
solid torus. Any simplex of the infinite stack lies in an
interval of length at most 3. Thus if two projected simplices
have the same vertex set modulo 7, their signed pairwise
differences already agree (they are between -3 and 3), so the
simplices differ only by translation by 7 times an integer.

The boundary consists of the triangles (i,i+1,i+3) and
(i,i+2,i+3). Its triangular lattice has steps e1, e2, e1+e2,
projecting to increments 1, 2, 3, so its period lattice is
{(a,b): a+2b = 0 modulo 7}. The meridian is (-2,1):
the integer signed label increments extend across the interior
triangles of the stack, and the resulting boundary character
(a+2b)/7 measures winding around the solid torus, as witnessed
by the cycle of seven consecutive unit steps. Multiplication by
2 on labels acts on lattice steps by e1 -> e2 and
e2 -> -e1-e2. It is a boundary simplicial automorphism and
takes m=(-2,1) to (-1,-3), then to (3,2). Each pair has
absolute determinant 7, hence intersection one in the period
lattice of index 7. The third filling can thus be a relabeling
of the same explicit stack, since taking l=f^2(m) makes the
unchanged filling have slope f(m).

## Exclusions and a calibration

If every tetrahedron has at least two boundary triangles, the
port map determines its vertex set by their union, and extends
simplicially across the whole filling. Such an isomorphism
cannot change the meridian between equal-meridian fillings.

At the opposite extreme, the literal cone graph on this
boundary cannot be reinterpreted as a solid-torus filling.
There is one port per tetrahedron, and adjacent boundary
triangles F,G also index adjacent tetrahedra. In a purported
filling the extra corner of F cannot belong to G: otherwise G
would be a face of two tetrahedra, although it is a boundary
face. Symmetrically the extra corner of G does not belong to F.
Sharing three vertices now forces the two extra corners to
coincide. Connectivity forces one apex for the whole torus,
whose link is T, not a sphere.

An exploratory relative Pachner search uses the sum of absolute
changes in the distances between unordered port pairs under
the label rotation. The accompanying script replays its best
observed sequence, giving a 40-tetrahedron solid torus and
score 12, not zero. This score is only a necessary test.
Indeed arbitrarily many product collars make the score exactly
zero without changing the meridian: a sufficiently long stack
of collars keeps every shortest path between outer boundary
ports away from the original filling. The collar stack itself
is f-equivariant. Thus distance invariance, or invariance of
bounded graph neighborhoods near the boundary, cannot establish
existence of the required graph isomorphism.

The open step is an exact port-preserving graph isomorphism
with this prescribed rotation and matching meridians, or a
theorem proving such an isomorphism cannot exist. No sphere
counterexample or general reconstruction proof is claimed.

The optional `--bounded-search` replay verifies 1,773 distinct
generated filling charts (through seven moves, with at most
three added interior labels and using only 1-to-4, 2-to-3,
and 3-to-2). It removes duplicate states by relabeling interior
vertices and by meridian-preserving boundary translations and
negation. It finds zero collisions in the necessary port distance
signature across the generated filling pairs, testing the
twists 2i+s and -2i+s. This is an exact exclusion within that
finite move search, not an enumeration of all small solid
tori. The replay without the flag verifies just the 69-move
calibration path.

Stellar subdivisions of the cone's tetrahedra do not escape
the exclusion. In any manifold realization of the marked
subdivided graph, the last 1-to-4 move is a clique of four
tetrahedra. Four distinct four-sets meeting pairwise in three
points either all contain a fixed three-set or are contained
in a five-set: comparing the first two, any further member
not containing their common triple must contain both of their
distinct extra vertices and two of the triple. A member
containing the triple and another vertex outside the five-set
would then meet this member in only two points. The fixed
triple is impossible in a manifold with boundary. In the
five-set case the four tetrahedra form a cone over the boundary
of a tetrahedron. The common apex has that closed 2-sphere as
its entire link, because the link is a connected sphere or disk
and no other link triangle can meet the closed sphere along an
edge. The opposite tetrahedron is absent: otherwise the five
tetrahedra form a whole connected component without boundary.
The 4-to-1 move is consequently legal and produces exactly
the contracted port graph, retaining the port labels. Iterating
forces a manifold realization of the prohibited original cone
graph. This excludes arbitrary 1-to-4 refinements alone, not
general relative Pachner paths.

## Complete corner search on the first symmetric nonstellar charts

Take the actual cone over the marked seven-vertex torus. The
rotation fixes the apex and acts on the tetrahedra and boundary
ports. Apply one orbit of 1-to-4 moves and then one orbit of
2-to-3 moves, requiring disjoint sets of consumed tetrahedra
and distinct, previously absent new interior edges. The twelve
possible resulting charts reduce to four classes by boundary
translations or negation and relabeling the interior vertices.
These boundary maps preserve the marked meridian. The
representatives have 20, 26, 26, and 26 tetrahedra.

The finite search tries all corner permutations on all
interior ridges and labeled boundary ports. It identifies
corner copies in the least equivalence relation of assigned
matches; every identification would hold in a realization.
A repeated corner, an unmarked adjacency, a repeated
tetrahedron, or an identification of distinct boundary
vertices eliminates the branch. In a solid torus the full
corner relation is generated by these matches, since its
vertex links have connected triangle dual graphs.

There are further necessary local tests. A triangle in the
dual forces an interior edge for the three corresponding
tetrahedra. Their common triple would be forbidden in a
manifold, so they are three four-subsets of a five-set sharing
the edge; the vertex link of that edge contains the entire
3-cycle. Both ends of an interior edge cannot be marked
boundary vertices because the boundary is already complete on
its seven vertices. A triangle with three boundary vertices
must have zero signed winding in the solid torus. Its winding
is found by summing the directed increments in {-3,...,3}
of its three sides. An orientable target must admit consistent
tetrahedron orientation signs. Relative parity across an
interior ridge is the parity of the candidate comparison
divided by the known oriented cone chart comparison, and on
a port the orientation of the boundary is prescribed; a
global orientation can always be chosen to match it.

The useful extra test is at the boundary. If two adjacent
tetrahedra have ports F and G meeting in two vertices, neither
extra corner can be in the opposite port, or that port would
have two incident tetrahedra. Therefore they have the same
extra corner, and the corner omitted by their shared ridge
has the label in F minus G or in G minus F, respectively.
These equalities can be installed before branching.

Every representative has exactly one completed compatible
chart, rejected by the vertex-link conditions for a manifold.
No completion was truncated in these four runs (168, 2426,
6140, and 2478 branches). The 29-tetrahedron first calibration
with an extra 2-to-3 orbit is not excluded: a 7000-branch cap
leaves open alternatives. These results do not require f to
act simplicially on a potential target. They exclude specified
graphs, not arbitrary symmetric fillings.

```sh
node verify-relative-cone-two-orbits.mjs
node verify-relative-cone-two-orbits.mjs --deeper
```

### All slopes and a global extension test

The seven-vertex boundary has 14 triangular faces. Its 21
other three-cycles represent seven copies each of the three
unoriented rotated meridians, as is seen by summing the
oriented lattice increments. If any such cycle bounds an
interior triangle in a solid torus, its primitive homology
class is the meridian. The graph symmetry lets us rotate the
marking so this is the original meridian. Otherwise no interior
triangle can have three boundary vertices. The additional
`--other-slopes` check applies that latter restriction to the
same four representatives. Each again exhausts its search with
only the singular completion, so none of those first twelve
graphs is the port graph of any solid torus.

The stronger `--cohomology` test does not choose an integral
meridian. For any orientable 3-manifold filling of a single
torus boundary, the image of the restriction on first mod-2
cohomology has dimension one. Indeed the connecting map in
the cohomology exact sequence of the pair is adjoint to
restriction under Poincare--Lefschetz duality and the boundary
intersection pairing. Exactness and equal ranks force the
image dimension to be half the boundary dimension. Rotation f
permutes the three nonzero mod-2 boundary classes cyclically,
so a realization can be re-marked under the graph rotation
to make the original mod-2 boundary winding extend. This
does not impose equivariance on the filling. An extending
representative can be chosen with the exact prescribed boundary
edge values by extending a correcting boundary 0-cochain.

At a partial corner quotient, an unknown bit is assigned to
each distinct current edge. A boundary edge (x,y) has the
fixed bit given by (d(x,y)-(y-x))/7 modulo 2, where d is the
signed increment in {-3,...,3} congruent to y-x modulo 7.
Each current triangle imposes the linear equation that its
three bits sum to zero. Even where the partial quotient is
not a manifold, any actual extension of the boundary class
would pull back to a solution of these equations. Thus
Gaussian elimination over F2 can soundly reject a partial
chart with inconsistent equations.

After a second orbit of 2-to-3 moves there are 28 charts in
four classes. The representatives numbered 0, 1, and 2 are
excluded against all orientable 3-manifold fillings by this
test, with respectively 8,257, 8,769, and 2 search branches,
no cutoff and no completed chart. Representative 4 remains
unresolved: the default run stops at its 22,000-branch cap
without a completion. None of these finite tests excludes
arbitrary further relative Pachner operations.

```sh
node verify-relative-cone-two-orbits.mjs --other-slopes
node verify-relative-cone-two-orbits.mjs --deeper --cohomology 0 1 2
node verify-relative-cone-two-orbits.mjs --deeper --cohomology 4
```

The stronger `--strong` run also excludes representative 4.
Before assigning an interior face permutation, two local edge
bits must already agree if their unordered endpoint sets are
paired in every candidate permutation. Similarly a port's
local edge bit is fixed if all its candidate matchings give it
the same fixed boundary bit. The stronger run installs these
equations, tests consistency at every branch, and breaks ties
in variable order using the incidences and fixed boundary
corners. The integrated replay of representative 4 finishes
after 5,976 search branches and no completed chart, with no
cutoff. Therefore all 28 charts in the second mixed stage
are excluded as orientable 3-manifold fillings. This does
not assume that any candidate is itself equivariant.

```sh
node verify-relative-cone-two-orbits.mjs --deeper --cohomology --strong 4
```

### Independently checked UNSAT certificates

The same necessary conditions can be encoded as a SAT
relaxation. Choose a permutation for each ridge and port;
conditional corner equalities propagate through every
third corner, and a cardinality bound prohibits more than
two common corners in nonadjacent tetrahedra or more than
three in adjacent tetrahedra. Distinct labeled boundary
vertices and corners of each tetrahedron cannot merge.
Local mod-2 edge values have zero sum on every triangle,
must agree under each chosen ridge matching, and have
the prescribed values on matched boundary edges. Signs of
the local tetrahedron orientations obey the parity of each
matching, the omitted corners, and the oriented boundary
triangles. These are necessary conditions, not an exact
characterization of manifold charts. In particular, only
UNSAT is a direct exclusion; a SAT model needs topology
checks. No SAT obstruction is used to infer a positive
realization.

The seven-tetrahedron solid torus is a positive calibration
(SAT). With three orbits of 2-to-3 moves after the stellar
orbit, all 88 charts (seven relative classes) are UNSAT, with
DRAT certificates accepted by an independent checker. With
four such orbits, all 272 charts (twelve relative classes)
are likewise UNSAT and independently certificate-checked.
The CNF generator and the mathematical necessity of its
constraints are separate from the solver proof check.
The cone symmetry is used only to choose the boundary
cohomology class, never to require an equivariant assignment.

The command takes a chart index and the number of 2-to-3
orbits, with depth three by default. The depth-three
representatives are 0, 1, 2, 4, 5, 8, 9. The depth-four
representatives are 0, 1, 2, 3, 6, 7, 8, 11, 12, 17, 29, 33.
For example, the last previously unresolved depth-three
class can be checked by:

```sh
node verify-relative-cone-sat.mjs 5 3 > /tmp/relative-chart.cnf
# CaDiCaL uses exit status 20 for UNSAT.
cadical -q /tmp/relative-chart.cnf /tmp/relative-chart.drat
drat-trim /tmp/relative-chart.cnf /tmp/relative-chart.drat
```

A separate exploratory mode switches two full orbits of
dual edges with boundary ports fixed, instead of building
the graph by tetrahedral moves. The rotation remains a
port-graph automorphism. The first 12 switches and three
more widely spaced choices (100, 300, 500) returned UNSAT
in the solver; individual proof checks were not performed
in that exploratory run. This does not exclude the whole
switch family or arbitrary relative fillings.

## Collective graph synthesis and boundary-only constraints

Fix the first 29-tetrahedron scaffold, and replace a pair of
disjoint dual edges by their two crossed pairings simultaneously
on its three rotation translates. Retain only connected simple
graphs, with the boundary ports unchanged. This gives 628
distinct switch patterns. A collective CNF introduces selectors
for the switches and activation bits for the possible ridges,
rather than invoking a separate solver on each graph. It assigns
a binary vertex identifier to every corner and label. A
corner-equality variable holds precisely when the binary
identifiers agree, and the seven marked boundary labels have
distinct fixed identifiers. This enforces transitivity without
duplicating a large list of clauses for every ridge option.

The exactly-one-switch case is UNSAT, with an independently
checked DRAT proof (705,671 clauses). The positive solid-torus
calibration remains SAT. A separate mode permits any
rotation-invariant perfect matching of the non-port tetrahedral
stubs using the pooled candidate edges. It preserves simplicity
and excludes the original matching. Using the first 120 switch
patterns to form the pool, requiring at most six old edges to
be removed also gives independently checked UNSAT (406,408
clauses). With the whole pool and up to twelve removals the
full chart solver has not concluded in the bounded run. The
pool is finite and scaffold-dependent; none of these exclusions
covers arbitrary port graphs.

The boundary gives necessary conditions not involving interior
corner matches. For each boundary vertex v, its carrier in
the dual graph is the induced dual of its vertex link, which
is a triangulated disk with six boundary edges. Each carrier
tetrahedron has carrier degree three minus the number of its
ports containing v. Euler's formula gives 4+2i carrier
tetrahedra, where i is the number of interior vertices of the
link. In particular the carrier cardinality is even and at
least four. Attaching a cycle connecting the six port terminals
in their boundary order must give a planar graph, since the
link is a disk.

Similarly, the carrier of a boundary edge uv must be an
induced path. Its degree at a carrier tetrahedron is two minus
the number of ports there containing uv. A triple of boundary
labels can occur in a tetrahedron only if it is the prescribed
port at that tetrahedron or a possible meridional triple. The
fixed-graph routing program uses the degree and cardinality
conditions and the triple restrictions, but does not by itself
require path connectivity or link planarity. It accepts the
seven-tetrahedron positive calibration. For the 15 synthetic
graphs previously tested individually, edge degrees alone
reject 14, and adding vertex degrees and parity rejects all
15 in the solver. These results are exploratory: individual
routing proofs were not independently checked.

For every non-norm-one meridian no interior triangle uses
only boundary vertices. Two distinct boundary-edge carrier
paths can then intersect only at a common boundary port: a
shared tetrahedron needs at least three boundary vertices,
and any set of three gives their common port. Four boundary
vertices would make all four triangles at that tetrahedron
boundary triangles, impossible in this connected filling.
In this case the port graph contains a subdivision of the
boundary dual (the Heawood graph), rooted at its 14 ports.
No such disjoint-path conclusion is asserted for norm-one
meridians, where interior meridional triangles can merge paths.

```sh
node verify-relative-collective-sat.mjs 1 628 > /tmp/relative-collective.cnf
# Exit status 20 from the SAT solver denotes UNSAT.
cadical -q /tmp/relative-collective.cnf /tmp/relative-collective.drat
drat-trim /tmp/relative-collective.cnf /tmp/relative-collective.drat
node verify-relative-collective-sat.mjs 6 120 --free-pool > /tmp/relative-pool.cnf
node verify-relative-port-routing.mjs 1 > /tmp/relative-routing.cnf
```

## One-port carriers and a real-torus scaffold

For the norm-one meridian, an all-boundary tetrahedron must
be one of the seven consecutive four-label windows. Indeed
each of its four triples is a prescribed boundary triangle
or a possible meridional triple; the signed winding of each
must be zero. There are precisely seven four-subsets passing
this check, replayed by the boundary-patch verifier. Each has
exactly two boundary ports. For every other meridian, there
is no all-boundary tetrahedron: every one of its faces would
be a boundary triangle, isolating it in the facet graph.
Accordingly a one-port tetrahedron always has an interior
tip. Two adjacent one-port tetrahedra have the same tip and
their ports share a boundary edge. A one-port and a two-port
tetrahedron cannot be adjacent. If every tetrahedron has a
port, connectivity thus forces either the cone (all one-port
tetrahedra have the same tip), or the seven-window filling.

The graph induced on the one-port tetrahedra is a disjoint
union of induced pieces of the boundary dual. Within each
connected component the tip is constant; any boundary edge
shared by two port triangles in the component consequently
gives a shared tetrahedral ridge. The corresponding union
of boundary triangles embeds in the sphere link of that tip.
A boundary patch with disconnected sectors at a vertex may
be normalized by splitting the vertex into its sector copies.
This can be done inside disjoint wedges of a small link disk
in the ambient sphere. In particular the resulting connected
surface must have genus zero. The 14-triangle atlas gives
two affine symmetry classes of inclusion-minimal positive
genus patches: seven patches of size eight, and 42 of size
nine. These are forbidden in any one-port component.

If all 14 boundary triangles have distinct incident tetrahedra,
the boundary dual has seven edge orbits under multiplication
by two. The 128 orbit subsets leave 65 that satisfy induced
components and the genus condition. Each surviving subset
has at most twelve edges; this is a necessary-condition
atlas, not a realization list. In particular at least
18 ridges go from port tetrahedra to port-free tetrahedra,
since there are 42 available interior ridges counted on the
port side and each port-port edge accounts for two. A
port-free tetrahedron has at most three of these ridges:
it has at most three boundary vertices, and each port contact
uses two boundary vertices and its interior tip. In the
non-norm-one case there are at most two boundary vertices
in a port-free tetrahedron, so it has at most two such ridges.
There must therefore be at least six port-free tetrahedra,
or at least nine for all non-norm-one slopes.

A separate synthesis starts from the actual seven-window
solid torus, stellarly subdividing its seven tetrahedra so
that the fourteen ports lie on distinct tetrahedra. The
boundary rotation fixes the action on those fourteen nodes;
the remaining nodes are grouped in additional three-cycles
and fixed points without requiring a simplicial action on
the original torus. The radius-two pool closes the old
distance-two node pairs under this graph permutation. A
positive degree-matching test does not guarantee any
topological realization. For deterministic seed 2 and at
most thirty old adjacencies removed, an exact chart SAT
relaxation augmented by the boundary routing constraints is
UNSAT, with an independently checked DRAT proof (832,280
clauses). Thus the exclusion is not an artifact of beginning
with a singular cone. It only concerns this given pool and
graph action.

```sh
node verify-port-patch-obstructions.mjs
node verify-port-carrier-atlas.mjs
node verify-real-scaffold-synthesis.mjs 2 30 2 > /tmp/relative-real.cnf
cadical -q /tmp/relative-real.cnf /tmp/relative-real.drat
drat-trim /tmp/relative-real.cnf /tmp/relative-real.drat
```

### Inessentiality, not only genus

Each one-port component's boundary patch lies in the
sphere link of its common tip. Its boundary homology image
is therefore in the filling meridian line. The port rotation
permutes these components, even without acting simplicially
on a realization, so the rotated image is also in the same
line. Multiplication by two acts on the period lattice with
irreducible rational characteristic polynomial X^2+X+1.
A nonzero line and its rotate cannot both be in the meridian
line. In particular the patch has zero image in boundary
homology and lifts to the planar triangular lattice.

A lift is tested by propagating axial lattice coordinates
around all sides and checking consistency at every vertex.
For the marked seven-vertex boundary, there are 245
inessential connected patches, each a disk (no split
vertices are needed in its normalization and its Euler
characteristic is one) and each having at most six faces.
Inclusion-minimal forbidden patches now have sizes four
(21 patches in one affine orbit, representative mask 15)
and five (42 in one orbit, representative mask 55). With
this stronger condition the port pattern atlas has 41
surviving subsets of the 128 rotation-orbit choices. This
still does not imply that any survivor can be realized.

An individual port component is the cone on a disk, and can
be peeled as a ball. Doing so does not yet give a recursive
graph-only reduction: the original graph need not determine
which distinct components share an apex, and the new
boundary is no longer the complete seven-vertex boundary
used to read the one-port apex type.

```sh
node verify-port-essential-patches.mjs
```

## A safe single peel, and a concrete failure of simultaneous peeling

The seven six-triangle disk patches are exactly the seven
boundary vertex stars. If a rotation-invariant port pattern
contains a component of size six, its entire orbit cannot
have size three (there are only fourteen ports). The component
is fixed and hence is the star of the sole fixed boundary
vertex 0. Exactly five of the 41 patterns have such a
component, as the carrier atlas records.

In this case peeling is graph-determined and closes on the
same boundary type. The six tetrahedra containing the cap
form the cone from its tip a over the boundary star of 0.
Their contribution to the link of 0 is the disk a * lk_T(0),
whose boundary is already the full boundary of the disk link
of 0 in the filling. No other triangle can be adjacent in
that link (the interior edges are already saturated and its
boundary edges have only one incident triangle). Thus the
six cap tetrahedra are the whole star of 0. Remove the
ball, which meets the remainder in the disk a * lk_T(0).
The new boundary is exactly the same seven-vertex torus
with 0 replaced by a. Each removed tetrahedron had two
neighbors in the cap, one boundary port, and one exit;
the exit is therefore determined by the port graph, and
its boundary triangle is a coned edge of lk_T(0). The
given rotation descends to the remainder and acts on the
new boundary by the same label rotation with a fixed.
This excludes those five patterns in a smallest solid-torus
counterexample. It does not exclude the remaining 36.

By contrast the port components cannot generally all be
peeled at once. The explicit forty-tetrahedron calibration
torus has distinct singleton port components {1,2,6} and
{1,3,4} with the same tip 11. They meet along the interior
edge {1,11}. The two corresponding edges of its link circle
have disjoint endpoints. Deleting both cap tetrahedra
disconnects the link into two intervals, so the remainder is
not a manifold. This calibration does not claim a rotation
automorphism; it shows why the disk-patch property alone
cannot justify a simultaneous peel.

```sh
node verify-solid-torus-rotation-calibration.mjs --tip-obstruction
```

## Extracting a tip star, and limits of the necessary tests

The dual graph of all tetrahedra incident to a given
interior tip is an induced cubic, planar, 3-connected
subgraph: it is the dual of the sphere link. An exterior
tetrahedron's neighbors in this carrier form a clique.
Indeed their common ridges with the exterior tetrahedron
are faces of a single tetrahedron; two such faces share
an edge and their carrier tetrahedra share that edge
together with the tip. This gives a useful propagation
rule when enumerating a candidate carrier.

The link triangles can be recovered from the peripheral
cycles in a planar 3-connected carrier graph. The relevant
classical reconstruction is Tutte, *How to Draw a Graph*
(1963), peripheral polygons:
https://www.cs.jhu.edu/~misha/Fall07/Papers/Tutte63.pdf .
A further boundary test compares incidence signatures.
If a link vertex is a prescribed boundary label, its
occurrences among the marked port triangles have to be
exactly the same as the label's occurrences. Thus the
multisets of nonempty signatures have to agree, and
signatures of multiplicity one determine the marked link
vertices. On the forty-tetrahedron calibration, each of
the six one-port components has just one supported
carrier after this test. Three have a second 24-tetrahedron
planar carrier before the signature test. This finite
diagnostic is not a uniqueness theorem.

There are two distinct obstructions to making it general.

* An actual solid torus with the seven-vertex boundary can
  have a phantom cubic planar carrier passing the exterior
  clique and the port-signature tests. In the single-port
  example take the certified 85-tetrahedron sphere with
  its false stacked carrier, stellarly subdivide outside
  that carrier, and remove an exterior child touching it
  in one ridge. Replace the one-port tetrahedron at
  (1,2,4) of the subdivided window torus by this ball.
  Its boundary is the full tetrahedral boundary, so the
  replacement changes neither the outer boundary nor the
  topology. In the resulting 276-tetrahedron solid torus
  the false carrier has 30 tetrahedra and the true apex
  star has 34. Local interface subdivisions followed by
  the same ball substitution in a collar give a
  387-tetrahedron solid torus with a fixed four-port cap,
  a 40-tetrahedron phantom, and a 52-tetrahedron true
  star. The four cap labels match both carrier charts;
  in this example their exit assignments also agree.
  Neither torus is asserted to have the required rotation.

* Exit order can nevertheless fail for these graph tests
  even when the whole abstract port graph is rotation
  invariant. Put three punctured cubes at a common node
  and complete their outer stubs by choosing either of
  two pairs of rim triangles in each branch. The
  cross-connections join both options in consecutive
  branches; unchosen rim vertices have at most one
  neighbor in each chosen carrier, which preserves the
  exterior clique condition. After degree completion,
  the abstract graph has 104 nodes, exactly 14 prescribed
  ports, and an order-three automorphism inducing the
  required boundary rotation. The mixed-choice carrier
  passes the planar cubic and port-signature tests but
  four of its six exit labels fail to respect rotation.
  The all-equal choice instead respects those labels.
  This is not a triangulation counterexample: the fixed
  graph fails the stronger boundary routing test
  (independently checked DRAT). Only the local carrier
  approach, not the original induction, is obstructed.

```sh
node verify-port-star-carriers.mjs
python3 verify-phantom-port-carrier.py
python3 verify-phantom-four-port-carrier.py
node verify-abstract-port-exit-switch.mjs
node verify-abstract-port-exit-switch.mjs --routing > /tmp/port-switch-routing.cnf
cadical -q /tmp/port-switch-routing.cnf /tmp/port-switch-routing.drat
drat-trim /tmp/port-switch-routing.cnf /tmp/port-switch-routing.drat
```

For any proposed induced cubic carrier, an outside
tetrahedron is forced to contain each recovered link
triangle corresponding to a carrier tetrahedron it
meets. Call the union of these vertex sets its forced
outside set. It has size at most four. Adjacent outside
tetrahedra must have forced-set union of size at most
five; nonadjacent ones have forced-set intersection of
size at most two. A forced set containing another
carrier triangle also requires the corresponding dual
adjacency. These tests need no unknown interior corner
maps. They explain failure of the square-rim gadget:
each of its eight rim carriers has at least six pairs
of adjacent outside nodes forced to contain disjoint
link triangles. The tests still pass the phantom and
true carriers in both explicit solid tori. Thus this
particular local completion obstruction cannot be used
as a general port-star recognition theorem.
