# A coordinatewise reduction to direct weighted winding-three factors

A general subtour vector can be encoded exactly in a connected
four-regular factor quotient with four contiguous groups at each
cycle and common winding K=3. Each arm is direct (no internal
factor), and the bundle masses are nonuniform. This is a reduction,
not a rounding theorem for these points.

Let x be any subtour-feasible solution on at least three vertices,
and discard zero edges. Each original vertex v has at least two
positive incident edges since x_e<=1 and x(delta(v))=2. Replace v
by a cycle of hub vertices indexed by incident positive edges at v.
A cycle of length two is represented by two parallel edges. Each
internal edge of such a hub cloud has bundle mass one. For each
positive original edge e=uv connect its two indexed hubs by two
parallel quotient edges, each of bundle mass x_e/2. Each hub has
exactly four incidences. Any cut that splits a cloud crosses at
least two of its mass-one internal bundles. A cut splitting no
cloud has weight exactly the corresponding original subtour cut.
Thus all nontrivial quotient cuts have weight at least two, even
though weighted hub degrees need not be two.

Replace each hub by a physical cycle alternating marked and
unmarked edges. There are four contiguous groups of K marked
edges, one group per quotient incidence, and the marked edges
form a matching in the cycle. For a quotient bundle of mass w,
give each of its 2K direct seam edges weight h=w/(2K). Connect
the two groups by a bijection of endpoints forming one alternating
circuit with their mark pairings (any such bijection is allowed).
Each mark belonging to this incidence gets weight 1-h and each
unmarked edge has weight one. A physical vertex has one mark,
one unmarked edge, and one seam; its weighted degree is exactly two.
The resulting physical support is simple if every distinct seam
endpoint is used once; the parallel quotient bundles use disjoint
groups.

For a nontrivial cut in the physical support, if there are no split
factor cycles its capacity is a quotient cut. If at least two
factors are split, each contributes at least two crossed internal
edges of weight at least 1-1/(2K); this already exceeds two.
If exactly one factor is split, each crossed marked edge of
weight 1-h can be supplemented by a distinct crossed seam
of weight h. Its two endpoints lie on opposite sides, and the
two partner endpoints of their seams lie in another, unsplit
factor on the same side. Consequently one of the two seams
must cross. Distinct marks have disjoint endpoints and thus
these compensating seams are distinct. Every crossed unmarked
edge contributes one by itself. There are at least two crossed
internal edges in the split cycle, so every cut has capacity
at least two. The physical vector is subtour feasible.

Map every vertex of every physical factor of the cloud v back
to the original v. Cloud seams and physical cycle edges disappear.
The two bundles representing e have weight x_e/2 each, so the
projected vector is exactly x. Projection of any connected spanning
Eulerian multigraph through these vertex identifications stays
connected, spanning and Eulerian; discard loops. Projection
therefore preserves coordinatewise upper bounds and the original
metric shortcutting argument. In cost terms the lifted distances
are the original distances pulled back along the vertex map, a
pseudometric; equivalently work with the support multigraph
and shortcut after projection. An epsilon perturbation of
distances suffices if strictly positive distinct-point distances
are required.

Thus a coordinatewise 4/3 guarantee for these direct, weighted
winding-three, four-regular factor quotients would imply the general
metric-TSP 4/3 conjecture. The previous common-mass long-arm
theorem does not cover them. In particular, a pure internal factor
on a bundle of mass w<1 has cut value 2w<2, so inserting many
such factors is not a valid way to make the new external seams
long without changing the instance.
