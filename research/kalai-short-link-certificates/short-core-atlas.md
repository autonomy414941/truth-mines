# Local charts of homologically essential dual cycles

A triangulated solid torus has nonzero first mod-two cohomology, and its
geometric dual graph surjects onto first homology. Thus a graph-only
certificate that every functional satisfying necessary local conditions
vanishes excludes an actual solid-torus filling. This chapter gives
such certificates for the 628 prescribed marked rotation graphs
previously tested using corner-chart SAT and boundary routes. Neither a
corner-chart SAT solver nor enumeration of global boundary-edge routes is
used here. The graph family and the number of cells remain bounded.

## Computing the short-core atlas

Assign four-element sets to an induced cycle of length n. Consecutive
sets must intersect in three vertices and all other pairs in at most two.
Fix the first set to four names. Each step removes one name and adds a
previously seen or one fresh name. For an essential cycle none of the
four original names survives in every set, since otherwise the entire
geometric loop lies in a vertex cone. We can therefore label those four
names in their order of first removal. This symmetry break is valid
even if a removed vertex reappears. The sorted support masks encode the
sets up to labels; we retain a representative per dihedral orbit.

Choose one shared vertex on each consecutive intersection. The
successive edges through these vertices represent the geometric dual
walk (join the face barycenter to the chosen vertex inside each face,
and use homotopies inside the tetrahedra). Modulo the primal triangle
boundary relations, test whether this loop is nonzero using exact
binary elimination. Keep only possible essential shapes.

An external tetrahedron that touches the cycle in two or more positions
uses four known vertex labels: its two distinct shared faces together
must be its entire four-set. Its possible adjacency masks can be found
by considering all such four-sets. Face occupancy may not exceed two,
and the additional triangle relations may not kill the specified
cycle. For a fixed shape, taking all such masks independently gives a
superset of simultaneous possibilities and hence a necessary test.
Rotate and reflect mask lists back to actual ordered cycles. Taking
inclusion-maximal lists preserves this necessary test. Lengths three
through six have no essential shape. For lengths 7, 8, 9, 10, there are
respectively 1, 8, 79, 590 possible essential dihedral shapes and
1, 41, 190, 1878 maximal oriented contact lists. These are counts of
this particular finite superset, not realizability counts.

## Remaining three two-dimensional quotients

After killing all cycles for which these tests fail, the numbers of
graphs with quotient rank zero are 577, 590, 620, 625 at maximum lengths
7, 8, 9, 10 respectively. The other three have quotient dimension two.
In each of those three graphs the certificate specifies three induced
cycles whose classes are the three distinct nonzero elements of the
quotient. A potential nonzero filling class must take value one on
exactly two of the three.

A marked boundary vertex requires its occupancy signature on any subset
of marked core tetrahedra. The named signatures must be a submultiset of
the abstract vertex signatures there. For the first residual graph this
eliminates each of its three length-nine cycles individually.

For the other two residual graphs test each pair of their length-eight
cycles jointly. A pair can share tetrahedra. Match its label supports on
the overlap exactly, enumerate all partial identifications of remaining
labels, and require exact simplex adjacency across the resulting
union. Each vertex label of a side is injectively mapped; a name not
matched to an existing one may take its own fresh name. Add the
triangle relations and check that each of the two loops is still
nonzero. Over F2 this ensures that some linear functional could take 1
on both (the two nonzero classes can coincide or be independent). For
each external node touching at least two union members, enumerate its
entire label set from a pair of boundary faces, including all known
adjacencies to the union and to other such nodes. Check the combined
triangle equations again. For one residual graph every such joint
external assignment fails. For the other, the boundary marks fail:
in a marked tetrahedron its port has the three known labels, its other
vertex is interior, and any named boundary triangle can occur only in
its specified port tetrahedron. These finite branchings do not place
restrictions on unspecified vertices outside the union; rejection is
therefore by necessary conditions only. The three residual graphs
are numbered 9, 93, 94 in the existing deterministic generator.

Positive controls include the known 7- and 40-tetrahedron fills, and a
41-tetrahedron Pachner neighbor with a pair of distinct essential
length-eight cycles. On that last control the actual primal cochain
linear system is solved independently of the pair atlas, and the
pair atlas leaves compatible marked matches.

## Learning short conditional exclusions

For a tentative graph family, a failed atlas branch can be transferred
to a shorter condition on edge selectors. To preserve a short-cycle
obstruction, require its cycle edges and forbid its possible chords.
For selected exterior nodes keep just enough present or absent
contacts to force their mask sets to have no atlas shape in common.
Deleting an observed fact is allowed only if failure remains after
allowing all masks extending the remaining partial observations.
Under this guard the cycle sum of any filling cochain must vanish.
The graph-level guard has both signs: retaining a cycle is not by
itself enough, since new chords or additional contacts may otherwise
change the classification. Optional edges fixed absent by the
candidate universe need no guard literal.

The earlier 73-internal-edge blocking approach had no model-support
compression on its rank-zero cases. On the saved 40-node fixture,
using even the complete graph as optional edge universe, six
independent long-cycle relations have local guards of sizes
31,31,31,31,41,41 and reduce rank six to zero. In the 40-node synthesis
experiment with its smaller optional universe, learned guards as
short as 11 literals were observed. A bounded run used these relations
without a full-graph blocking clause on all 29 of its atlas-zero
models; one additional route-rejected model was blocked separately.
The 40-node candidate universe was not exhausted, and these results
do not settle the unrestricted Kalai problem.

```sh
node verify-relative-short-core-atlas.mjs
node verify-relative-local-core-guards.mjs
```


### Removing chord literals and excluding pairs

An essential simple dual cycle of length eight is automatically
induced. A chord with cyclic distance three or four splits it into
loops of length at most six, both zero. A distance-two chord replaces
a two-edge arc by the chord, giving a triangle and a seven-cycle.
The omitted arc-middle node touches the seven-cycle twice. If the
seven-cycle is induced the seven-window obstruction applies; otherwise
it splits into cycles of length at most six. Thus the original loop
cannot be nonzero. The same elementary chord splitting gives automatic
inducedness for any essential cycle of length seven. We can omit
those chord literals in a guard whose condition tests nonzero cycle sum;
for a nine-cycle distance-four chords are unnecessary for the same
reason. With this change the complete-universe regression above gives
11,11,11,11,32,32 rather than the more conservative 31,31,31,31,41,41.

This also enables genuinely local pair clauses in the unanchored
40-node search. For one rank-two survivor with three specified
length-eight cycles, each pair has 4,225 compatible shape pairs and
59,150 label identifications before cross-contact checks. After
requiring both loops nonzero, each valid label identification must
violate at least one observed cross-core adjacency fact. A hitting
set of only two positive cross-core edges suffices for each pair.
Since an essential eight-cycle is already induced, the two cycles'
14 distinct edges plus the two cross edges are the entire guard.

A second rank-two candidate required external contacts for two of
its pairs. Its clauses need 14, 17 and 19 positive edges, respectively,
with no absent-edge facts. In that computation only the listed
contacts are required; all contacts outside the guard are allowed.
The exterior test assigns every outside tetrahedron with at least
two required contacts and checks its resulting cohomology. The two
local guard regressions do not certify the entire 40-node matching
pool. They show that the graph-by-graph exclusion can be replaced by
derivations much smaller than the full set of 73 internal edges, even
on rank-two candidates rather than just rank-zero ones.

```sh
node verify-relative-pair-core-guards.mjs
node verify-relative-pair-exterior-guards.mjs
```

A third candidate has quotient rank one instead of two. Its three
shortest nonzero cycles are disjoint, so probing their joint corner
identifications directly is unnecessarily expensive. Choose two
longer essential nine-cycles in the same nonzero quotient class
that share seven tetrahedra. Then 17 observed positive edges in the
small common neighborhood suffice, together with the marked ports
and inducedness of the nine-cycles: contact assignments exist,
but none meets the marked boundary labels. This is independently
replayed on the saved graph in the exterior-guard regression. In a
synthesis formula this guard additionally forbids the remaining
possible chords of the two length-nine cycles; unlike length eight,
inducedness is not automatic for length nine.
