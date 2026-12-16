# Up to three shared-edge seams in binary three-rail rings

In the setting of [two-overlap-rail-rings.md](two-overlap-rail-rings.md),
allow at most three shared-edge seams. There is still an edgewise 4/3 law
for arbitrary ring length and real mixing probabilities.

The same length reduction leaves at most two disjoint nonpure seams.
If all three overlapping seams survive at an extreme point, absorb the
pure seams and use the four possible cyclic orderings OOO, OOOD, OOODD,
OODOD. Normalize the first matchings to identities with a closing twist,
as in the two-overlap proof. There are 1782 resulting normalized
configurations. They have 32 orbits under renaming the two choices
independently at every seam and permuting the initial three labels.
To compute each orbit, choose the new first matchings according to the
renaming bits, propagate their labels from the chosen initial permutation,
and retain the resulting closing twist after the last seam. This is an
affine coordinate change (complementing renamed probabilities) and a
graph isomorphism, so preserves all-nonpure vertices and rounding.

The finite checker generates all configurations and their orbits,
reconstructs the trace inequalities exactly, and enumerates active
systems to find all vertices with every coordinate nonpure. Bound
constraints cannot be active at these vertices. Just one orbit has such
a vertex, the all-half three-overlap point with alternative
transpositions (01), (12), (02) and identity closing twist. Its explicit
three equally weighted connected Eulerian multigraphs are checked for
seam-edge budgets and for the budgets of the unit rails after expansion.
At every other extreme point, at least one overlapping seam is pure
and the preceding result applies.

This is an arbitrary-length result for a bounded number of shared-edge
seams. It does not yet remove that bound or handle general 3-by-3 seams.
