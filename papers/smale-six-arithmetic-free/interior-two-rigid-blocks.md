# Two rigid blocks cannot carry a nonconstant physical curve

Author proof for arbitrary positive masses, with no assumption
that cross distances are fixed. A block is called rigid here
only when every internal mutual distance is constant. This
excludes all bipartite varying-distance graphs and, in the
seven-edge inventory, types 1884 and every other bipartite
type. Listing confirmed masks separately avoids relying on the
graph drawing. No independent review.

Normalize the multiplier to one. Fix the first block A by
direct isometries with its weighted centre at zero. Each block
is assumed to have at least two points; otherwise the
one-moving-point argument in interior-sparse-collision-graphs.md
applies. In z,w columns the second block has coordinates

    z_j=t+e*b_j,  w_j=s+e^(-1)*bar(b_j),

where its fixed template has positive masses and weighted
centre zero. The first block has coordinates a_i,bar(a_i).
The algebraic functions t,s,e are defined on the same
physical arc's complete normalization, as in
interior-six-cycle-exclusion.md. Its inertia is constant,
and the parallel-axis formula gives ts=D^2 constant.
In either block at least two template points are not its
weighted centre: with strictly positive masses, one
noncentral point alone cannot have zero weighted sum.
All template points within either block are distinct.
If D=0 there is only a relative rotation about the common
centre, excluded by the positive Fourier argument in the
sparse collision graph note. Assume D>0.

Suppose e has a pole. First let t have a pole too; then s
tends to zero and all B w-columns tend to zero. At most one
B z-column can remain bounded: if t and e have equal pole
orders at most one template b_j can cancel the leading
coefficient; if e has larger order, only b_j=0 can stay
bounded; if t has larger order all diverge. At every A point
with a_i != 0, force from the unbounded B points is regular
because their w-differences tend to a nonzero constant and
their z-differences have a pole. At least two such A points
exist. If a bounded B point exists, its w tends to zero,
so its distance can tend to zero at at most one of these
A points, by z-column equality only. Thus there is an
A row whose cross forces are all regular in z. Its internal
forces are constant. But the right side of its equation
has a pole in z coming from the nonzero total mass of B
times t in the overall weighted centre. Contradiction.

If t vanishes, s has a pole and all B w-columns have
poles. All B z-columns except possibly b_j=0 also have
poles. Such points have regular forces at every A point
in the w equation, since r^2 has pole order equal to
the sum of the two positive coordinate pole orders and
the w numerator has no higher growth than its own pole.
The possible exceptional B point has z=t tending to zero;
its w force at every a_i != 0 is also regular by the one
coordinate estimate. The divergent w centre contradicts
any one of those A rows.

Finally if t is a unit then s is a unit. Re-express the same
configuration in B's fixed frame, subtracting its centre and
rotating by e^(-1). The new relative translation of A is
(-t/e,-se) and its rotation parameter is e^(-1). After
exchanging the two columns, the rotation parameter is again
e and the same-column translation -se has a pole. This
is the first, impossible case. Thus e has no poles on the
complete curve and is constant.

Only pure translation of the fixed template A-relative
orientation now remains. It is a translation on the circle
of radius D, by constant barycentre separation. In each
cross term of the potential the difference vector is that
rotating translation plus a constant offset. Zero offsets
give constant terms; at least one nonzero offset exists
because points within each block are distinct. The positive
Fourier argument applies to the nonconstant cross terms with
r=D and s the nonzero offset norm; if a norm equals D, use
instead positive divergence at a real collision angle.
Consequently U cannot stay constant on a varying translation
arc. This finishes the exclusion.

## Consequence

In a bipartite varying-distance graph, both colour classes
are rigid because no same-class distance varies. For a
singleton colour class use the one-moving-point lemma; an
empty colour class has all distances constant. Thus the
varying-distance graph must contain an odd cycle. This is
a constraint on the union across all complex poles, not on
one strongest graph. It does not yet rule out a union of
overlapping triangle cliques.
