# Dependencies of the proper satellite-weight faces

This audit concerns the boundary with one primary and normalized
satellite support of size two, three, or four. It uses the earlier
positive-site coorbital isolation argument; it does not certify its
signed-pole analysis or prove a result in the six-positive-mass interior.

## Groups containing positive weight

Every such group is radial on its first cube-root mass scale, by
the diameter argument and the bound on angular width, which do
not require all individual fractions to stay positive. At this
scale the positive positions are strictly ordered axial equilibria,
and zero-weight distinct classes are scalar test positions. A
collapse child has zero limiting mass fraction by the weighted
virial argument. Its exterior limiting derivative is
`diag(h+2W,k-W)` with h>0, k<=0, W>0, since at least one positive
sibling is separated in parent units. Thus no soft child can follow
a radial node, even if more than two vanishing labels are present.
Apply the same radial choice, regular ordered axial model, and
zero-fraction collision argument recursively. The positive
transverse mass Laplacian is invertible on its centered space;
the zero-weight test diagonals have the negative exterior stiffness
minus a positive inverse-cube sum. The mass-divided rows put these
blocks in triangular order, eliminating a center relation only
with a positive limiting weight. The relative-row factorization
then applies through all these radial nodes. In particular one
does not need a separate nonscalar three-light theorem for a weak
triple attached to a positive group in these faces.

## Separate test sites

For support four there is at most one separate test body. Its
radial row is regular. Its angle is an isolated zero of the
fixed-source coorbital torque, since the individual signed term
of any one source has an uncanceled pole on each component of
the finite distance cover. Simplicity is not needed.

For support two, if both positive bodies are at a single site
the test slopes are 9/4 and -7/8. At two distinct positive sites
the separation is pi or plus/minus pi/3 by the two-site torque.
The earlier two-source simplicity check uses the opposite-source
bracket strictly decreasing in cosine, or (for the pi/3 gap)
the log-derivative separation on the two mixed-sign end intervals
and a common strict derivative sign on the other two intervals.
The sign comparison is independent of the positive source-weight
ratio. Thus every separate test cluster, including the one with
three disappearing labels, has a simple initial angular root.
The same soft-node scale selection and stiffness inheritance
as at the support-one vertex then apply. The relative-row
factorization does not use the number of labels in the soft
cluster. This consolidates the two-positive face into the same
scale argument instead of an additional list of triple charts.

For support three only a separate pair can coalesce at a
multiple test zero. The radial pair and the tangent pair with
nonzero limiting normalized mutual coefficient are already
regular relative blocks. In the remaining tangent case let d
be the gap, eta the pair mass divided by S and n=eta/d^3.
Fix all other mass-derived chart parameters when studying a
given physical fibre. The radial mean and divided radial
difference solve holomorphically, leaving the angular outside
rows, divided difference, and torque mean. With d=n=0 the
outside rows isolate the positive configuration, and the
divided difference then reduces to f'(u). This is not the zero
germ since the fixed-source torque f has an uncanceled source
pole. Hence the subsystem excluding the torque mean has a
proper finite projection over a small polydisk in d,n and the
remaining parameters, by the same zero-free boundary argument.

Adjoining the mean gives a closed analytic subset of that
subsystem and its image is analytic under the proper projection.
At the limiting masses and n=0, a small fixed d_* !=0 lies
outside the image: the divided difference and weighted mean
would require both u+d_*/2 and u-d_*/2 to be zeros of the
same isolated f germ. The linear conversion from difference
and mean to the two original rows is invertible even when
either limiting test fraction is zero. The positive angular
variables have no d_* dependence at these limiting masses,
since the normalized test weights vanish. The witness therefore
persists for nearby actual parameters and n=eta/d_*^3. For
fixed eta>0 the map d -> (d,eta/d^3) on the connected overlap
annulus has a proper analytic preimage of the image, hence a
discrete preimage. The other variables have finite fibres over
each such d. This gives local isolation at nonzero gaps; no
bound on the multiplicity of f is required. In particular the
argument does not infer finiteness over an entire open annulus
merely from discreteness.

This consolidates the dependencies of the proper faces.
The relative-row charts, the pole exclusions that isolate the
positive angular base, and this projection argument still
require independent review together. Nothing here is a new
standalone PR claim or a machine-checked boundary theorem.
