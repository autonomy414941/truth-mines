# Generic standalone K4+A3 sourced clique

Author proof candidate; dependent on the inherited strongest-depth
enumeration and the verified rivalry exclusions in the other audits.
This concerns a single literal ordinary K4 with a spatial origin O
and far auxiliary rows A,B,C in one w class. There are two unused
labels. The earlier inventory proves that the active mass image
is proper and that its leading normal is never identically zero
at positive masses.

## Vanishing one ordinary mass along a zero-normal coordinate

The leading mass differential of the inventory makes a detecting
mass divisor an active four-mass hypersurface times the free
two outside masses. If an active log-normal entry is identically
zero it makes the divisor invariant under that mass's individual
scale action. The other three active masses are then freely variable
(at generic points), and the strongest equations must have a
Puiseux branch as the selected mass lambda tends to zero. We show
this is impossible without imposing a proper relation on those
other three masses. We take magnitude estimates on a fixed Puiseux
branch, allowing all leading coordinates and weights to be complex.

Use W=1 and keep O at z_O=0. The far centroid is
sum_(far) m_i*z_i=0, and the z forces are f_i=m_i on the far rows,
and f_O=-sum_(far)m_i. The exclusive equations are

    sum_j U_ij^3*(z_i-z_j)/(m_i*m_j)^2=0.

We also use the exact metric
w_i-w_j=(m_i*m_j)^2/(U_ij^2*(z_i-z_j)), with deeper clique w
coordinates. Normalize the largest magnitude far z to order
one (one selected far z is 1). This rescales the U by the same
factor and the deeper w differences by its inverse cube, so
preserves these equations and a fixed nonzero metric scale.
A zero normal entry remains zero under this normalization.
In estimates a “mass resonance” below only requires the usual
necessary pure or sourced three-body residue identities, not
an existence theorem. The pure triangle condition is proper
on three positive masses by the source-free fourth-root
resonance argument. The sourced condition is proper already
from the exclusive cube test at distinct rows 0,1,-a/b,
where equal masses give q=(1/2,-1,-1), violating the cube
sum identity. We do not need real residue phases for the
sourced condition.

### The vanishing mass is O

Let L=max(1,max|U|) along the branch. For every far z_i whose
limit is nonzero, its w equation bounds U_iO=O(lambda^(2/3)*L),
since it has only one incident edge carrying the small mass.
If one far row tends to zero, the same bound holds there
by D_O=N_O=0. There cannot be two zero far rows by the
positive centroid and the normalization.

Suppose L diverges. At least one maximal weight is on the far
triangle. First suppose the limiting far rows are distinct.
The z forces at the two nonzero far rows, divided by L, give
cyclic balance on the normalized far edges: contributions
from O are o(L) there. Both equations together force all
three far edges to be comparable to L, and the third equation
is automatic by the sum. The far w differences are then
comparable to L^(-2) by the metric. The additional term from
O at a zero far row, if present, is o(L^3) by the bound on
U_iO and its vanishing z_i. At another far row a nonzero
normalized correction of order L^3 requires
U_iO comparable to lambda^(2/3)*L, so w_i-w_O is
O(lambda^(2/3)*L^(-2)). This can hold at at most one of the
three far rows because every mutual far w difference has
order L^(-2). The corrections sum to zero by the O force,
so all are o(L^3). Thus the maximal far triangle balances
both columns, forcing the proper source-free mass resonance.

If instead two far rows collide, all three far limits are
nonzero (positive centroid and at least one far normalization).
The small-gap far edge cannot have weight comparable to L,
from the shared force at its endpoint: its z force would
uniquely dominate the bounded or O(L) other terms. The two
long-gap far edges must both be comparable to L by the
shared force at the third row and the fact that some far
edge attains L. Their mutual deeper w differences are
O(L^(-2)), hence so is the w difference across the small gap.
This contradicts the metric for the small-gap edge, whose
weight is o(L) and whose z difference tends to zero.
This excludes the colliding shape when weights diverge.

If the weights are bounded, f_O nonzero forces one far row
to tend to zero; otherwise every term at O tends to zero.
The other two far rows are distinct and nonzero by their
positive centroid. From the O equation the O-to-zero-row
quotient U_iO/z_i tends to sum_(far) m_i. On the surviving
triangle, correction terms to the w force tend to zero by
the same metric at-most-one argument with L=1. Its shared
z force at the zero row is therefore its mass minus the
sum of the three masses, and the other two forces are their
positive masses. The triangle has nonzero forces, and its
exclusive force requires all three weights to be nonzero
in the limit (one or two supported edges cannot balance).
This yields the proper sourced opposite-pair condition on
the three fixed far masses. Both branches contradict free
variation of those masses.

### The vanishing mass is far

Call its label H. Its degree is D_H=-m_H*z_H/2 and its
shared force f_H=m_H. The other three labels include O.
They either stay at distinct leading z rows or all three
collapse to zero: at vanishing m_H, the two positive
remaining far masses have opposite weighted z values,
so if one of them collides with the origin both do.

First suppose the other three rows are distinct. As before
let L=max(1,max|U|). Every H edge whose z gap does not
vanish is O(lambda^(2/3)*L) by the w equation at its other
endpoint. At most one H edge can have a vanishing gap
Delta. Its shared quotient U_HJ/Delta is O(lambda+
lambda^(2/3)*L), by the shared equation at H. Hence all
H-edge weights are o(L), and their shared forces are
o(L). The exclusive force correction of a colliding H
edge is o(L^3), since it is O(Delta^4*L^3).
For each noncolliding H edge a nonzero normalized correction
of order L^3 requires its w difference to H to be
O(lambda^(2/3)*L^(-2)). Two such edges would make the
intervening w difference of the other three labels
o(L^(-2)), violating the metric since its weight is O(L)
and its z difference is bounded. All corrections sum
to zero by the H equation, so none contributes at
order L^3. If L diverges, the three remaining edges
therefore satisfy both pure force balances at leading
order, giving the proper pure resonance. If L is
bounded, the three limits instead solve the sourced
triangle forces with the fixed positive masses at
origin and two far rows, as in the preceding case.
Either forces a proper condition on the three freely
variable masses.

It remains to consider the complete collapse of the other
three z rows to zero; then z_H=1 may be chosen. Write
delta for the maximum of the three core z differences
(which also bounds the three absolute core z coordinates
since O=0), and M for the maximum magnitude of an
H-incident weight. Subtract D_H=-m_H/2 from f_H=m_H
to get

    sum_i U_Hi*z_i/(1-z_i) = 3*m_H/2,

so M is at least a constant times lambda/delta.
At least two H weights are comparable to M because
their sum is O(lambda)=o(M). Their w differences to H
are O(lambda^2/M^2); for that core pair with z gap
magnitude zeta<=delta its core quotient magnitude is
at least a constant times M/(lambda*zeta^(3/2)).
Let J be the largest magnitude of a core quotient
U_ij/(z_i-z_j). Thus J tends to infinity and
J/(1+M) tends to infinity. The shared force
on each core row, whose H contribution is O(M),
now forces all three core quotients at scale J
into a nonzero circulation. In particular all
three weights are comparable to J times their
respective z gaps. The largest core w-force
scale is J^3*delta^4. H force terms there are
O(M^3/lambda^2), strictly smaller since
J>=const*M/(lambda*delta^(3/2)). If any core
z gap is smaller than delta to leading order,
either endpoint of that gap has a single dominant
long-gap term, contradiction. Thus all core gaps
are comparable to delta, and after normalization
of rows and weights the core triangle satisfies
pure balances in both columns. This again gives
the proper source-free resonance over the three
unscaled masses. The collapse branch is therefore
also impossible generically.

We have excluded any identically zero active conormal
entry at a detecting divisor. The generic support is
exactly the four clique labels; the two outside
labels have constant mass-gradient quantities A_i
on a fixed-mass physical curve.

## Weak exterior zeros, and closing the divisor

At a generic divisor first detected by standalone
K4+A3, the other closed generic profiles cannot be
rivals (their coincident mass-image components would
already be excluded). In particular the only unclosed
pure split O6 with three shared rows has all six
normal entries nonzero, so is not a rival. Smaller
relations on three masses cannot hold since the four
normal entries are nonzero and each three-mass
projection is dominant; isolated auxiliary quadric
and pure K4 detectors have their earlier closures.
The same K4+A3 profile must use the same four labels
by its conormal support, though its spatial origin
role need not be fixed.

The weak exterior argument of the sourced opposite-pair
triangle uses the following geometry, which also holds
here: all core z rows are distinct at depth gamma
(with just O in the origin class), every internal w
difference has depth gamma, and the four core absolute
w sites are common and nonzero at depth -2*gamma.
There are two exterior labels instead of three.
Set s>0 to be the maximum exterior ordinary order at
a hypothetical exterior zero and note s<gamma and
each exterior auxiliary order at most s by constant A.
Any exterior label whose absolute w depth is at most
-2*gamma has z absolute depth greater than gamma.
An exterior-to-core edge at the exterior maximum
can attach to at most one core vertex: if the w
difference is shallow its z match must be deeper
than gamma; if deep it shares the core w leading
site, and the origin edge strictly dominates the
other core edges (the common w relative depth
must be less than gamma or the origin edge already
has order gamma). A maximal exterior pair edge
with z depth at most gamma would require both
exterior absolute w depths greater than -2*gamma,
by their auxiliary orders and their w difference.
This contradicts the w centre with all four core
labels at the same nonzero leading w site. Thus
all selected exterior ordinary z depths exceed
gamma, and each w depth meeting the core is less
than gamma. In each column the only possibly
unbalanced depth sum is the one separating the
origin and clustered missing core equations
(z_O in z; the nonzero common absolute w depth
in w), exactly as in the earlier proof. The four
core rows instead of three do not alter this
missing-subclass count because they are all
distinct at z depth gamma and coincide in w
until depth gamma.

The composite valuation proof from the sourced
triangle audit now applies without the case of
three exterior edges: a selected-edge cycle is
impossible by free mass parity and the ordinary
third-side argument; a nonempty selected support
must be a path between the two possibly missing
depth vertices. Its alternating residues and
fixed A_i identities exclude auxiliary edges by
the half-integer factor. Any actual exterior
vertex must consequently have even selected
degree. With two exterior labels and at most one
core neighbour each, the only possible nonempty
support is their mutual edge and two edges to
the same core anchor (same by z ultrametric at
the selected depth). The actual exterior edge is the middle
edge in the depth path, since the fixed A identities make the two anchor
residues equal and opposite to it. Project through the
earlier exterior mass coordinate among the two labels.
The anchor edge incident to that label and the middle
edge share one depth as consecutive path edges; their
projected ordinary depth sums agree by the tie of
weight orders and identical projected mass contribution.
Thus their other projected depths also coincide, and
the third side (the other exterior-to-anchor edge) has
strictly higher projected weight order by the
ultrametric comparison. This is the corrected final
triangle argument of the sourced triangle audit and
does not require passing primary fine-class exclusions
to full composite classes.

Thus all physical distances involving either
exterior label have no zero on a completed
physical curve (a zero would force a matching
positive strongest pole). Hence they are constant.
The two exterior labels are actual distinct
anchors on a physical arc: after fixing their
distance and removing Euclidean motions, each
of the four other points is among at most two
intersections of two fixed circles. This rules
out a nonconstant physical curve. The generic
K4+A3 divisor is therefore excluded, conditional
on the inherited strongest profile enumeration.
The distinct source-free split O6 three-row
detector remains open.
