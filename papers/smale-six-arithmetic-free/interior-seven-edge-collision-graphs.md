# Seven varying distances: exclude every four-fixed-body case

Author proof and exact graph inventory, no independent audit.
The term "varying" means nonconstant on the physical algebraic
arc, equivalently vanishing somewhere on its complex normalization.
The five remaining graph types below are not claimed excluded.

## Graph inventory and a pole observation

The companion check enumerates seven-edge subsets of K6. It
repeats two-circle propagation from each fixed bar. If this
fixes at least five bodies, use the one-moving-body force test.
The remaining masks (using lexicographic edge ordering on
labels 0,...,5) are fourteen isomorphism types. Mask 5872 is
K4+K2 in the varying graph, excluded by the fixed 2+4 cut.
Masks 239,247,254,750,758,762,954,956 have four fixed labels
and are handled below. Masks 1749,1780,1881,1884,5907 remain.

Work in the frame of four fixed distinct physical points.
Use z,w coordinates and one physical meromorphic component.
Each fixed point has constant z,w, both lists pairwise distinct.
Call the two other points P,Q. If exactly one of P,Q has
unbounded coordinates at some place, and that point has a
positive fixed distance to one fixed point A, the centre term
is unbounded. Indeed if its z has a pole then its w tends to
w_A (exchange columns as needed). Its force on each of the
three fixed points other than A is regular: their squared
distances have a pole of precisely the z order and the force
numerator has no higher growth than that. Forces from the
other bounded point must have poles at all three sites to
balance the divergent centre term. But a finite point can
have zero distance to at most two distinct fixed sites, one
in z and one in w. Contradiction. This argument also applies
to the unanchored point if at the place its unbounded column
has its other column tend to some fixed site's value.

At any finite place, a fixed site cannot have precisely one
zero edge. If a zero-distance interaction is the only one at
that site, at least one component of its difference has order
at most the distance order, making its corresponding force
singular. Moreover if exactly two zero edges have distinct
single-column coincidences, with positive distance orders p,q,
the two column balances would require 3p=q and 3q=p
(up to swapping columns), also impossible. These are exact
order comparisons with all other rows regular.

## Both movers have a fixed attachment

Each P,Q has exactly one fixed attachment among the four
fixed bodies. If their attachment sites differ, choose the
varying edge from P to Q's attachment B. At finite places
this cannot be zero because B-Q is fixed, leaving one zero
edge at B. At a place where positions are unbounded, there
are two possibilities: if only one mover is unbounded the
preceding centre argument rules it out (both have attachments);
if both are unbounded then P can have no zero to a site other
than its own attachment, since its unbounded column and its
other column limit at that attachment make the squared
distance to every other fixed site diverge. The chosen edge
has no zero, contradiction.

Suppose both attach to A, placed at the origin. If P-Q is fixed,
the two radii and their included angle are fixed, giving just a
common rotor relative to the three other fixed sites. The positive
Fourier argument in interior-sparse-collision-graphs.md
eliminates this for any masses. This covers masks 750 and 954.

When P-Q varies (mask 239), the force equation at A requires
alpha*P+beta*Q to be a constant vector, where
alpha=m_P*(R_P^(-3)-1/M) and beta=m_Q*(R_Q^(-3)-1/M).
If exactly one coefficient is zero then one point is fixed
and the other cannot move. If both are nonzero and the
constant vector is nonzero, two-circle intersection after
eliminating Q makes P fixed. If both nonzero and the vector
is zero, P,Q rotate together, again impossible. Thus
R_P=R_Q=R=M^(1/3).

Let C be the weighted sum of the four fixed position vectors
in this frame. The uncentred second moment about A is constant
and so is the physical centred inertia. It follows that
|C+m_P*P+m_Q*Q|^2 is constant, extended as a polynomial
product in z,w on the same complex curve. If C=0 then P-Q
is fixed, already handled. Otherwise rotate so C has positive
real coordinate in both columns.

For any of the three fixed sites B != A its distance to P
is varying, so has a zero. Such a zero can occur only at a
finite place, by the same boundedness argument as for distinct
attachments. Then Q-B is also zero. If B is on the circle of
radius R, fixed radii imply P=Q=B at the place: one column
equality forces the other. If B is not on the circle, each
zero has precisely one column equality; the opposite-column
force test forces the same column coincidence for both, so
again P=Q=X at the place. Since the radius R is nonzero,
z_X*w_X=R^2. Constant centred inertia at P=Q now requires
z_X+w_X=constant real, so z_X and w_X are roots of one fixed
quadratic with real coefficients. Since a zero X-B means
z_B=z_X or z_B=conjugate(w_X) (B is a fixed physical point),
the z coordinate of B is among the at most two roots. This
cannot accommodate three distinct B. Thus mask 239 is
eliminated as well.

## Only Q has a fixed attachment; P-Q fixed (mask 254)

Let A be Q's fixed attachment; the varying edge P-A must
have a zero somewhere. At a finite place it cannot be the
only zero edge at A. At a place where P has a pole but Q is
finite, exchange columns so z_P has a pole and w_P tends to
w_A (because P-A vanishes). The fixed P-Q squared distance
then forces w_Q=w_A in the limit, contrary to fixed positive
Q-A with Q finite. If Q has a pole and P is finite, the
centre argument at the other three fixed points applies
because Q has an attachment.

It remains that both have poles. Again z_P has a pole and
w_P tends to w_A. If w_Q has a pole then z_Q tends to z_A
by Q-A fixed, forcing both P-Q factors to have poles, impossible.
Thus z_Q has a pole and w_Q tends to w_A. At each of the
three fixed sites other than A both moving forces are regular
as above. The centre term must be regular, forcing
m_P*z_P + m_Q*z_Q regular; the two poles have equal orders
and opposite weighted leading coefficients. At A, the
P interaction has pole order strictly greater than the P z
pole (its distance tends to zero), whereas the Q interaction
has exactly the Q z pole order (its distance is fixed).
The latter cannot balance it, and the remaining forces and
centre are regular. Contradiction.

Consequently every seven-edge case with a four- or five-point
fixed framework is excluded. The still-sparse five types
above lack such a fixed framework by simple two-circle closure;
further geometric or force constraints are needed there.
No conclusion about eight or more varying edges follows.
