# Type 47: a fixed triangle and two more pivot radii

Author proof, independent audit not complete. This disposes
of the ten-variable-distance graph with fixed edges
01,02,03,04,12. Fix the real triangle A,F,G from labels
0,1,2 up to direct isometry on a connected physical arc,
taking A=0. Even in the collinear case the fixed positive
triangle distances fix these positions. In the fixed
isotropic chart all their z and w coordinates are constants,
with F,G nonzero in both columns and distinct in each.
The other fixed pivot radii are AS and AT for labels 3,4.
Body Q is label 5. Normalize the multiplier to one.

Suppose AQ is nonconstant. On the complete normalization
take a zero of its signed distance. We prove impossible.
All statements about orders below are at this one place
and may use any positive normalization of its valuation.
A radial mover S or T with a pole has only one pole column,
with the other tending to zero by its fixed positive
squared radius. Thus an interaction between such a radial
mover and F or G has diverging distance and bounded
force in both columns.

## Q has a pole

If Q has a pole in z of order n, write k>0 for its
AQ zero order. Its other coordinate has zero order n+2k.
In particular all its distances to the finite radial
bodies diverge. Sum the force rows over the finite radial
bodies (always including F,G) after weighting by their
masses. Their internal interactions cancel, A links
are fixed, and all interactions to pole bodies are
bounded; hence the centre has no pole. The A row's AQ
z force has order of growth n+3k, so some radial mover
has a z pole. Boundedness of the centre forces both S,T
to have the same z pole order N ≥ n+3k and opposite
mass-weighted leading coefficients. If their A radii
are equal, the sum of their A z forces is of growth at
most n (their weighted position sum is minus Q's plus
a bounded term), too small to cancel AQ. Otherwise the
residual leading S,T contribution at A is nonzero,
so N=n+3k. Then both SQ,TQ diverge: their growing
coordinate has order N, while their complementary
difference is dominated by the Q coordinate of order
n+2k. Forces on S,T from Q are of lower order than N.

The mutual ST squared metric is a nonzero finite unit:
their z-pole coefficients have negative real ratio,
and the complementary leading coefficients are their
positive radius squares divided by those same leading
coefficients. These complementary coefficients cannot
coincide. Divide the S and T z rows by their own z
coordinates. Their F,G,Q terms vanish in this limit;
boundedness of the centre and the opposite mass-weighted
ratio give respectively
    m_A*r_AS^(-3) + (m_S+m_T)*r_ST(limit)^(-3) = 1,
    m_A*r_AT^(-3) + (m_S+m_T)*r_ST(limit)^(-3) = 1.
Thus the radii agree, contrary to the unequal case.
This eliminates a Q pole; interchange columns if needed.

## Q is finite, and both or neither radial movers pole

If neither S nor T poles, both AQ force components at
A are singular while all its other forces and centre
are bounded. If both pole, Q can have vanishing distance
to at most one of F,G: its AQ zero makes at least one
of its limiting coordinates zero, whereas both fixed
points have nonzero coordinates. Thus a regular fixed
row forces the centre bounded. Exactly as above, S,T
then have equal pole order N in the same column with
opposite mass-weighted leading coefficients. In the
complementary column the AQ force must be bounded.
If Q's two limiting coordinates are zero, both AQ
force components necessarily diverge, so this is
impossible. Otherwise the AQ strong column, say z,
has a unit numerator; the A z force balance forces
that to be the S,T pole column. Write k for v(r_AQ).
If AS and AT agree the A strong pole contributions
cancel and cannot match AQ; otherwise N=3k. Then
w_Q has order 2k<N and dominates the small S,T
columns, so SQ,TQ diverge again. The leading strong
rows of S and T repeat the previous equality of the
two pivot radii, a contradiction.

## Q is finite, and exactly one radial mover poles

Call the pole mover S, with a z pole, and call the
bounded mover T. The centre has a z pole and a bounded
w column. Choose one of F,G at which Q's distance is
nonzero, which exists because finite Q at an AQ zero
shares a zero coordinate with A and both anchors are
nonzero and distinct in each column. Say the regular
anchor is G. All its forces except possibly T are
bounded: A and F are fixed, S has diverging SG, and
QG is nonzero with finite coordinates. If TG is
nonzero, then its z row cannot balance the z centre
pole. If TG vanishes, its weak w force still diverges,
even if its z force diverges faster. Indeed with
finite coordinate differences of orders u,v≥0 and
u+v>0, the w force has order
    v-3*(u+v)/2 = -(3*u+v)/2 <0.
It cannot be balanced in the G w row, whose centre and
all other forces are bounded. This eliminates the
last possibility without using a triangle expansion.

Therefore AQ cannot have a zero on the complete curve
and cannot be nonconstant. This excludes the exact
five-fixed-edge type 47 for arbitrary positive masses.
