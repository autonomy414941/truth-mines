# Eliminate nine-edge type 633 (fixed triangle with attached two-wing star)

Author proof, no independent review. Fix triangle A,B,C, put
A at zero. P is attached to A by a fixed radius, and both
Q,R are attached to P by fixed positive bars. The wings Q,R
have no fixed mutual bar. Use the pole conventions and
three-coefficient obstruction of interior-760-fixed-chain-closure.md.

With one pole, the unbounded point has a finite neighbour
and thus only one pole column. At each of at least two
fixed rows its force is regular and both finite movers
would have to collide there to balance a centre pole in
just one column. If P is the unbounded point, the two
finite wings share the bounded column and cannot both
hit two other fixed sites (each would require two different
equals in the same other column). If a wing is unbounded,
the two finite movers have a fixed mutual bar, giving
the impossible alternating rectangle with positive
opposite diagonal squares. Thus one pole is excluded.

## Two poles

If P is finite, both unbounded wings have a single pole
column. Opposite directions contradict constant centred
inertia since the centre product alone would contain
the combined pole. Thus same direction and bounded
centre, by a fixed row unaffected by the polar forces
(where one finite zero cannot balance just one divergent
column). Their pole coefficient ratio is negative by
weighted cancellation. Their common w limit W equals
w_P (assume poles in z) and differs from A (AP is
fixed positive). The chain proof's analysis for a
finite attached mover applies without needing any
wing-wing bar: here both wing w coordinates are
directly w_P+fixed/(z_wing-z_P). Therefore the exact
centre expansion is again
C_0+M_movers*w_P/M+C_1/Z+O(1/Z^2).
If the A row's fixed-radius P force has that same
w_P coefficient, among the other terms no order
Z^(-3/2) can cancel the two polar forces there.
If different, P varies by O(1/Z) about its finite
limit and by inertia so does the z centre (or the
centre is identically zero if its w limit is zero);
a second fixed row with w distinct from W cannot
cancel their z force of order Z^(-1/2). In each
case the two pole coefficients have negative real
ratio, so their signed contributions are orthogonal
phases and noncancelling. Thus P cannot be finite
with two poles.

If P and one wing Q are unbounded, both pole in the
same column (P attaches to A so is not double;
were Q double, inertia at the product of its two
orders has the same nonzero coefficient
m_Q*(1-(m_P+m_Q)/M) as in the chain proof).
Any unaffected fixed row forces bounded centre,
since the remaining finite mover R cannot balance
a one-column pole. The common finite w limit is A's:
if P and Q differed, their bar would force equal
rather than mass-opposite z polar parts.
Translate w_A=0; their w coordinates and that of R
are O(1/Z) by P-A and the two P bars. At A, R's
finite distance vanishes and its z force dominates
Z, so Q-A must also vanish. Write t>=0 and nu>=1
for the orders of z_R,w_R in s=1/Z; their finite
metric forces have growth (t+3nu)/2 in z and
(3t+nu)/2 in w. If k>0 is the Q-A distance
order, its w force has growth k-1 (z_Q poles).
Balancing requires k-1=(3t+nu)/2. Then Q's z
force of order 1+3k is stronger than R's and the
fixed-radius P force, contradiction.

## Three poles

P has just one pole column. Each wing must share
one of P's pole columns by its fixed bar: if it
uses another pole as well (is double), it shares
P's polar part in P's column. A double-wing
configuration has at most two possible affected
fixed sites, so the centre is bounded. With one
double wing the other column cannot cancel
(the other wing must single-pole in P's column);
with two doubles P's column cannot cancel because
all three share its polar part. Thus all three
are single and pole in the same column.

If the centre diverges, each of the three fixed
rows needs one mover with its own distinct bounded
column limit. The two links from P make all polar
parts agree. Exactly as in the three-distinct-
attachment proof within the chain note, the force
row fixes each limiting matched inverse cube up
to O(1/Z), where Z=c_z. Each fixed w equation
would then need off-match half-order cancellation,
requiring the other two fixed sites in the same
direction from each vertex, impossible. This
argument does not require a prescribed bar at
those matched limits.

The centre is therefore bounded. If the bounded
column limits differ, a singleton limit at P or
three distinct limits would make all polar parts
agree by the P bars. A singleton at a wing would
share P's polar part through its bar, with the
other wing having opposing pole. The singleton's
own force toward P has bounded z numerator, toward
the opposing wing decays, and any matched fixed
row forces its interaction bounded as the only
possible singular term there. Its acceleration
cannot balance its pole. Thus all share W=w_A.
A unique slowest pole order would contribute
the sole leading half-order w correction at
both B,C, which cannot be the same at two
distinct sites (square the nonzero coefficients).
Since the largest pole order also cannot be unique
by the bounded centre, all three orders agree.

In this star, P's distances to A,Q,R are all
fixed, and their bounded-column differences
tend to zero; exterior forces decay. Its w row
directly gives c_w->0. With bounded c_z and
constant inertia this fixes the physical centre
at A. Now the same three-coefficient obstruction
as for the chain applies: at B the signed leading
z and w sums from three equal-order poles are
both zero, and weighted pole cancellation gives
the inverse-square sum as well. Contradiction.
