# Type 922: exclude equal phases at infinity

Author proof candidate, no independent review. Continue the
922 hub notes. A,B have two common fixed-radius satellites
S,T and two appendage bars A–P and P–Q. Put A=(0,0),
B=(d,d) in z,w. At a place d=infinity suppose both satellites
have the same phase, chosen as z=O(1/d), w=d+O(1/d).
Neither satellite coincides identically with the other.
Their z/w difference orders are d^(-u),d^(-v), with
(u,v) one of (1,1),(1,3),(3,1): sharing exactly one
hub radius makes that column's leading difference
cancel, but not the next term, by the circle formulas.
Thus pair-force growth in both columns is strictly
above d.

## Bounds on the two appendage points

Suppose first z_P grows faster than d. Then w_P=o(1/d);
P has regular or decaying forces at both satellites
and nonattachment hub B (in either column those forces
are at most O(d)). Hence Q must balance both dominant
components of either satellite pair force by itself.
In such a balance the difference to Q has the orders
d^(-u),d^(-v) as well: match the two force orders and
use that distance squared is the product of the
differences. This forces Q into the same satellite
corner, violating its fixed P-Q bar with the distant P.
If instead w_P grows faster than d, then z_P=o(1/d);
its satellite squared distances grow like w_P/d
because each satellite's z is asymptotic to the
positive a_i^2/d. Its w force there has growth
d^(3/2)/sqrt(w_P), below d, so Q must again balance
the satellite pair by itself and join that corner.
The P-Q bar then forces z_Q=O(1/w_P)=o(1/d) and
w_Q=d+O(1/d). At B, P's force is regular due to
its divergent distance. If Q-B vanishes, its
z force grows faster than d (z difference ~-d),
unmatched by the O(d) centre z and the known terms.
Thus Q-B does not vanish. Its w force at B is
then O(1/d); the B w row cannot balance the
centre pole from P of growth greater than d.
This proves P coordinates O(d).

If either coordinate of Q grows faster than d,
the A row requires its centre-corrected coefficient
r_AQ^(-3)-1/M to tend to zero (all other terms in
that row are O(d)). Its A radius is thus a
nonzero unit and its other column is small.
Its B distance diverges, and B's Q force is
lower order than the centre. To balance that
centre, P-B force must exceed d in the growing
column and hence P-B must vanish. But the fixed
P-Q bar gives P's other column asymptotically
small, so its other-coordinate difference to B
is ~-d. Its force in the *bounded-centre-order*
column would then exceed d, unmatched by B's
other terms. Contradiction. Thus Q is O(d) too.

## A body must join the same-phase satellite pair

Call a mover in the L corner if its scaled limits
are z/d=0,w/d=1. If neither P nor Q is there,
then at each satellite both must yield vanishing
distances; one alone would have to match both
dominant force orders, making it join the corner.
Since AP is fixed, P cannot match the satellite
w phase 1 without also being in the L corner.
Thus it matches only the z phase 0. The fixed
P-Q bar forbids Q from matching only the other
column (then the mutual squared metric would have
order d^2). Hence both match only z and have
w differences from either satellite of exact
order d. To vanish to both satellites, their
z differences to each must be o(1/d), impossible
if the satellite A radii differ. If those radii
coincide, the pair's z force is of order d^3
and its w force of order d^5. A zero interaction
with w difference of order d has z force of
order 1/(d*r). To balance the z force of order
d^3, at least one mover has distance O(d^-4).
Its w force then grows at least as d^13, so
the other mover must have comparable vanishing
distance to balance it. Both z differences to
the site are therefore O(d^-9). The same at
both sites contradicts their z separation of
order d^-3. Thus at least one joins L.

## Every way to join gives a contradiction

If Q joins L, P-Q fixed and AP fixed imply
z_P/d->0 (if P matches the other column it has
w_P/d->1, which forces z_P/d->0). A's z leading
force then cannot match the nonzero centre from B
because all other z ratios are zero. Here Q's A
radius cannot vanish: with w_Q~d a zero would
produce w force above d at A, where all other
terms have growth at most d.

It remains that only P joins L. Since Q does not,
P alone balances the leading forces at the
satellites: if Q had a zero interaction with a
satellite it might also contribute, but then
its same-column match with P and the fixed P-Q
bar still force its z and w relations below.
Specifically, P-Q fixed gives either
z_Q/d->0 or w_Q/d->1. If z_Q/d->0 but w_Q/d
has nonzero limit, Q-A cannot vanish by the A
w row, and the A z row again fails. If both
Q ratios tend to zero, Q cannot have zero
distance to either satellite without entering
the argument of the previous subsection:
its w differences there are of exact order d.
P need not be assumed to match both force orders
to finish this case. At B, Q-B diverges; if P-B
vanishes then its z interaction (z difference
~ -d) is above order d and cannot be balanced by
any other B term. Thus its force scalar is bounded,
and B w has only the uncompensated centre
contribution of A,Q, since the common satellites
and P have w/d->1. Impossible.

If z_Q/d has nonzero limit, w_Q/d->1 and Q-A
diverges. The A z row then gives
z_Q/d->-M_B/m_Q, a negative real number,
in particular different from one. At B both
P,Q have z differences of order d. Their B
radii cannot both vanish, as then both w
differences to B are o(1/d), and the fixed
P-Q squared metric would vanish. If only one
vanishes its z force outgrows all other B
terms. Therefore neither vanishes, and in
the B w row both are lower order, once again
leaving the nonzero centre mismatch. This
completes the exclusion of all equal phases.

Because the two satellite radicals have
independent signs unless their unordered
fixed radii agree, a hypothetical curve
requires an opposite-sheet duplicate pair.
The zero-place result also disallows opposite
pole columns at d=0 when both deltas are nonzero;
then the only duplicate pair is swapped radii
with exact central symmetry about the hub
midpoint. If both deltas vanish, the remaining
duplicate case has exactly equal radii and
axis reflection. The equal appendage case
has already been eliminated. These two
symmetric unequal-appendage branches are
not excluded here.
