# Eight varying distances: two residual graphs and one symmetric family

Author arguments; only the graph inventory is exact executable
checking. No independent review. The companion script tests all
eight-edge graphs after two-circle closure. The output gives
21 isomorphism types with fewer than five fixed points. We exclude
18 and restrict a nineteenth. See the preceding sparse-graph
notes for conventions, including same-component zero places.

## The nine types with a fixed four-point framework

510 is two rigid blocks. 751,759,763,766,955,957,958 use,
respectively, the shared-attachment, distinct-attachment or
one-attachment-plus-moving-bar lemmas of the seven-edge note.
These arguments use the attachment incidence, not the number of
constant distances among the four already fixed sites.

For 255 only Q attaches to a fixed A, P has no fixed
attachment, and P-Q varies. Show P-A cannot vanish. At a
finite place A would have just one zero interaction. If P is
unbounded at a P-A zero, say z_P has a pole, then w_P tends
to w_A; P forces at the other three fixed sites are regular.
If Q is bounded, only Q could supply a compensating force at
those sites for the divergent centre, impossible because a
finite Q can collide in a column with at most two sites. If Q
is unbounded in the opposite column, all those forces are
regular and the centre diverges. If Q is unbounded in the same
column, those same sites force the centre to be regular, so the
two poles have equal orders and cancel with mass weights.
Then at A the P force is stronger than that from Q with its
fixed A-Q distance, impossible. If P is finite and Q alone
has a pole, the bounded neighbour argument at the three
sites other than A again contradicts the divergent centre.
Thus 255 is excluded.

## The fixed-triangle types

2012 contains two disjoint fixed triangles, so the
two-rigid-block lemma applies. For the other seven triangle
types, the following descriptions give the fixed edges outside
the fixed triangle(s). Use z,w and the attached-mover pole
observations of interior-seven-edge-three-fixed.md.

**1743.** Triangles 125 and 345 share hinge H=5, and the
sixth point 0 also has fixed radius about H. Fix the first
triangle. The other has factor e and template points b_3,b_4
with nonzero z,w; the sixth point has its own factor f and a
nonzero template radius. Put S=m_3*b_3+m_4*b_4.
If f has a pole while e is a unit, the two nonhinge fixed
sites experience a divergent centre in z and a bounded
centre in w. The force from 0 there is regular. Both moving
triangle points must collide at each site: a lone zero force
with finite positions diverges in both columns. These four
zeros give an alternating rectangle in z,w (two endpoints
within either party have a nonzero fixed distance, so cannot
share a column). The two fixed diagonals of that rectangle
have opposite squared lengths, impossible. If f and e have
poles in opposite columns, all nonhinge fixed-site forces
are regular and the centre has at least the point 0 pole.
If they have poles in the same column those rows force
mass cancellation of the poles: S!=0 and the relative orders
are equal. Conversely if e has a pole and f is a unit, a
nonzero S would give a divergent z centre and bounded w
centre, with only point 0 possibly giving one zero force at
each nonhinge site. This is impossible. Exchange z,w for all
statements about zeros and replace S by its conjugate.
If S=0, then f has no poles and stays fixed, reducing to a
single rotor. If S!=0, f/e has no poles and no zeros, so stays
constant and the rotor points and 0 move rigidly about H.
Both alternatives are excluded by the positive Fourier argument.

**1751.** The same two triangles share H=5, but point 0
has its only fixed bar to rotor point 4. Let f be its
relative rotation *in the rotor frame* about 4, so its
coordinates in A's frame are
(e*(b_4+c*f),e^(-1)*(bar(b_4)+bar(c)/f)), c!=0.
To show f has no poles/zeros, exchange columns so e has a
pole whenever e is not a unit. If e is a unit and f has a
pole, the H–0 metric has a pole since 0's bounded column
tends to that of 4, nonzero; the H force is regular and
the centre diverges. If both e,f have poles, 0's z pole
exceeds the rotor poles, w tends to zero, and either
nonhinge A row contradicts the centroid divergence.
If e has a pole and f vanishes, 0 has z leading e*b_4.
If its w has a pole too, either nonhinge A row has regular
w forces but divergent w centre. Otherwise its w limit is
finite and at least one nonhinge A site has different w;
that row forces the z centre regular. Sum the z equations
at H,3,4, divided by e. Their mutual forces cancel.
Cross forces from the fixed nonhinge sites are lower
order, as are the 0 forces on H and 3, their squared
distances to 0 growing like 1/f because the leading z
differences are nonzero and w differences are asymptotic
to bar(c)/(e*f). The force from 0 on 4 is also lower order
because the bar is fixed and its z difference is O(e*f).
The sum then requires S=0. But regularity of the z centre
requires S+m_0*b_4=0, impossible. Thus f is fixed and
a single rotor is again excluded.

**1781.** Fix 345. P=0 attaches to A4; Q=2 and R=1
attach to A5, with P-Q fixed. At a finite place P–A5
cannot vanish as A5's sole variable interaction. If P
is unbounded its A5 distance diverges. Suppose P is bounded.
If Q or R is the sole unbounded point, A4 has P attached
and only the other bounded mover possibly singular; its
unbounded centre in just one column cannot be balanced.
If both Q,R are unbounded in opposite columns, A4
has all regular forces and an unbounded centre. If both
are unbounded in the same column, A4 forces cancellation,
so their poles have equal order r>0. Say their z has that
pole; P-Q fixed and w_Q-w_A5=O(1/z_Q) give
w_P-w_A5=O(1/z_Q). If P–A5 vanishes, its z force has order
(v(z_P-z_A5)+3*v(w_P-w_A5))/2>=3r/2. All other forces at A5
have order at most r and the centre is bounded. Contradiction.

**1788.** Fix 345. Q,R=1,2 attach to A5; P=0 has
fixed bars only to Q,R. Select P–A3. At finite locations
its zero would need a second zero at P among A4,A5;
at most two distinct fixed sites can coincide with P
in a column and if two, their coincidence columns
are opposite, inconsistent with the two force balances.

If P is unbounded at a P–A3 zero, say z_P has a pole
and w_P tends to w_A3, poles of either attached wing
must occur in z, with matching polar parts (by their
fixed links and distinct limiting w), hence the centre
diverges in z only. If neither wing is unbounded,
A5 has all forces regular; if both are, A4 does. If one
is unbounded, the only possibly singular term at A4
comes from the bounded wing, which cannot balance just
one divergent centre column. If P is bounded and only
one wing is unbounded, P agrees with A5 in the bounded
column. Hence at least one of A3,A4 has no zero to P;
the only other possible singular term there is the
bounded wing, again insufficient. If both wings are
unbounded in opposite columns, P tends to A5 and its
A3 distance does not vanish. If both in the same column,
P–A3 zero would make P–A4 nonzero by column agreement
with A5. Then A4 forces the centre bounded, and A3 cannot
have P as its only zero term.

**1883.** Fix 345. P,Q,R=0,1,2 attach to A3,A4,A5,
respectively, and Q-R is fixed. Select Q–A3. At a finite
place its zero would require R–A3 zero and therefore zero
Q-R by the shared force test, contradicting its bar. If Q
is unbounded, its A3 distance diverges. If Q is bounded,
one unbounded mover is excluded at either other mover's
attachment site by the single-possible-interaction test.
If P,R are unbounded in opposite columns, A4 has all
forces regular but a divergent centre. If they are
unbounded in the same column, their forces in the other
column at A3 are regular (P has fixed A3 radius and its
bounded difference tends to zero; R has a distinct
attachment). A zero from Q would force divergence in
that bounded column, contradiction.

**1885.** Fix 345. P=0 has no attachment, Q=2 attaches
A5, R=1 attaches A4; P-Q and Q-R are fixed. Select P–A4.
At a finite zero the only other candidate at A4 is Q;
their simultaneous zero contradicts the fixed P-Q bar.
If P is unbounded at the chosen zero, w_P->w_A4, say.
If Q is unbounded it has matching z polar part by its
different site A5. If R is also unbounded, it shares
the same polar part via Q. Then A3 has a divergent z
centre but all forces regular except possibly the lone
bounded R, which would diverge in both columns.
If Q is bounded it has w_Q->w_A4. If R is bounded,
A5 has only R potentially singular and cannot balance
one diverging centre column. If R has an opposite pole
column, A5 has all regular forces, impossible. In the
same column A5 forces the centre regular, so z_P,z_R
have the same pole order r with opposite weighted lead.
The fixed Q-R bar implies w_Q-w_A4=O(d_local^r), where
d_local is a local parameter. The Q–A3 distance cannot
vanish: at fixed A3 this would be the only singular
force, since P and R poles have bounded-column limit
w_A4 distinct from w_A3 and the centre is regular.
If Q–A4 vanishes then its w-force is singular at Q,
while every other interaction in that column is
regular (fixed bars to P,R,A5, and nonvanishing Q–A3).
Contradiction. Thus at A4 the P zero force is stronger
than the order r fixed-bar R force and cannot cancel.

If P is bounded, and Q has a pole, then at A4 the
bounded column of the centre is regular. The sole
other mover R either is bounded with fixed A4 distance
or has a pole in Q's column by the Q-R bar and bounded
force in the other column. Thus the P zero contradicts
that column. If only R has a pole, say in z of order r,
Q has w_Q-w_A4 order >=r by its fixed Q-R bar. The zero
P–A4 must be matched by a Q–A4 zero to balance w.
Their common P-Q bar forbids a shared coincidence column,
so Q has only w coincidence and P only z coincidence.
Writing q=v(r_QA4), the squared metric gives
2q=v(w_Q-w_A4)>=r. Let p=v(r_PA4). The w balance
requires q=3p, but then Q is the unique z force of
order 3q>r, with the P z-force only order p, and both
the R force and centre at most order r. Contradiction.

**1916.** Fix 345. Unattached P=0 has fixed bars to
Q=1,R=2, attached to different sites A4,A5. As in 1788,
P–A3 cannot vanish at finite positions. If P is
unbounded at a P–A3 zero, both wings with poles must
share P's pole column and polar part by distinct
attachment limits. The centre diverges in just this
column. If neither wing is unbounded, use A4 where
its attached wing is regular and the other is the only
possibly singular interaction. If one wing is bounded,
use its own attachment site (all forces regular). If
both wings are unbounded, use A3: P's collision force
has larger order than the centre, and wings are regular.
If P is bounded and both wings are unbounded, their
pole columns cannot agree (the required bounded-column
limits of P are distinct); opposite columns make P's
two limits agree with different anchors A4,A5 and thus
P–A3 nonzero. If a single wing is unbounded, use the
bounded wing's attachment, where P is the only possibly
singular interaction and cannot balance just one
divergent centre column.

## No fixed triangle

**5873.** The hubs 0,5 have three common fixed-radius
satellites 2,3,4, and remaining point 1 is attached
to hub 5. The hub separation d varies, so choose a zero
place. Use coordinates (0,0),(d,0) as in the 5907 proof.
The common satellites are O(1/d). At hub 5, the horizontal
centre-corrected force from 1 must supply a nonzero
d^(-2) term, and its vertical force is O(1/d). The force
scalar for 1 is constant because its hub-5 radius is
fixed; if zero this is already a contradiction. Otherwise
its horizontal difference has order d^(-2), its vertical
difference O(1/d), so its squared radius has a pole,
contrary to that fixed radius.

**5911, generic phase case.** The hubs 1,5 have three
common fixed-radius satellites 2,3,4; remaining P=0 is
attached to satellite 4. Use normalized hub chart and
a place d=infinity. Suppose the three satellites have the
same leading phase in y/d; take it to be i/2 so their
z/d tends to zero and w/d to one. P's coordinates are
O(d): otherwise use the largest-growth column in both
hub force equations. Their known terms are O(d), so
both centre-corrected force scalars for P must tend to
zero, forcing both hub distances to be bounded. With
both distances bounded, the hub coordinate projection
gives X=d/2+O(1/d), and Y=O(d), contradiction.
If P's distance to the first hub tends to zero, its
centre-corrected coefficient diverges, so both P
coordinates are o(d); the second hub distance then
diverges and its w equation has only first-hub and
P centre terms at order d with the same sign.
Analogously the second distance cannot vanish by the
first hub z equation. Thus both P force scalars are
bounded. The first hub z equation forces z_P/d to
have nonzero limit; the second hub w equation forces
w_P/d-1 to have nonzero limit. Yet their product must
vanish in the limit by the fixed P–4 squared radius.
Contradiction.

The three common satellite square classes are nonzero
by the explicit squared-radius formula in the 5907 note
(including delta=0). Distinct classes allow all leading
phases equal: rank three allows all signs; rank two
with three distinct classes imposes only a relation
involving all three signs and one of the two equal-phase
choices satisfies it. If some classes agree, the
equal-phase choice is still possible unless a duplicate
pair has opposite raw y branches. Class equivalence
identifies the unordered radius pair by its simple
roots. Only such a symmetric duplicate pair in 5911,
or the distinct fixed-bar types 5941 and 5948, remains
unexcluded in the eight-edge inventory.
