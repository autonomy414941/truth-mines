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

Call the pole mover S, with pole in z of order N, and
call the bounded mover T, whose two coordinates are
units by its fixed radius. The centre has a z pole of
order N and a bounded w column. The A w row forces
the AQ force to be bounded in w, so Q must have a
unit z limit and zero w limit (if both coordinates
vanish, both force components diverge). Its A z row
then gives v(r_AQ)=N/3, and w_Q has exact order 2N/3.
It follows also that SQ diverges: its z difference
has pole order N and its w difference has order
2N/3, dominated by w_Q. The SQ force on Q has growth
at most N/2 in z and is bounded in w.

At least one F,G row must have a singular Q force.
If neither did, the centre's z pole would have to
be matched by T alone at both fixed sites. Since the
w centre is bounded and all other interactions are
regular, those two T interactions would both have
strong z and bounded w. This would require T to
share the w coordinate with both F and G, impossible.
(A genuine equality in both coordinates at one of
them already rules out a zero to the other.)
Thus assume Q has a zero to F, which forces z_Q=z_F
at the limit, while its w difference from F is a unit.
At G only T can balance the z centre pole. There
T must have the same limiting w as G and a unit z
difference: if it coincides with G in both coordinates,
then it cannot cancel the Q singularity at F, and a
single-column z coincidence at G gives the wrong
strong column. In the G row the T-G strong z force
has exact order N and its w force has growth N/3.

Now at F the strong w force from Q must be cancelled
by T; the w centre is bounded. Thus T has the same
limiting z as F, and since w_T=w_G differs from w_F,
both FQ and FT have a common zero order k. Their
weak z forces each have growth exactly k. To match
the centre at F requires k≥N. The pair QT also has
zero metric (the three common z limits coincide and
their w limits are pairwise distinct). At Q its
strong w force must match the FQ force (all external
forces at Q grow at most N, which is less than the
FQ force growth 3k). Thus QT has the same zero
order k. At each of F,Q,T all forces from outside
this triangle, and the central multiplier terms,
have growth at most N: for Q use the A growth N
and SQ growth N/2 just established; for T use the
G growth N, fixed A radius, and diverging ST;
for F use the fixed A,G links and diverging FS.

The following quantified form of the isolated triangle
calculation now yields the contradiction. Parameterize
orders by h=r_FQ and place the strong column first.
Off-column differences in that strong column are
units and have pairwise distinct limits. Set Z to the
strong displacement Q-F, r to (T-F)/Z in this
column, tau=r_FT/h and eta=r_QT/h. The second column
displacements then equal h^2/Z and h^2*tau^2/(r*Z).
The squared eta metric is (r-1)*(tau^2/r-1).
Each internal strong row, multiplied by h^3, is
O(h^(3-N/k)). Its leading equation forces the unit
ratios to have the collinear-resonance limits R, tau0,
eta0 with tau0^2=R^2, eta0^2=(R-1)^2; this is the
finite triangle force comparison (both force orders
dominate their external order in the strong column,
and the weak leading ratios can also be obtained
from strong compatibility at the stationary limit;
see the justification below). With r=R*v^3 and v→1,
the first strong row gives tau=tau0*v+O(h^(3-N/k)).
Squaring the second and substituting gives
    (R*v^3-1)*(R/v-1)^3 = (R-1)^4+O(h^(3-N/k)).
Its first derivative at v=1 is zero and its relative
second derivative is -12*R/(R-1)^2≠0. Thus the
ratios differ from their limits by
O(h^((3-N/k)/2)). The individual weak principal
coefficients vanish by collinearity, giving weak
internal forces O(h^((1-N/k)/2)), which are
bounded because k≥N. But at F the weak z force from
this triangle must match the z centre pole, as all
other F forces are bounded. Contradiction.

### Collinearity justification needed in the quantified step

The source-free strong leading equations alone do not
in general force collinearity of the two scaled columns.
Before invoking the quantified step, use the actual
weak rows at F and T. Their external weak forces have
growth N at both via the centre and the G strong z force
at T. If k>N, then these weak external forces are of
strictly lower growth than the internal weak order k,
so the weak leading equations at F,T do vanish and
the collinearity argument applies. If k=N, the weak
leading equations can instead have nonzero sources,
and the above quantified step does not yet cover that
case. Therefore at present the proof reduces any
type 47 arc to a finite AQ zero with exactly one
radial pole and the boundary k=N; it does not claim
full exclusion. The boundary strong triangle and its
two weak sources must be analyzed separately.
