# Exclude paired single poles by the half-order energy coefficient

Author proof completing the type 5941 argument. Not independently
reviewed. Use the pole classifications and length projection in
interior-5941-dyad-poles.md and interior-5941-regular-exclusion.md.
The latter excludes any physical two-dyad curve with a missing
single-pole place (including the double-translation and the
deltoid pair). It remains only to exclude an actual paired single
pole. No fixed length is assumed generic below.

## Orders and finite scaled distances

Assume the paired singles at hub A (exchange hubs/columns if
necessary): z(P_1)=Z is unbounded, z(P_2)=c Z+O(1) with
c=-p_1/p_2<0, and Q_1,Q_2 are finite. In particular the z
centre is bounded by the opposite hub force row; the w centre
is also bounded. Set s=1/Z, extended by a square root if needed.
Big-O in powers of s means a valuation inequality.

The P-P squared distance has a nonzero positive leading value:
it is asymptotic to
(1-c)*(a_1^2-a_2^2/c), using w(P_j)=a_j^2/z(P_j).
The P_i–B squared metric is asymptotic to -D*c_i/s, with
c_1=1,c_2=c. Both coupler lengths P_i-Q_i remain fixed.
Each other cross squared metric P_i-Q_j (i!=j) is bounded,
since Q_j has bounded z and w=O(s). Its limit cannot be
zero. Otherwise its z force at P_i is larger than 1/s while
all other forces at P_i are O(1/s): P-P has a nonzero metric,
P_i-A and P_i-Q_i are fixed, and P_i-B diverges. This would
contradict the bounded centre and the central configuration
equations. Hence all these finite metrics are units.

In the two finite Q expansions about A write
alpha_j=D-b_j^2/D, beta_j=a_j^2-l_j^2 as before.
The local branches for Q are analytic in 1/z(P_j). Both
alpha and beta cannot vanish for a physical component: then
Q=A identically is the unique finite branch (by the
invertible Jacobian at that branch). The types of the two
Q must agree. Indeed their A force components in w have
distinct nonzero growth orders in 1/s:
regular alpha,beta!=0 gives 1/2;
alpha=0,beta!=0, an actual collision, gives 2;
beta=0,alpha!=0 gives 1.
In the last case the nonzero leading w coefficient
at order s^2 follows from the exact fixed bar, as the
coefficient of 1/z(P_j)^2 is -a_j^2*alpha_j. No other
force can cancel an unmatched w term at A: the P
forces are regular in w and the centre is bounded.

Set (u,v)=(0,1),(1,1),(0,2), respectively, in the
regular, actual-collision and vanishing-beta types.
Write the Q columns in the form z=s^u*z_tilde,
w=s^v*w_tilde. The scaled coordinates have limits
with O(s) corrections. This follows from the two
Laurent expansions and z(P_2)=c/s+O(1), with no
assumption that other coordinate functions are
unramified in s. Both scaled distances Q_i–A are
nonzero by their leading coefficients.

The scaled distance Q_1–Q_2 is also nonzero. For the
regular and vanishing-beta types, if the limiting z
values differ but the limiting scaled w values agree,
its singular z-force at Q_1 dominates even the order
1/s^(3v/2) of the Q_1–A z-force. If the z limits
agree, the two b radii agree; the Q lie on the same B
circle near w=0, with z an analytic function of w
of nonzero derivative. Both difference orders are
at least v, so their mutual force has growth at least
1/s^(2v), again higher than the Q_1–A z-force.
For the actual-collision type z=-w+O(w^2)
for both Q on the B circle of radius D. A zero
scaled mutual distance requires the two scaled
vectors identical, making the mutual force strictly
larger than order 1/s^2. In all these comparisons the
other forces at Q_i have z growth at most 1/s and
bounded w: their interactions with P_i and P_j use
the nonzero finite metrics just established, and
their B radius is fixed. Thus a zero scaled Q-Q
distance is impossible in any type.

## Stationary finite cluster has no half-order term

On the nonzero limiting metrics let F be the *signed*
Newtonian potential of the three-point cluster
{A,Q_1,Q_2} in the scaled coordinates, taking the
signs from the same meromorphic distance roots.
Locally its three square roots and F are analytic
at the limiting scaled shape (choose the finite cover
for s^(1/2) in the regular type). The ordinary cluster
force exponents at Q in z,w respectively are
(u+3v)/2 and (3u+v)/2, i.e.
(3/2,1/2), (2,2), or (3,1). They strictly exceed the
noncluster growth bounds (1,0) above. Thus both
columns of the cluster's leading force vanish, so
the gradient of F in the scaled Q coordinates
vanishes. Since A is at zero and F is homogeneous
of degree -1 under simultaneous scaling of the
columns, Euler's identity also gives F=0 at the
limiting scaled shape. The O(s) scaled coordinate
changes now give F=O(s^2) by Taylor expansion, and

    U_{A,Q_1,Q_2} = s^(-(u+v)/2)*F = O(s).

All other finite nonzero metrics likewise give
a constant plus O(s) in the potential: use the
Laurent expansions for the Q and the bounded
correction in z(P_2); products with a pole
coordinate change by O(s) after taking the finite
leading metric. The fixed lengths give constants.
The only contributions that can supply an s^(1/2)
term are therefore the two P_i–B distances.
Their squared leading ratio is c<0. With positive
mass products their leading inverse-distance terms
cannot cancel even allowing signed roots (squaring
cancellation would give a positive squared ratio).
Hence U has a nonzero half-order term, contrary to
its constancy on the physical curve.

This rules out paired singles in every synchronized
local type. With the missing-single cases in the
degree-two projection argument, it excludes 5941.
Together with the exact graph inventories and the
5911 closure, a nonconstant fixed-positive-mass
six-body physical curve must have at least nine
varying distances. This is a necessary condition on
the union of all zero places, not full finiteness.
