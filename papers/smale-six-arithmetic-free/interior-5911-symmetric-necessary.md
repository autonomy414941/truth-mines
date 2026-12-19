# Eight-edge type 5911 with a symmetric satellite pair

Author necessary conditions, not a full exclusion. Retain the
eight-edge inventory notation: fixed radii for satellites i
from A,B are a_i,b_i, hub distance d varies, and P of mass m
is fixed to satellite 4. Let M be total mass. For d=0 the A
and B centre-corrected force comparison in the 5907 hub note
uses only the three common satellites and the fourth unanchored
body, so still yields X/d->k!=0,1 real, Y=O(d^2), and
limiting signed ratios AP/d=-k and BP/d=k-1. In particular

    k^2=m/M_B,   (k-1)^2=m/M_A,
    r_{P4}^2=a_4^2-k*(a_4^2-b_4^2).

At d=infinity, orient y so satellite 4 has z/d->0, w/d->1.
Denote by L all satellites of this phase and R the opposite
phase, and by M_L,M_R their total masses. The nonsymmetric
same-phase case was excluded, so R is nonempty. Write
p=lim(z_P/d), q=lim(w_P/d), with finite limits because the
previous O(d) estimate for P uses only the hub equations
and works with mixed phases as well. The fixed P–4 radius
gives p*(q-1)=0. The order d^2 coefficient of inertia is

    M_B + m*p*q
    -(M_B+M_R+m*p)*(M_B+M_L+m*q)/M = 0.

If p=0 and q!=0 the A-P radius cannot vanish (a vanishing
radius would force both P coordinates o(d) by the A row).
Thus its force coefficient is bounded, and the A z row
gives
sum_{i in R} m_i*(a_i^(-3)-1/M)=M_B/M.
If p=q=0 the inertia relation gives
M_R*M_L=M_B*(M_A+m).
If q=1 and p!=1, use the B w row analogously to obtain
sum_{i in R} m_i*(b_i^(-3)-1/M)=M_A/M.
If p=q=1 the inertia gives
M_R*M_L=M_A*(M_B+m).

Therefore each phase partition achievable at d=infinity
requires at least one of these four explicit equalities,
in addition to the d=0 radius/mass relation. The constraints
must be checked jointly across the available branches:
when the third satellite square class differs from that
of the opposite-sheet pair, its phase can be chosen
independently (while orienting the attachment phase).
No argument excludes all simultaneous equality cases yet.
