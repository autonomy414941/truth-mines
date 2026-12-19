# Type 922: the zero hub place forces a three-body collision profile

Author necessary conditions, not a full exclusion. The fixed graph
has hubs A=0,B=1, two common fixed-radius satellites 4,5, and
a fixed two-edge appendage A–P–Q (P=2,Q=3). The variable
hub distance d has a zero on the same completed physical curve.
In the hub frame A=(0,0), B=(d,d) in z,w, the common satellites
are O(1/d) in both columns. Let a=AP and ell=PQ be fixed
positive radii; use signed distances elsewhere.

## Bound P and Q and locate Q

If z_P has pole order greater than that of 1/d, then w_P
is o(d). If w_Q also has growth greater than 1/d, fixed
PQ forces z_Q to share z_P's polar part. Inertia at the
product of those two large orders has single uncentred
term m_Q*z_Q*w_Q, while the centre product subtracts
m_Q*(m_P+m_Q)*z_Q*w_Q/M. The remaining satellite terms
and their centre contributions are strictly lower (their
columns O(1/d)); the residual coefficient is nonzero.
Thus w_Q=O(1/d). At B in w, P's force is regular:
its B squared metric diverges, and w_P-d=O(d).
The Q term must therefore carry the centre-corrected
force of order d^(-2) in this column, so BQ vanishes.
If z_Q grows faster than 1/d, BQ zero gives w_Q~d,
and fixed PQ then gives z_Q-z_P=O(1/d); hence AQ
diverges and Q's w force at A is O(d), impossible
in that row. Otherwise z_Q=O(1/d); fixed PQ then
gives w_Q=o(d) because z_P dominates. The B w term
now requires BQ^3 to have order d^3, so z_Q=O(d).
At A the Q w-force is then strictly stronger
than d^(-2): its magnitude order is that of
1/(z_Q^(3/2)*w_Q^(1/2)), with signed choices of roots.
Every other A term is at most d^(-2), contradiction.
This excludes high P in either column.

At A all terms except the Q interaction are now
known to have growth at most d^(-1) after removing
the leading mutual hub interaction. In Cartesian
coordinates the centre-corrected Q force must have
horizontal leading -M_B/d^2 and vertical O(1/d)
(with Q's mass included). Thus Y_Q/X_Q=O(d).
If Q were beyond O(1/d), both its isotropic columns
would grow at the same high order (since its
Cartesian vertical is smaller), incompatible with
its fixed PQ metric when P is only O(1/d).
Consequently AQ must vanish, since the force
scalar otherwise stays bounded. The ratio and
metric then force X_Q=k*d+O(d^2), Y_Q=O(d^2),
k!=0. The horizontal error bound follows by
inverting the signed AQ inverse-square leading
term and using Y_Q/X_Q=O(d).

## BP does not vanish

If BP vanishes, P must have a column pole of exact
order 1/d (otherwise, with AP fixed, the difference
BP^2-AP^2=d^2-d*(z_P+w_P) tends to zero).
Say z_P~a^2/d, w_P~d. Fixed PQ then gives
ell^2=a^2*(1-k), so k is real and k!=1 (ell>0).
Thus both Cartesian components of the Q–B
interaction have the same horizontal leading profile
as the axial difference (k-1)*d, or equivalently
its two isotropic leading force coefficients agree
at order d^(-2). The fixed PQ equation also gives
z_P=a^2/d+O(1): indeed w_Q=k*d+O(d^2), and
z_P*w_Q=a^2-ell^2+O(d^2), since z_Q*w_P=O(d^2).
Then w_P=d+O(d^2), and BP has vanishing order at
least 1/2 in powers of d. Its z-force is stronger
than d^(-2), while Q–B and the hub interaction
have at most that order. Contradiction.

With BP bounded and nonzero at the place, the
B force comparison gives k!=1 and the same
signed three-body hub profile as in 5907:

    k^2=m_Q/M_B,    (k-1)^2=m_Q/M_A,
    AQ/d -> -k,    BQ/d -> k-1.

Finally, if ell=a then P has no full 1/d pole
in either column; otherwise its leading column
is (a^2-ell^2)/(k*d) and
lim BP^2=a^2-(a^2-ell^2)/k != 0.
These conditions do not yet give a contradiction:
one still needs a second place or higher force
identity on the two common-satellite branches.

## Next pole-order constraints for unequal lengths

For ell!=a write lambda=(a^2-ell^2)/k, the nonzero
P pole coefficient in its divergent column.
Each nonzero delta_i=a_i^2-b_i^2 satellite also has
one pole column with coefficient delta_i in this hub
gauge; use delta_P=lambda. The uncentred moment about
A remains bounded, so divergent mass-weighted sums
in both columns cannot occur (centred inertia
subtracts their product).

Put H_i=k^3*(r_Ai^(-3)-1/M)
+(k-1)^3*(r_Bi^(-3)-1/M), with the signed opposite
radius limit at P established above. The next
d^(-1) horizontal and vertical hub balances,
eliminating the first corrections of Q as in the
5911 note, require sum m_i*delta_i*H_i=0
and sum s_i*m_i*delta_i*H_i=0, where s_i
distinguishes its pole column (the factor i in
Cartesian y is common). Thus the weighted H sum
in each column group separately is zero. If the
two satellites use opposite columns, P must
cancel the mass pole coefficient of the satellite
sharing its column exactly. The two H values
in that pair then agree, and the other satellite
must have H=0. These are necessary restrictions;
they do not yet contradict the other places.
