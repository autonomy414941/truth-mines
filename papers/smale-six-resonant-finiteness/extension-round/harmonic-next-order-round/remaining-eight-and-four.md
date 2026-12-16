# Final first-order exclusions on the harmonic resonant arc

This is a companion to support-and-linear-energy-exclusions.md.
It assumes the corrected v4 pole and Puiseux/order arguments and
the later broad energy and exact harmonic eliminant reductions.
It is a proof candidate, not independent peer review or Lean
formalization. The conclusion is that all remaining algebraic
harmonic parameter coincidences are excluded: together, these
notes give the physical finite-fibre candidate for every positive
algebraic s on (1,s^2,s^2/(1+s)^2), under the same finite-place
unit and (1,6,35) light-order conditions, for sufficiently small
real positive light masses of arbitrary ratios. The threshold can
depend on s. It does not give all-positive-mass Smale finiteness.
The cube arc was already covered separately.

Normalize by swapping/scaling to 0<s<=1; write b=s^2 and
c=s^2/(1+s)^2. We use the previously exact isolation that all
non-quarter candidate s lie between 1/5 and 27/50. In particular
c<1/8, b^(2/3)<9/20. The physical first-order argument in the
companion note applies whenever the limiting real U_* is at most
7/16: the unit heavy position eventually has modulus <2/3.
Indeed U_* bounds its squared limiting norm, and 7/16<4/9.
The expression 1/(r+2/3)+r^2/2 is at least 29/40 for r>=0
(split into [0,1/2], [1/2,1], [1,3/2], [3/2,infinity);
on the second interval use 3/5+1/8). Hence the physical branch
has liminf (U-U_*)/S >=29/60, where S is total light mass.
Both remaining limits obey U_*<7/16: P_1^3=c^2/(1-c^2)
and at C1 the upper modulus is K B_1 < (7/2)c. Impose for
example (U-U_*)/S >= 23/50 on the extracted real semialgebraic
counterexample data before Puiseux selection. This compares
the same U with the signed pole blocks, and does not impose
that inequality on an arbitrary complex signed configuration.

## 1. P11: the large-light partial four side

Only the high heavy cube c(1-c^2) is in P11. Use H=1 and Q=c
on the three-extreme side, a light B of mass u and a light tail
K of mass v. The other extreme pair has masses b and e (light).
Thus S=u+v+e. The coordinate normalization is x_H=1, x_K=0,
y_K=0. Write q=c^2 and F=1+cq (F=1+c^3). The v4 safe
cell for P11 says the y_H-y_Q and y_H-y_B differences are
units, while y_Q-y_B has positive order. In addition
x_Q->q and x_B~-F/u from centre and torque. All these are
statements about the real-light Puiseux arc, after the primary
pole and signed block extraction.

The exact torque is a sum of three terms
m_i x_i^(-1/2)(sigma_i+i(e/b)^(3/2) tau_i). The B term has
order at least (3/2)ord u; the nonreal corrections to the
heavy factors have order (3/2)ord e. At leading order the two
heavy real signs cancel, with x_Q residue q. Solving the same
exact equation for the unit reciprocal square root of x_Q
therefore gives

    x_Q = q + O(u^(3/2)+e^(3/2)) = q+o(S).

The sign of the square root is absorbed in sigma_i,tau_i.
Here and below O and o are Puiseux size statements (for real
positive comparators); all complex coefficients can be used.

Put T_ij = r_ij^(-3). The B-H square is a pole because x_B
has order -ord u and y_B-y_H is a unit, so T_BH=O(u^(3/2)).
If ord y_Q<=0, y_B has the same leading value, BK is also
a pole, and division of the B x-row by x_B implies T_BQ
has residue 1/c (the tail term v T_BK is later). But in
the Q-minus-B y row the H term is an uncancelled unit:
the mutual y difference has positive order, and the tail
contributions are later. For the latter assertion when y_Q
is a pole use y_Q T_QK=O(y_Q^(-1/2)) and
y_B T_BK=O(u^(3/2)y_B^(-1/2)); if the y's are units the
same terms are bounded before multiplying by v. This is
impossible. It follows ord y_Q=t>0 and y_H is a unit.

In the K x-row

    0 = T_HK + c x_Q T_QK + u x_B T_BK,

the middle term has order -3t/2 and the first is a unit.
The last must cancel it. Writing d=ord u, the metric for
BK gives ord y_B=d+t, hence y_B is later than y_Q and
ord T_BQ = (3/2)(d-t). The same balance gives

    T_BK/T_QK -> c q/F.

In the B x-row divided by x_B, the only terms that might
be early are c(1-x_Q/x_B)T_BQ and v T_BK; the H term is
later. If t<=d, T_BQ is bounded and the row forces
ord v>=3t/2. In the Q-minus-B y difference both the mutual
term and both tail terms are then later, leaving the H unit
contradiction again. Consequently t>d, and the B x-row
forces exact leading cancellation

    c T_BQ ~ -v T_BK,    ord v = 3d/2.

Now in the Q-minus-B y row, its two potentially earliest
non-H terms group as

    (c+u)(y_Q-y_B) T_BQ + v y_Q T_QK
      ~ v y_Q (T_QK - T_BK).

The v y_B T_BK tail term is later (extra order d).
This displayed group has no cancellation: T_BK/T_QK
has real residue cq/F in (0,1). Its order is 3d/2-t/2,
and the H term is a unit. Since the left side has positive
order t, equality forces t=3d. Thus ord(y_Q-y_B)=3d.
Pair metric squares give

    r_BQ^2/r_QK^2 ~ F/(q u),
    T_BQ/T_QK ~ +- (q/F)^(3/2) u^(3/2).

Taking the ratio in the B x balance, and using v>0, yields
the real leading tail-size condition

    v/u^(3/2) -> sqrt(q/F) = c/sqrt(F).

We now need only a size bound, not the exact small complex
corrections. Since y_H is a unit, T_HK is bounded. The H
x-row has first correction O(u^(3/2))+O(v)=o(S) and gives

    r_HQ^3 = c(1-q)+o(S).

By the exact partial inertia (all x rows, no missing tail
y row), one may subtract y_B in both heavy terms:

    U4=I4 = r_HQ^2/(1-x_Q) + (1+c x_Q)(y_Q-y_B).

The limiting signed branch is fixed by its residue. The
last summand has order 3d. Consequently U4-U_* = o(S).
This does not assert the individual short-distance light
potentials all vanish; their cancellation is taken care of
by the exact inertia identity.

For the other two-extreme-plus-tail block, b is fixed,
the other extreme has mass e and the same tail has mass v.
The exact D,Q0 formula gives bounded phase and
|(b+e)/Q0^3|=(b^(-1/2)+o(1)) e^(3/2). With its
energy (b+e theta^2)D^2 and subadditivity of x^(2/3),
its modulus is at most

    b (c/sqrt(F))^(2/3) u + b^(2/3)e + o(S)
       <= b^(2/3) S + o(S).

The heavy side's o(S) error cannot supply the physical
first-order lower bound. This excludes all four P11 roots.
The necessary v/u^(3/2) residue relation also distinguishes
the escaping regime itself; no comparison of the positive
real light ratios is added to the finiteness statement.

## 2. C1: a bounded nonbinary honest four corner

The four-side has fixed masses 1,c and lights u,v, and the
companion binary has masses b and e (light). The v4 bounded
corner classification uses u,v at the same positive order
and delta=v/u ->1; the heavy multiplier exponents are zero.
In the heavy gauge put heavy 1 at (0,0) and Q at (Z,W),
with both Z,W units. If the approaching corner is (0,W),
write the light positions as (X_i,W+Y_i) for i=3,4,
where each X_i,Y_i has order 2 ord u. (The other corner
is equivalent by swapping columns.) Then alpha_3,alpha_4
have order -3 ord u and the heavy alpha_1,alpha_2 are
units. The constant energy U_*>0 implies the limiting
heavy square r0^2 is positive, by the pair-inertia formula,
so the limiting signed r0 itself is real and nonzero.

The exact stress centre gives

    alpha_4/alpha_3 = -(u/v) [1+O(u^2)].

Indeed the two heavy stress coefficients are O(1), whereas
u alpha_3 has order -2 ord u. Set t=X_4/X_3, k=Y_4/Y_3.
The exact squared-distance ratio Dziobek identities then
give

    t = delta^(2/3) zeta [1+O(u^2)],
    k = delta^(2/3) zeta [1+O(u^2)],

with the *same* nonreal cube root zeta on the surviving
corner; its phase equality at leading order is the
earlier strict phase classification. For instance
(r14^2/r13^2)^3=(alpha_1 alpha_3+M^-1)^2/
(alpha_1 alpha_4+M^-1)^2, and the w ratio (W+Y4)/(W+Y3)
differs from 1 by O(u^2). Taking a cube root with the
chosen leading phase preserves this error. The y formula
is identical using heavy Q (the x ratio is a unit close to 1).

Let M=1+c+u+v, R=r_HQ^3/M, and R0=1+-3 sqrt(3)
as from the bounded corner. The exact metric product gives

    r_13^2 r_23^2 = -ZW X_3 Y_3 [1+O(u^2)],
    r_34^2 = X_3 Y_3 (1-t)(1-k).

Cube these equations and use Dziobek. Replacing
alpha_1 alpha_3+M^-1 or alpha_2 alpha_3+M^-1 by its
stress product incurs only relative O(u^3); the light-light
product has even smaller error. This yields

    (alpha_1 alpha_2)^2 (ZW)^3
       = -(alpha_4/alpha_3)^2[(1-t)(1-k)]^3[1+O(u^2)].

The left side is exactly (1-R)^2 since ZW=r_HQ^2 and
alpha_1 alpha_2=r_HQ^(-3)-M^-1. Hence

    (1-R)^2 = F_zeta(delta)+O(u^2),
    F_zeta(delta)=-delta^(-2)(1-delta^(2/3) zeta)^6.

At delta=1 one has F_zeta(1)=27 and
F_zeta'(1)= -18 i sqrt(3) for zeta=e^(2 pi i/3),
and the conjugate for the other choice. In particular
the first derivative is nonzero and purely imaginary.
Since R0-1 is real and nonzero, Taylor comparison gives

    R-R0 = i kappa (delta-1) + O((delta-1)^2+u^2),

with kappa real nonzero. All ignored metric changes are order
u^2 and higher; no first-order heavy term was dropped.

By pair-square inertia the light-heavy entries are O(u^3)
after mass weighting and the light-light term later, so

    U4 = c M^(-1/3) G(R) + O(u^3),

where G(R) is the local analytic branch R^(2/3) with positive
real value G(R0)=|R0|^(2/3). It exists equally at the negative
R0 by taking the square of the local real-root branch, and
G'(R0)=2 G(R0)/(3R0) is real nonzero. Thus Im U4 has leading
coefficient a nonzero real constant times delta-1, with error
O((delta-1)^2+u^2). But the exact total physical U is real,
and its signed companion binary has modulus O(e).
It follows delta-1=O(e+u^2): if its order were strictly
earlier than both e and u^2, its imaginary contribution
would be uniquely earliest. The real part of R-R0 is then
O(e^2+u^2)=o(S). The same is true for the real part of
G(R)-G(R0), since its derivative at R0 is real and the
second-order remainder is O(e^2+u^2).

Expanding the explicit M factor now gives

    Re(U4-U_*) = -U_*(u+v)/(3(1+c)) + o(S).

The binary can add at most b^(2/3)e+o(S) to the real part.
This is strictly below the physical first-order lower
bound fixed above. It excludes both corner choices at every
one of the eight remaining C1 parameter values.

## Result and limitations

The prior rational/no-candidate argument covers values
outside the finite eliminant coincidence set. Its actual
support filter and linear estimate remove S40 and S44
(see support-and-linear-energy-exclusions.md). The above
two calculations remove P11 and C1. Thus the harmonic
candidate is no longer restricted by algebraic degree or
exceptional values of s. No comparison of the light masses'
real scales or of their light unit residues was used.
The two entire resonant arcs still have Tomar's verified
projective witnesses on F=0; priority versus hierarchical
small-mass methods is not claimed. A fully independent
review of the geometric proof, all arithmetic inputs and
the interfaces to the order tables remains necessary.
