# Type 5941: exclusion of the regular length regime and double translation

Author proof, not independently reviewed. Notation and pole
classification are those of interior-5941-dyad-poles.md.
These extensions eliminate certain regimes, not the whole
eight-edge type.

## Four-bar projection sends both types of pole to the same component

For one dyad A-P-Q-B with sides a,l,b,D, put t=z_P and
w_P=a^2/t. The squared diagonal x=|P-B|^2 in the complex
metric is (t-D)(a^2/t-D). Resolving Q from its two
circles about P,B requires a square root whose square
class is represented by

    (x-(b+l)^2)*(x-(b-l)^2).

This follows from the circle-coordinate projection and its
perpendicular coordinate, whose square is the product above
times a nonzero square over C(t). For example with Dvec=P-B,
write Q=B+u*Dvec+v*J(Dvec), where
u=(x+b^2-l^2)/(2x), and
v^2=(b^2/x)-u^2=-(x-(b+l)^2)*(x-(b-l)^2)/(4x^2).

The two numerator quadratics in t have disjoint roots and
nonzero leading and constant coefficients. One has a double
root just when its threshold is (a+D)^2 or (a-D)^2, the two
critical values of x. Hence the product is square iff
{b,l}={a,D}, as unordered pairs of positive lengths.
The swapped projection similarly has exceptional equality
{a,l}={b,D}. No use of a generic four-bar assertion is needed.

At t=infinity, one branch has Q finite: its w is O(1/t)
and its z tends to D-b^2/D by the two bars. The other has
z_Q=t+l^2/D+O(1/t), w_Q=D+O(1/t). The two simple local
branches follow from the radius and fixed P-Q equation:
for the finite branch use the unknowns z_Q,t*w_Q; for the
double branch write z_Q=t+u, w_Q=D+b^2/(z_Q-D), and
the bar has leading uD=l^2. If the projection discriminant
is nonsquare, both branches belong to the same irreducible
dyad curve. Its function field is a subfield of that of the
physical curve; either place lifts. A varying physical dyad
has varying t: if P were fixed, the Q circles at P and B
have at most two intersections since physical P != B.

## A regular eight-edge dyad curve is impossible

Suppose neither dyad has an attachment radius equal to D
or a link length equal to either attachment radius.
Suppose at least one dyad has nonsquare discriminants at
both hubs. Its available single pole at A must be paired
with a single pole of the other dyad there; the preceding
pole lemma gives a_1=a_2. The single pole at B yields b_1=b_2.

Return to the paired single at A and write Z=z_P1.
Put b=b_1=b_2, so both bounded points Q have the same
limiting z value alpha=D-b^2/D != 0. Both have
w(Q_j)=beta'_j/Z+O(1/Z^2), beta'_j!=0: use
z_P2=-(p_1/p_2)Z+O(1) and the regular expansions.
Their signed A-distance leading coefficients R_j satisfy
R_j^2=alpha*beta'_j in a common square-root parameter.
At A, the dominant z forces at order Z^(3/2) and the
dominant w forces at order Z^(1/2) respectively give

    alpha*(q_1/R_1^3+q_2/R_2^3)=0,
    q_1*beta'_1/R_1^3+q_2*beta'_2/R_2^3=0.

The attached P forces cannot affect either comparison:
their z order is one and their w are bounded. Therefore
beta'_1=beta'_2. Both Q points are on the same B circle,
and their z coordinates are analytic functions of their
w coordinates at w=0 with nonzero derivative. Their
differences in both columns consequently have equal
vanishing order at least two in 1/Z. Their mutual force
in either column has growth at least Z^4.

At Q1, the other Q force cannot cancel: its force toward
A is O(Z^(3/2)), toward B regular, toward P1 O(Z), and
toward P2 O(Z) as well because r_Q1P2^2 tends to l_2^2:
the correction from Q2-P2 is at most O(1/Z) by Q1-Q2
of order at least two in both columns. The centre is
regular. Contradiction.

This is a regular length exclusion, not a claim that all
degenerate branches admit single poles or the regular
force orders.

## Both dyads are pure-translation parallelograms

Consider also the special branches on which
Q_j=P_j+(D,D) and the common attachment radius of dyad
j is a_j=b_j. Put z(P_j)=t_j and w(P_j)=a_j^2/t_j.
When one t_j has a pole, the other dyad cannot be finite:
the double–finite alternative in the pole lemma forces
w(P_other)->D and w(Q_other)->0, incompatible with
w(Q_other)=w(P_other)+D. Opposite-column poles are excluded
by inertia. Thus the t_j poles occur together, and
exchanging columns proves the same for their zeros.

If all corresponding pole and zero orders agree,
t_2/t_1 is a meromorphic unit and hence constant on the
complete curve. If there is an unequal order place,
exchange columns if needed to assume poles of differing
orders in z. Both hub z equations have linear terms

    sum_j (p_j/a_j^3-S_j/M)*t_j = O(1),
    sum_j (q_j/a_j^3-S_j/M)*t_j = O(1).

Every nonattached metric diverges and its non-centre
force contribution is O(t_j^(-1/2)), so the bounded
remainders are justified. At unequal orders the leading
coefficient and then the lower coefficient vanish in
both equations. Hence p_j=q_j and a_j^3=M/2 for each j.

With K=M_B+q_1+q_2, the variable part of centred inertia
is, up to a fixed additive constant,

    D sum_j (q_j-K*S_j/M)*(t_j+a_j^2/t_j)
      - S_1*S_2/M*(a_2^2*t_1/t_2+a_1^2*t_2/t_1).

At the unequal order place, the larger t pole is stronger
than any ratio pole, so its coefficient q_j-K*S_j/M
vanishes, giving K=M/2 since p_j=q_j. Both linear
coefficients then vanish, and inertia gives a quadratic
with constant coefficients for t_1/t_2, so it is
constant in this case as well.

In either case, the physical t_j share a single varying
unit-circle phase. Every physical distance is the modulus
of a fixed offset vector plus a constant complex multiple
of that phase. At least P1–B has both nonzero offset and
nonzero phase coefficient. The positive Fourier argument
in interior-sparse-collision-graphs.md excludes constant
U (or use positive divergence at an equal-length real
collision). Thus this special translation–translation
branch is excluded.

Still unexcluded are mixed/singular length branches, in
particular those with missing single places or with
vanishing alpha or beta in the paired-single expansion.
