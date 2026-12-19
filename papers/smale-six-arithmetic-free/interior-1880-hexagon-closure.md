# Exclude nine-edge type 1880: the fixed hexagon

Author proof, not independently reviewed. Choose opposite
hubs A,B of the cycle. The two three-bar paths between them
are A–P–Q–B and A–R–S–B. The hub separation d varies.
Take a zero place with A=(0,0), B=(d,d), in z,w columns.
Each of the four path members has a prescribed positive
radius to its own hub. Centre-corrected force coefficients
are r^(-3)-1/M. In each hub row and each column the
mutual hub force has nonzero order d^(-2).

## A local fixed-path metric calculation

For one path A–P–Q–B, put U=r_AP^2,V=r_BQ^2,
u=r_BP^2,v=r_AQ^2. If both opposite hub metrics vanish,
both movers must pole at exact order 1/d in one column,
and the fixed path bar forces that pole column to agree.
For example in z their limits after multiplication by
d are U and -V. The two-circle equations give
z_P=(U-u)/d+O(d), w_P=d*U/(U-u)+O(d^3),
z_Q=(v-V)/d+O(d), w_Q=d*v/(v-V)+O(d^3).
The middle squared metric is an analytic function
F(d^2,u,v) on this choice of leading roots. This follows
directly by solving the corresponding simple leading
quadratic roots for d*z_P,d*z_Q and using their fixed
own-hub products for w_P/d,w_Q/d. Its formula at
d=0 is
(U+V-u-v)*(U/(U-u)-v/(v-V)).
At u=v=0 it is exactly U+V-d^2, since
P=(U/d,d), Q=(d-V/d,0).
Thus fixedness demands the limiting value U+V, and

    0 = -d^2 + (V/U)*u + (U/V)*v
                 + O((u,v)^2,d^2*(u,v)).

This is also the applicable formula with columns exchanged.

## Exclude poles above order 1/d

Call a mover high if it grows faster than 1/d. It can
only be high in one column by its own-hub attachment.
If the two members of a path are high in opposite
columns, their fixed mutual metric diverges. If both
are high in z, their w coordinates differ by
d+o(d), so the bar forces both z polar leading parts
to be the same (their difference is O(1/d)).
Thus high poles in each path have one direction
and contribute a nonzero weighted principal part.
The two paths cannot have high poles in opposite
columns: the centred-inertia product of the two
leading centre poles dominates every uncentred term,
since each high member's other column is O(d) and
every low member's product is at most O(1) plus
a d times coordinate correction, by its fixed
own-hub radius. Hence, if there are highs, place
them all in z.

A high mover has divergent nonattached hub metric
(the bounded column difference is asymptotic to
+d or -d), and its fixed-own-hub weak w force is
regular. The w force at an opposite zero of a low
mover of z pole type has growth k-1, where k is
the distance zero order (its z difference poles at
order one and w difference is the squared metric
divided by that). Thus if it alone must carry the
weak hub term d^(-2), k=3.

If both paths contain highs, the only way to supply
both weak hub rows is for each path to have exactly
one high, attached to different hubs, with the two
low companions vanishing to the opposite hubs.
These low companions must use z poles: otherwise
the fixed bridge to a high in z would have both
coordinate differences with poles. Their zero
orders are both three. In a strong z hub row the
low opposite zero contributes growth order ten.
Thus at least one high must have pole order >=10
to balance such terms (all other uncorrected or
centre contributions are bounded by their high
orders, apart from the lone opposite low zero).
But its fixed bar to the low companion is
impossible: in coordinates relative to the high's
attachment hub its other column has order >=10
and the low companion's has exact order seven,
while their z difference has order >=10 as a pole.

If just one path contains highs and both its
members are high, the other path's low opposite
members are the sole suppliers of both weak
hub rows. Their zeros have order three, so their
fixed middle bar contradicts the local metric
formula (u,v=O(d^6)).

The remaining high case has one high P in just
one path; exchange hubs to make it attach A.
In the entirely low path A–R–S–B, the B weak
row forces RB zero of order three, since the
high P is regular in w there and Q and S have
fixed B radii. If SA does not vanish, the A weak
row requires QA zero of order three (Q must use
z polarity by its fixed bar to P). Its strong
force has order ten, requiring P order at least
ten, again incompatible with their fixed bar.
If SA also vanishes, both opposite zeros in the
low path use the same column; RB already uses
z polarity to give its required weak force.
Apply the metric formula: u=O(d^6) forces
v~(V/U)*d^2, since its coefficient U/V is
nonzero. Thus SA order one only contributes
bounded weak force at A. Again QA must carry
the A weak row at order three, giving the
same fixed-bar contradiction. No high poles
remain.

## Both low paths contradict their middle bars

Now every mover is O(1/d). At each hub the
two fixed-radius forces are at most order one.
The two nonattached movers must both have
zero distances there: a single one would
necessarily have an isotropic 1/d pole by
its own positive fixed radius, and so could
not balance both equal d^(-2) orders in the
two columns. Thus all four opposite radius
zeros occur, and both movers in a path have
the same pole column.

If the two paths share that column, at either
hub the largest opposite zero order k must
be at least three to supply the weak column
against d^(-2). Its strong force of order
1+3k must be canceled by the other opposite
zero, forcing equal k. Weak cancellation may
occur, but only k>=3 is needed: both squared
zeros are O(d^6), contradicting each path's
fixed bar formula at order d^2.

If the paths use opposite columns, at each
hub the greater zero order cannot exceed 1/3:
its strong term would be unique above d^(-2)
in that column (the other weak term is at
most the greater order minus one). Then both
zero orders must be exactly 1/3 to produce
the two hub balances. With a path z-polar,
the leading terms in the two hub rows give
r_AQ^3~(m_Q*V/M_B)*d and
r_BP^3~(m_P*U/M_A)*d; the w-polar path
uses the other column with the same signs.
In particular u^3 and v^3 have positive real
principal coefficients relative to d^2,
while u,v have order d^(2/3). They cannot
cancel with the positive coefficients V/U
and U/V in the fixed metric formula: their
ratio would have to have a negative real cube.
Contradiction.

Every zero place of the varying hub distance
d is thus impossible, excluding 1880.
