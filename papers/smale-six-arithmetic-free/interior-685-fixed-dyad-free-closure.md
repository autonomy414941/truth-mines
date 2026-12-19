# Exclude nine-edge type 685: fixed dyad across a triangle bar, plus free point

Author proof, no independent review. Fix triangle A,B,C.
The dyad has bars A–P–Q–B, with ground bar A–B length D>0;
R is free. A fixed dyad would give five fixed positions,
excluded already. Use the exact degree-two projection and
its single/double places from the 5941 notes.

## A double dyad place is impossible

At a double place, P and Q have z poles with the same
principal part and w limits w_A,w_B, respectively. If R
is finite, the C row has both polar forces regular and
at most a single finite zero force, which could not
balance a z-only centre pole (the two equal dyad pole
coefficients give that pole by positivity). Thus R
also has a pole. If R has both columns with poles, its
force at C is regular while the centre w pole lacks a
second contribution. If R poles only in w, among A,B
at least one site has R's z limit different, so that
site's w forces are regular and cannot balance the
lone centre w pole. Thus R poles in z with finite
w limit W.

If W is not w_C, the C row forces a bounded centre.
At least one of A,B then has W different from its
own w coordinate. Its attached polar force has a
pole with fixed radius, and both other forces there
are regular, contradiction. So W=w_C. Use Z=c_z at
the pole: it is unbounded by the A or B attached
force, all the other interactions there being
nonattached pole forces that decay. The A and B
rows give

    z_P = lambda_P*Z + K_P + O(Z^(-1/2)),
    z_Q = lambda_Q*Z + K_Q + O(Z^(-1/2)),

with lambda_P,lambda_Q>0; initially the remainders
are just o(1), which suffices to determine all pole
orders. The centre identity then expresses z_R
in that form too, with real lambda_R!=0 (else R
bounded), and hence the decay estimates yield the
displayed remainders. At the C z row the matched
R signed inverse cube is a nonzero constant plus
O(1/Z), since its uncorrected matched term is
Z+O(1). Therefore all three w coordinates are
their matching fixed limits plus constant/Z and
O(1/Z^2), including R by its finite nonzero
C metric. The centre w expansion has the same form.

In each fixed w row the matched term has no
Z^(-3/2) coefficient. The two off-match coefficients
must cancel. Their form, with signs, is
m_j*lambda_j^(-3/2)*(w_j^fixed-w_i^fixed)^(-1/2).
Squaring the cancellation requires the ratio of
the two w differences to be real, of sign
sign(lambda_j*lambda_k). Noncollinear fixed sites
cannot satisfy this. For collinear sites, the
three ratios have signs +,+,- (two endpoints
and one middle), whose product is negative, whereas
the product of the three lambda-pair signs is
positive. Contradiction. This step does not assume
the free body's lambda is positive.

## Only one projection component can lack doubles

If a four-bar projection is nonsquare, a double
place is accessible and has just been excluded.
Thus the projection has one of the square-length
equalities. In the deltoid case b=D,l=a and a!=D,
the finite single branch is Q=A identically and
not physical; the other branch has a double place.
In the parallelogram case a=b,l=D, the pure
translation has a double place as well. The
nontranslation component uses the single place;
if all lengths equal its single branch is again
a permanent collision. Hence only the
nontranslation parallelogram with a=b!=D and l=D
needs attention. These facts also follow from the
unique local single and double roots in the 5941
projection note.

## The single pole fails too

Take z_P=Z unbounded and Q finite with w_Q->w_A.
Q has nonzero relative z limit alpha=D-b^2/D and
its w deviation from A has exact order 1/Z by
beta=a^2-l^2!=0. Thus its A distance has order
Z^(-1/2), with force growth Z^(3/2) in z and
Z^(1/2) in w.

If R finite, at B the P force is regular and
Q fixed, so the only candidate is a finite R
zero, which cannot balance just one centre pole.
Thus R unbounded. With two pole columns for R,
the B w equation is impossible (all forces
regular except the noncontributing z-only P
there, and Q fixed). If R poles in the opposite
column from P, the uncentred inertia terms have
at most the individual pole orders and the
centre product has their sum, impossible.
Thus R uses z. If its w limit differs from w_A,
the A w equation has an unmatched Q singularity
(P fixed there, R regular, w centre bounded).
Hence it shares w_A. At B all forces are then
regular, so the centre is bounded and
z_R=-(m_P/m_R)*Z+O(1). To cancel Q's A w force,
the signed A-R distance must vanish with order
3/2 in 1/Z (its w force is w-difference divided
by cube, with w-difference=distance squared
divided by its z pole coordinate). But then its
z force grows as Z^(11/2), whereas the Q z
force is O(Z^(3/2)), the attached P force O(Z)
and the centre bounded. Contradiction.
