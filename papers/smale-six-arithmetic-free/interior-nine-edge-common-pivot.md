# Mask 63: common pivot and three satellites

Author partial analysis, not an exclusion of all lengths and masses.
Fix triangle A,B,C and put A at zero. Three satellites have
fixed radii R_i>0 from A and z,w=(z_i,R_i^2/z_i); write m_i
for their positive masses. The centred inertia fixes c_z*c_w,
because the uncentred inertia about A is constant. The force
at A also gives

    sum_i m_i*(R_i^(-3)-1/M)*z_i = constant

and the w counterpart; the fixed-body terms are constant.
Use only places on the actual physical curve.

## Pairwise distinct radii: excluded

At an unbounded place, both centre columns cannot have
poles by constant c_z*c_w. If two or three satellites
have poles, either both B,C forces are regular, or at most
one bounded satellite could contribute a zero there.
That finite zero would diverge in both columns, so cannot
match a centre pole in just one. Hence the centre is
bounded.

If only one satellite has a pole, the centre has just one
pole column. Its force is regular at B,C (its other
column tends to zero). Both finite satellites would
need zero distance to each B,C, since one finite zero
cannot match a one-column centre pole. They cannot
agree in the same column at B and at C: if their
respective other-site equalities are in the same
column, they would have identical limits and thus
equal radii. More explicitly, each of the finite
satellites has zero to B and C by *opposite*
columns, because B,C have distinct z,w; if they
use the same assignment their positions and radii
coincide. Thus they alternate. A given finite
satellite's two distance orders to B,C agree,
because its z,w product is its fixed nonzero
radius squared and both coordinates are nonzero
at the crossed limit. If the two distance orders
are p,q>0, cancellation of the w forces at B
requires 3p=q, and at C requires p=3q. This is
impossible. So there is no lone pole.

At the greatest pole order, bounded centre and
the A z row require sum m_i*c_i=0 and
sum m_i*c_i/R_i^3=0 for leading coefficients
(assuming the pole column is z). Distinct
radii force exactly three nonzero coefficients;
opposite-column poles are then impossible
because all three are already in this column.
Their ratios are real, since the two real
linear equations have a one-dimensional kernel.
Choose Z=z_1; solving the same exact two linear
equations with bounded right sides gives
z_j=c_j*Z+O(1). Consequently
c_w=C_0+C_1/Z+O(1/Z^2). At B the w forces
from these poles have order Z^(-3/2), so
C_1=0 and their order Z^(-3/2) coefficient
must vanish. Its three terms, up to one
shared complex factor, are
+/-m_i*c_i^(-3/2). Since the c_i are real
nonzero and weighted sum zero, there are both
signs and a sign class with just one element.
The two sign classes give orthogonal real
directions, so a singleton cannot cancel.
Contradiction.

## A simple two-equal regime

If R_1=R_2=r and R_3!=r, eliminating the first
two satellites from the A force gives
z_3=alpha*c_z+beta and w_3=alpha*c_w+bar(beta),
where alpha is real. If alpha and beta are
both nonzero, the fixed physical radii of c
and satellite 3 force c constant (intersection
of two circles); hence 3 is fixed and the
four-fixed-body theorem applies. If alpha=0,
3 is fixed directly. This does not cover
the remaining beta=0 regime.

## All radii equal and centre fixed: excluded

If all R_i=r and r^3!=M, the A force directly
makes the centre fixed; assume a fixed centre
also in any other specialization. At any pole
the satellites' weighted coordinate poles cancel.
If exactly two pole, they use the same column
with negative real coefficient ratio. The
third stays bounded. From exact fixed sums
of z,w and w_i=r^2/z_i, this third point
and the bounded corrections of the two polar
points are analytic in s=1/z_1: solve z_2
from the z sum, then the w sum has nonzero
derivative -m_3*r^2/z_3^2 with respect to the
finite nonzero z_3 at s=0. The finite point
cannot collide with B or C (alone singular
against a bounded fixed row). Its forces
are analytic in s, whereas the two polar
w forces at B have noncancellable
s^(3/2) coefficient, because their leading
coefficients have negative real ratio.
Contradiction.

If all three pole, they do so in the same
column; otherwise an isolated pole in the
other column contradicts fixed centre. They
have the same order: two must share the
maximal z order to cancel and the w sum
tends to zero and is constant, so a lone
slower z pole would give an unmatched
leading reciprocal term. Thus their
leading coefficients satisfy
sum_i m_i*c_i = sum_i m_i/c_i =0.
With c_1=1, eliminating c_3 gives
m_1*m_2*c_2^2+(m_1^2+m_2^2-m_3^2)*c_2+m_1*m_2=0.
Real roots give the same noncancellation
in the w row as the distinct-radius proof.
Nonreal roots have modulus one and so does
c_3 from the first sum.

In the latter case at B both the leading z
and w corrections must vanish, giving
sum_i +/-m_i*c_i^(-1/2)=0 and
sum_i +/-m_i*c_i^(-3/2)=0 (signs are from the
same roots but we do not need to use their
agreement). Any three labeled noncollinear
vectors with given lengths and zero sum
are fixed up to common rotation or
reflection (their pair angles follow from
the cosine law). Relative to the force
triangle sum m_i*c_i=0, squaring the z
relation's vector-by-vector congruence
forces c_i^3 constant (the reflection
option forces all c_i equal); the w relation
forces c_i^5 constant (again the other
option forces all equal). Hence all c_i
equal, impossible.

## All radii equal, three poles, centre not assumed fixed

The three poles again have the same column
since otherwise the two fixed B,C rows make
the centre bounded and an isolated opposite
pole cannot cancel. The centre is bounded.
If c_w tends to zero, inertia makes its
physical norm zero identically, covered
above. Otherwise inertia expresses c_z as a
constant divided by c_w. If the three z pole
orders differ, there is an isolated slower
one (the two fastest cancel in the z centre),
which contributes an unmatched leading
reciprocal in c_w. The fixed w row forces
decay at order at least the slower pole
order times 3/2, contradiction. Thus all
three orders agree. The leading reciprocal
sum in c_w must vanish, giving the same
two sums on c_i. Then c_w deviates from its
limit at order at least s^(3/2), by the
fixed w rows, so c_z does too by inertia.
The z coefficient at order s^(1/2) must
vanish. The unit-circle triangle reasoning
forces c_i^3 constant and equal satellite
masses (three distinct cube roots closing
with positive masses). The real sign
relation canceling its z terms is unique
up to whole sign because the three
noncollinear direction vectors have
one-dimensional real kernel. Its w sum
is nonzero (each c_i^(-3/2) is plus or
minus a common fixed value, and equal
masses give three such summands).
At B and C the same sign pattern up to
whole sign must be used. Their w leading
coefficients therefore differ by the
square-root site factor
(w_A-w_j)^(-1/2) up to sign, and cannot
agree since w_B!=w_C. Contradiction.

Remaining: the two-equal case with beta=0
above, and one- or two-pole branches with
all radii equal and r^3=M (centre not
fixed by A). The pole estimates do not
rule out those real/complex couplings.

## Noncollinear two-equal beta-zero case

In the two-equal case with alpha!=0, beta=0, if A,B,C
are noncollinear then both fixed nonpivot radii equal r.
Indeed beta=0 means
m_B*(r^(-3)-R_B^(-3))*q_B +
m_C*(r^(-3)-R_C^(-3))*q_C=0,
so independence of q_B,q_C gives both equalities.
If z_3 had a pole the centre would have a pole in z
only, since z_3=alpha*c_z and the centred inertia
product is constant. Its force at B,C is regular.
Any of satellites 1,2 that is unbounded also has
regular forces there. To balance the divergent centre,
both bounded satellites would have to collide at
both B and C (a single finite zero diverges in both
columns). But a satellite on the same radius r as
B,C at a finite place must agree in both columns
with either fixed point it has zero distance to,
since its nonzero coordinate product agrees with
that point's. It cannot equal both. Exclude a w
pole by symmetry. Thus satellite 3 is fixed, and
the four-fixed-framework theorem applies. Only the
collinear beta-zero case remains in this regime.

## Complete the remaining pivot branches

**A lone satellite pole is impossible for any radii.**
Its bounded centre column forces both finite satellites
to provide zero interactions at both B and C, as in the
first subsection (one zero interaction at a finite row
cannot diverge in just one column). Their limiting
positions are crossed pairs (z_B,w_C) or (z_C,w_B).
Their respective fixed squared radii are positive
real, so the products z_B*w_C or z_C*w_B show that
the physical nonzero B,C point vectors lie on the
same ray from A. Rotate this ray to the positive
real axis. All four finite bodies other than A
have strictly positive w limits, while the lone
unbounded satellite has w->0 if its z diverges.
The limit c_w is then nonzero and the centre z
has a pole, contradicting constant c_z*c_w.
The opposite column is symmetric.

**Two equal radii with beta=0.** If alpha!=0 and
satellite 3 has a pole, its relation z_3=alpha*c_z
gives a centre pole in the same column. B,C fixed
rows can supply it only if both other satellites
are finite (with at most one such finite body
its zero force would diverge in the other column
too). This is the excluded lone pole. Thus 3 is
fixed, and four fixed bodies are impossible.

**All radii equal r with r^3=M, two poles.** The
poles cannot be in opposite columns by constant
centred inertia. Take them both in z. At each
fixed nonpivot row a sole bounded satellite's
zero could not supply a one-column centre pole.
Thus c_z,c_w are bounded, and the bounded
satellite T cannot have zero distance to B or C
(the two polar forces are regular there).
The physical finite bodies B,C,T have nonzero
w limits, since their radii about A are nonzero.
Consequently all forces on them from the two
polar satellites tend to zero (their metrics have
poles and numerator growth is no larger than the
corresponding coordinate growth). Take the limit
and sum the three w force equations for B,C,T
with their masses. Their mutual forces cancel,
and the remaining force comes from pivot A:
if S is the mass sum of B,C,T, this gives

   M_A * sum_{j=B,C,T} m_j*w_j/R_j^3
      = (1-S/M) * sum_{j=B,C,T} m_j*w_j.

Here c_w at the place is exactly sum m_j*w_j/M
because both polar satellites' w tend to zero.
But the force at A requires
sum_{j=B,C} m_j*w_j/R_j^3 =
sum_{j=B,C} m_j*w_j/M: all satellite terms
have centre-corrected scalar r^(-3)-1/M=0.
The same equality holds with T added, since
R_T=r. Substitute to get
(M-S-M_A)*sum_{j=B,C,T} m_j*w_j=0.
The two polar masses are positive, so c_w=0
at the place. Since c_z is bounded, the
constant c_z*c_w is zero. On the physical
arc it is a square norm, so the centre is
fixed at A. This is the already excluded
fixed-centre common-radius case.

Thus all pivot types 63 are excluded, without requiring
common radius for B,C or a centered co-circular
classification.
