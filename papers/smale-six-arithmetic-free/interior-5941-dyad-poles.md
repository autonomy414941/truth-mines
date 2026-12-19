# Eight-edge type 5941: necessary mass/length conditions

Author pole analysis; not an exclusion of the remaining
exceptional set. For fixed triangle-free graph 5941 the fixed
bar of length D>0 joins A and B; dyad j has a fixed path
A-P_j-Q_j-B of lengths a_j,l_j,b_j>0. Put A=(0,0), B=(D,D)
in z,w coordinates. Write p_j,q_j for the dyad masses,
S_j=p_j+q_j, and M for the whole mass. Each moving body is
attached to one fixed point, hence at a pole it has exactly
one unbounded column and its other column tends to the
coordinate of its own attachment.

A varying physical curve has some coordinate pole on its
complete normalization. Two pole bodies in the same dyad
must use the same column, because otherwise their fixed
mutual metric would diverge. If both are unbounded, their
bounded-column limits differ by D, so their unbounded
coordinate difference is bounded; their polar parts agree.
In that case call the dyad double; with only one pole body
call it single.

## Opposite columns and the combinations of dyads

The two dyads cannot have poles in opposite columns.
Each dyad's pole coefficient in its mass-weighted centre
sum is nonzero: in a double dyad its two masses multiply
the same nonzero principal coefficient. Thus the product
of the total centre columns has order of growth equal to
the sum of the two positive pole orders. But each individual
inertia term m_i*z_i*w_i has at most the larger individual
order (the other column remains bounded). The identity
I=sum_i m_i*z_i*w_i - M*c_z*c_w = constant contradicts
the leading centre product.

We may therefore assume all poles are in z and the w
centre is bounded. If a dyad is single, its bounded member
has zero distance to the other member's attachment:
their bounded column difference is O(1/z_pole) by the
fixed dyad bar, so that column tends to the pole body's
attachment; the bounded member has finite z. At that hub
this zero-edge force diverges even in w, since both
coordinate differences are bounded and their product is
the vanishing squared metric. A double dyad cannot
supply a balancing w singularity (its nonattached metrics
diverge). A single dyad with its pole at the other hub
also cannot (its bounded companion has a fixed radius to
this hub, and its pole point has a divergent distance to
it). If the other dyad is entirely finite and could balance
the first hub, use the opposite hub: the pole body force
is regular there, its own bounded companion is attached
there, and at most one finite interaction from the
other dyad can be singular. It is either regular in both
columns or singular in both, whereas the centre has a
pole in z only. Thus single poles occur in pairs, both
attached to the same hub.

## Paired singles at A

At B all forces are regular, so the centre has no z pole:
with Z_j=z(P_j), one has p_1 Z_1+p_2 Z_2=O(1). Each
bounded Q_j satisfies, as Z_j tends to infinity,

    z(Q_j)=alpha_j+O(1/Z_j),   alpha_j=D-b_j^2/D,
    w(Q_j)=beta_j/Z_j+O(1/Z_j^2), beta_j=a_j^2-l_j^2.

The expansions follow from the exact mixed bar
(1-z(Q_j)/Z_j)*(a_j^2-Z_j*w(Q_j))=l_j^2
and the B radius. At 1/Z_j=0 the two scalar equations
for z(Q_j) and Z_j*w(Q_j) have invertible Jacobian
(diagonal pivots -D and -1). Thus they are convergent
integer Laurent expansions in 1/Z_j before adjoining
distance roots.

If an alpha or beta vanishes this is already a special
length relation. Otherwise the Q_j–A signed distance
has leading coefficient a nonzero square root of
alpha_j*beta_j/Z_j. Substitute
Z_2=-(p_1/p_2)Z_1+O(1). The Q forces at A in z have
a leading term of order 3/2 in Z_1 and then remainder
O(Z_1^(1/2)) (no term of order one). The P forces
have order one. Therefore, after the leading singular
Q terms cancel, the P force coefficient at order one
must separately cancel:
p_1(1/a_1^3-1/M) Z_1+p_2(1/a_2^3-1/M) Z_2 has
zero order-one coefficient. Hence a_1=a_2. The
opposite-hub case similarly forces b_1=b_2 unless
a corresponding length relation is degenerate.

## Double and finite

Suppose dyad 1 is double and dyad 2 entirely finite.
The only possible singular bounded force at either hub
would be a single nonattached member of dyad 2. Its
w singularity has nothing to cancel it, so neither of
those nonattached distances vanishes. The centre has a
z pole, whereas all interactions at a bounded member of
dyad 2 are regular except possibly with the unbounded
dyad. Each bounded member must therefore have its w
limit agree with an unbounded member. It cannot agree
with its own attachment (positive radius to that fixed
site). Thus w(P_2)->D and w(Q_2)->0. Using fixed
radii, z(P_2)->a_2^2/D and z(Q_2)->D-b_2^2/D.
Their fixed squared metric requires
l_2^2=a_2^2+b_2^2-D^2. Also the two hub force
coefficients at the pole give
p_1/a_1^3=q_1/b_1^3=S_1/M. The same with dyads
exchanged holds if dyad 2 is the double one.

## Two doubles

Divide by a pole scale of maximal order. The z
coefficients of the two dyads are c_1,c_2, with one
possibly zero if its order is lower, but not both.
The two hub equations and inertia give the homogeneous
linear equations with rows

    (p_j/a_j^3 - S_j/M)_j,
    (q_j/b_j^3 - S_j/M)_j,
    (q_j - (M_B+q_1+q_2)*S_j/M)_j.

For the force rows each nonattached radius diverges:
the pole coordinate grows but the other factor tends
to +/-D. For the inertia row all Q w coordinates
tend to D, all P w coordinates to zero, and the w
centre tends to D*(M_B+q_1+q_2)/M. Thus the real
3x2 matrix must have rank at most one.

These are explicit necessary alternatives, not sufficient
conditions for a physical flex. Coincident radii in
the single cases, rank-one mass/length loci in the
double case and the double–finite right angle law
still need exclusion. In particular one cannot
treat the two dyads as independent algebraic curves
when further physical force equations couple them.
