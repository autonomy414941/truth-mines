# Exclude nine-edge type 700 (fixed pentagon with an attached leaf)

Author proof, not independently reviewed. Choose hubs A=0, B=2 with varying distance d, common satellite
S=3, and fixed three-link path A–P–Q–B (P=4,Q=1).
The leaf R=5 is attached to A. The cycle is 0–3–2–1–4–0
and the six fixed edges are 03,04,05,12,14,23. Below AP=a, BQ=b, PQ=ell,
and AR is fixed positive.

Take a place of d=0 and use A=(0,0), B=(d,d) in z,w.
The common fixed-radius S is O(1/d). Forces below are
centre-corrected by using r^(-3)-1/M. The hub interaction
has order d^(-2) in each column with opposite signs at
the two hubs.

## The two path members are O(1/d)

Suppose P has z growth above 1/d; its w=o(d) by AP.
Q cannot grow above 1/d in the opposite column: BQ
fixed would make its z small, and the fixed PQ
metric would then diverge. If Q grows above 1/d
in z as well, w_Q=d+o(d), and the fixed PQ
metric forces Q's z to have the same leading
pole as P (their z difference is O(1/d)).
If Q does not grow above 1/d, its columns
cannot affect P's pole. Thus P,Q make a
noncancelling leading z centre contribution
unless R also poles in z.

R cannot grow above 1/d in w. If it did,
the centre product would contain the product
of the large P/Q z order and the R w order.
Its coefficient is nonzero by the same leading
P/Q sign, while uncentred inertia about A has
at most the Q z order minus v(d): the only
nonfixed A radius is Q's, since AR,AP and AS
are fixed, and BQ fixed gives
r_AQ^2=b^2+d*(z_Q+w_Q)-d^2. Contradiction.

At B in w, the P metric diverges, the Q fixed
radius force is O(1/d) (also when Q has high
z), and S is O(1/d). The mutual hub term thus
requires an R-B zero, since w_R=O(1/d). Its fixed
A radius then forces one pole of exactly order
1/d (use the two-circle projection with limiting
B radius zero), so in particular all R forces
at A are O(1/d). The A w row therefore requires
an A-Q zero to supply the d^(-2) term. Q's fixed
B radius then forces one pole of exact order
1/d; it must be in z by fixed PQ to P. Its z
coefficient is -b^2/d. Let k_Q be its A distance
zero order in powers of d. The Q w force at A
has growth k_Q-1 because its z is of order 1/d,
so k_Q=3. In the A z equation the Q force has
growth 1+3*k_Q=10; all terms other than P are
at most order two. Thus P must have pole order
10 (its fixed-radius centre-corrected scalar
cannot vanish here). But w_Q then has order 7,
and w_P has order 10, so fixed PQ has a
squared metric pole of order three. Contradiction.
Exchange columns for a high w of P.

If Q grows above 1/d in z with P bounded by
O(1/d), the same inertia product estimate excludes
R with w above 1/d (the sole high z coefficient
is Q's). Because Q is attached to B, w_Q~d and
its A metric diverges; consequently its A w force
is regular. No A force can now supply the mutual
hub order d^(-2) in w: P,S,R are attached with
weak forces at most O(1/d). Contradiction.
Thus P,Q are both O(1/d).

## R is the sole high mover and both opposite radii vanish

If R also were O(1/d), the A equation would
force the sole unanchored Q interaction to
match both leading d^(-2) terms. As in the
5948 proof, its two coordinates would then
be O(d) with matching ratio, contradicting the
fixed BQ radius. Hence R has a pole stronger
than 1/d in one column and is small in the
other. In the weak column at either hub the
R force is regular or at most O(1/d): at A
its radius is fixed and at B its squared
distance diverges. Thus in that weak column
both opposite-hub radii AQ and BP must vanish
to match the two mutual hub terms.

As above, Q and P each have a full 1/d pole,
in the same column by fixed PQ. Exchange
columns so these poles are in z. Write u=r_BP^2,
v=r_AQ^2, U=a^2,V=b^2. The exact two-circle
coordinates give

    z_P=(U-u)/d+O(d), w_P=d*U/(U-u)+O(d^3),
    z_Q=(v-V)/d+O(d), w_Q=d*v/(v-V)+O(d^3).

Thus ell^2=U+V in the limit.

If R also poles in z, the w forces at the
opposite-hub zeros have order k-1 for
their respective signed distance zero order k,
so each k=3. Consequently u,v=O(d^6).
At u=v=0 the exact branches are
P=(U/d,d), Q=(d-V/d,0). The above
circle relations, or substitution into their
quadratic projection, show changes of
O((u+v)/d) in z and O(d*(u+v)) in w.
It follows that PQ squared is
U+V-d^2+O(d^6), contradicting its
fixed value U+V.

If R poles in w, the weak z force at the
opposite-hub zeros has order 1+3k
so k=1/3. Here the principal z
coefficients Q at A and P at B are
respectively -V/d and U/d. The opposing
hub force coefficients give
r_AQ^3~(m_Q*V/M_B)*d and
r_BP^3~(m_P*U/M_A)*d, both positive-real
leading coefficients relative to d.
Expanding the exact fixed PQ metric from
the displayed coordinates yields

    PQ^2 = U+V + (V/U)*u + (U/V)*v
                 + O(u^2,v^2,d^2).

Both u,v have order d^(2/3), and their
leading cubes relative to d^2 are strictly
positive real. They cannot cancel with
the two strictly positive linear weights:
that would make their leading ratio
negative real. Contradiction.

All cases at a zero of the varying d have
been excluded. Thus type 700 is impossible.
