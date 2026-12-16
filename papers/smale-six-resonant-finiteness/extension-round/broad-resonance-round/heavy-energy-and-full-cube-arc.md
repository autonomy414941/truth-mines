# A heavy-mass energy criterion beyond the resonant quarter neighbourhood

This is an extension of the v4 proof candidate, conditional on its
full-depth, block-extraction and Puiseux/order arguments. It replaces
the special numerical energy gap at (1,1,1/4) by a strict test on
three masses. No priority claim, Lean proof or all-positive-mass
statement is made.

Let (a,b,c) be positive algebraic fixed masses with c<min(a,b).
At an appropriate finite place suppose they and their nonempty
subset sums are units, and the three light masses have orders a
common positive multiple of (1,6,35). Both rational and algebraic
light masses are allowed; the place can be in a number field
containing them. Define

    L = (ab+ac+bc)/(a+b+c)^(1/3),
    B_h = hc/(h+c)^(1/3),
    P_h = h c^(2/3)/(1-(c/h)^2)^(1/3),     h=a or b,
    K = (1+3 sqrt(3))^(2/3),
    S = (a+b)c^(2/3).

Assume L > max(S, K B_a, K B_b, P_a, P_b).
Then the proof candidate gives finiteness of the normalized physical
planar six-body fibre whenever the three lights are sufficiently
small in the real ordering; their real ratios are unrestricted.
The smallness threshold can depend on the fixed triple. The
conclusion is also uniform over compact sets of triples on which
the displayed strict inequalities and c<min(a,b) hold, since any
sequence of putative escapes admits a convergent subsequence of
fixed masses with a limiting triple still satisfying the same
strict conditions. Such a limit needs not keep an arithmetic
condition: the good-pole reduction applies at each individual
mass vector before the semialgebraic transfer.

## Derivation of the gap test

With the known full-depth certificate and joint centring cap, every
bad original curve place contains the fixed triangle, exactly as
for the quarter case. Choose a pole of the distance between labels
a,b; they cannot occur together in a finite-distance block. The
physical component's constant energy, after the first extraction,
has lower real limit at least L by Jensen. It is uniformly upper
bounded near every fixed positive triple: the mass-centre gap proof
gives R^3<=288 M and U=I<=MR^2 for physical configurations with
lambda=1. No such positivity or upper bound is imposed on an
arbitrary signed block; the opposite block contributes a separately
bounded signed energy.

The signed block calculations now use as heavy residues a,b,c;
they are all positive and compact bounded away from zero locally.
They are not assumed to remain constant along the real Puiseux
arc. The order and coefficient audit from the moving-heavy
extension applies word for word, with the following precise
replacements of its bounds and numerical coefficient uses.

1. For each complete signed collinear block with at most four
   labels, R^3<=8 n^2 M still bounds complex scalar positions,
   independently of light ratios and signed distances. If two
   fixed labels h,c remain separated, the small-distance cluster
   cut proof applies with a fixed cut radius less than a third of
   their limiting separation; summing the forces at each heavy
   cluster cancels all internal pairs and leaves error tending to
   zero from light masses. Subtraction forces the signed heavy
   distance cube to tend to h+c. If their separation tends to
   zero, the inertia tends to zero. If the block has no fixed
   pair its weighted inertia also tends to zero. The zero
   shifted-stress-rank and noncollinear complete-triple bounds
   likewise give at most B_h or vanish, by r_ij^3=M.
   A two-plus-tail energy is bounded by
   (u+v)w^(2/3)+uv/(u+v)^(1/3) with the actual masses;
   a finite middle bond has cube one endpoint mass or their sum.
   In any of these cases a surviving fixed pair (h,c) gives an
   upper bound h c^(2/3), also if the fixed tail is the larger h
   (since c h^(2/3)<=h c^(2/3)). A single fixed mass gives zero
   limit. Each pair of fixed masses occurs in at most one block
   in the (3,3), (2,2;2), or no-three-side-tail pattern, giving S.
2. In an honest four with one fixed mass, scaling all block
   masses by its reciprocal and position/distance by its inverse
   cube root preserves the force normalization. This leaves the
   old one-heavy Puiseux/SMT necessity proof untouched. If its
   limit is nonzero it can only lie on rays of angles pi/3,pi,5pi/3
   in the unequal-light case. The closest such ray to real
   U_0>=L is at distance >=sqrt(3)L/2. The opposite signed binary
   has modulus at most B_h (or zero), strictly below that distance
   since L>K B_h and K>2. The equal-light case yields zero.
3. In an honest four with fixed pair (h,c), its opposite binary
   vanishes. The heavy pole and zero branches still give zero
   (or contradict boundedness), and the binary and 3:2 unbounded
   branch give at most B_h. The low-light nonbinary case gives
   at most h c^(2/3), whereas the bounded nonbinary real-energy
   corner gives R=r^3/(h+c)=1+-3sqrt(3) and
   U0=(hc/(h+c)) r^2, hence at most K B_h.
   The formula for R uses the phase argument and the exact
   stress identities, not a special heavy ratio.
4. In the double-attached partial four, if the shared tail is
   the fixed mass c, the three-extreme side contains one fixed
   h and contributes at most h c^(2/3); the other side gives
   at most h' c^(2/3). This gives S. If the third fixed mass is
   on the opposite extreme side and the tail is light, the
   partial four has two one-heavy/light-tail zero-energy
   alternatives and the opposite contribution is at most B_h.
   If the third fixed mass is on the three-extreme side, its
   heavy positions have limiting x_Q=(c/h)^2 or -h/c after
   setting x_H=1. Because 0<c<h, these are nonzero and distinct
   from 1, so no new order cell is introduced. In the first
   case the relevant two inertia coefficients have positive
   leading values; this is exactly the sign restriction of
   the unchanged partial SMT table. The exact corresponding
   cubes furnished by the sole surviving force in a heavy row
   are c(1-(c/h)^2) or h(1-(h/c)^2). The larger of the resulting
   energy moduli is P_h, as the second is (c/h) P_h. The other
   x limit gives cube h+c and energy B_h. The opposite binary
   with a light tail and just one fixed extreme has zero limit.
   No unused y equation was added.

All these limits contradict the strict comparison with L. The
one-sided critical torque is still an exact earlier contradiction;
the other singly attached branch uses the honest-four estimates.
This is the same block feasibility/curve selection mechanism as
v4, now at an arbitrary triple meeting the stated inequalities.

## Full cube arc

Take a=1, b=s^2, c=s^3/(1+s^2)^2. It suffices to use 0<s<=1;
swapping a,b and dividing masses by s^2 maps s to 1/s.
In particular c<b<=1. Write A=b+(1+b)c, M=1+b+c. The low
bound satisfies S^3=b^3/(1+b). The function
(b+(1+b)c)/(1+b+c)^(1/3) is strictly increasing in c>0,
so L>S. The two inequalities P_1<S,P_b<S follow from

    (1+b)^3(1-c^2)-1
       = 3b+3b^2+b^3-b^3/(1+b)>0,
    (1+b)^3(1-(c/b)^2)-b^3
       = 1+3b+3b^2-b/(1+b)>0.

B_h increases with h, so it suffices to bound B_1. Since
K^3=28+6sqrt(3)<39, it suffices that
A^3(1+c)>39 M c^3. After clearing the positive factor this
is the polynomial

    (1+s^2)^3(1+s+s^2)^3[(1+s^2)^2+s^3]
        -39s^3[(1+s^2)^3+s^3].

Its only negative coefficients are -16 s^3 and -40 s^5.
Together with 11 s^2+49 s^4 they give at least
s^2(9s^2-16s+11)>0 on [0,1], since s^5<=s^4 and the
quadratic has negative discriminant. All the remaining
coefficients are nonnegative, with constant coefficient one.
This proves the energy criterion for all s>0 on the cube
arc, not merely near s=1. The fixed triple is still allowed
only at places where all the required subsets are units.
For every positive rational s all but finitely many rational
primes qualify, and there are density-compatible light orders
at any such prime.

## A broad harmonic arc

Take a=1,b=s^2,c=s^2/(1+s)^2 and 27/50<=s<=1. The same
scaling/swapping proves the result on [27/50,50/27].
Here c<=1/4, c/b<=4/9, and b>=1/4; the two simple bounds
(5/4)^3(1-(1/4)^2)>1 and (5/4)^3(1-(4/9)^2)>1
give P_1,P_b<S. The numerator of L^3-S^3 after removing
the harmless positive denominator is

    s^4(1+s+s^2)^2[-s^4+2s^3+2s^2+2s-1].

The bracket is positive at 1/2 and increasing on [1/2,1].
For L^3>39 B_1^3 the numerator of A^3(1+c)-39 M c^3 is

    s^6(1+s+s^2)^2[16s^4+32s^3+40s^2+24s-31].

This last bracket is increasing on the positive ray and
equals 9116/390625>0 at s=27/50. The companion symbolic
program checks the exact polynomial identities and margins.

Both arcs obey the two resonances and their explicit
projective witnesses from the moving-heavy addendum imply
Tomar's sufficient polynomial vanishes all along them
([§7.3 and §8](https://hexagonmath.org/pdf/2611.00377v1#page=27)).
That does not imply the fibres are infinite, or rule out
overlap with Xia's earlier sequentially separated regimes.
Real light masses here need not be successively separated.
