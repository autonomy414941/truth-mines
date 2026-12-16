# Harmonic arc: from forty energy coincidences to twelve candidates

This develops the v4 candidate rather than independently verifying all
its prior reductions. The necessary finite candidate set for normalized
0<s<1 drops from 40 to 12. For s>1 include the reciprocals. The
remaining list consists of the four P11 and eight C1 roots from the
exact algebraic-cert logs. It is still a necessary-list result, not a
claim of any actual six-body infinite fibre. Every rational s (and
algebraic degree <=3) remains covered under the same arithmetic and
small-light hypotheses. Here h denotes either of the two larger masses,
1 or b=s^2, and the smaller fixed mass is c=s^2/(1+s)^2. Put
S equal to the sum of the three light masses.

## 1. A new primary torque exclusion for two distinct attached middles

At a good pole take two z-extremes Z and two w-extremes W at
the common depth -g in their respective columns. Suppose K and L
are *distinct*, singly attached to Z and W respectively. Write
alpha=ord(z_K), beta=ord(w_L), where -g<alpha,beta<g, while
ord(w_K),ord(z_L)>=g. All intra-side distances are finite. Within
this case the K-L distance cannot be finite, as already shown by
the leading middle bond equations. Its squared distance therefore
has order alpha+beta<0.

In the w-equation of K the contribution of L has order
-(3 alpha+beta)/2. The contributions of the W-extremes have order
(g-3 alpha)/2, strictly later because beta>-g. The contributions
of Z and the left-hand term have order at least g. Thus
3 alpha+beta<=-2g. In the z-equation of L the symmetric
comparison gives alpha+3 beta<=-2g.

Both inequalities are strict. For example if alpha+3 beta=-2g,
sum the mass-weighted torque over W union {L}; its internal
terms cancel exactly. The four types of outgoing torque terms
W-Z, W-K, L-Z, L-K have respective orders

    g,   (g-alpha)/2,   (g-beta)/2,   -(alpha+beta)/2.

Their numerators have a unique lowest determinant product, so
these are actual orders with nonzero leading coefficients. The
last term has order g+beta, strictly smaller than the other
three: beta<0, (g-alpha)/2=3(g+beta)/2, and
(g-beta)/2-(g+beta)=(g+alpha)/2>0. Hence the single L-K term
could not cancel, contrary to exact torque vanishing. The other
equality is excluded by swapping columns.

Consequently in this pattern both previously partial triples
actually have both requisite leading force rows. In the attached
tails' opposite columns all external contributions are after g.
In the extremes' shallow columns, the other middle contributes
at order (3g-beta)/2 or (3g-alpha)/2, strictly after g; their
remaining exterior terms and shallow/deep inter-side forces are
later as in the original extraction (in the deep column the
other middle order gives (g-3 beta)/2>-g or its counterpart).
Thus both are honest normalized triples. No equality of masses
or restriction on real light scales was used.

## 2. The support filters the seven sums to just S40 and S44

As in rational-harmonic-completion.md, the fixed pair (1,c) must
provide the high magnitude c^(2/3) if the limit is a small-block
sum. The other pair's modulus is strictly smaller, and no real
low (1,c) term can reach L even with the largest second term.
The only genuinely four-body alternatives not described by such
sums are P11 and C1, as before.

A high (1,c) magnitude from an honest four with nonbinary finite
heavy separation and opposite escaping lights has zero
complementary limiting energy: this is S40. The (3,3) pattern
of honest triples cannot attain the high term. For (3,2;1), the
high term from the size-two extreme set requires the fixed
tail c. If it is singly attached there, the other side has one
fixed mass and gives zero limit. If it is attached to both,
each block has one fixed extreme h and the same fixed tail c.
Its only limit is a cube-root phase times h c^(2/3), from the
tail-heavy signed distance cube c. This gives only S44:
because b<1 the two magnitudes are different, their imaginary
parts cannot cancel unless both phases are real, and the only
real cube root of unity is +1.

For (2,2;2) a high term arises only through a c-tail on a
size-two extreme set containing 1, or a finite middle bond
between 1 and c with signed distance cube c.

* If c is a tail, it can meet the other fixed label b only
  through the same c being attached to the opposite extreme
  set containing b, or through an attached-c / unattached-b
  middle bond. In each case the other surviving term is a
  cube-root phase times b c^(2/3). Without such a placement
  there is no other limiting term. If the remaining middle
  is light and attached on the opposite side rather than
  sharing a bond, the two singles are honest by section 1.
* If 1,c are both middles, the high finite bond needs either
  both unattached or c singly/doubly attached and 1 unattached.
  Two attached middles cannot have a finite bond. If just one
  attaches, the bond cube is the attached mass, so attachment
  of 1 cannot give the high case. The only way the pair b,c
  can occur is the attached-c extreme set with fixed extreme
  b, giving the same cube-root phase times b c^(2/3).

Thus S40 and S44 are the only high real sum outcomes. The old
S41,S42,S43,S45,S46 roots are not required. Filtering the
existing, pairwise disjoint exact-energy-crossings.log leaves
20 roots: S40 four, S44 four, P11 four and C1 eight.

## 3. Physical first-order lower bound

At any remaining S40 or S44 coincidence, the source physical
U_* is respectively c^(2/3) or (1+b)c^(2/3). All of their
isolating intervals are in 1/5<s<27/50, so

    c<(27/77)^2 < 1/8,   b<(27/50)^2,
    U_*<(1+(27/50)^2)/4 < (3/5)^2,
    b^(2/3)<1/2.

On a convergent real physical sequence denote the limiting
three-heavy configuration by q^*, as before. No light can
approach a fixed heavy. To prove this, take the cluster of
lights tending to that heavy and project relative to its
*actual* position along the largest cluster displacement.
Within half to all of this shrinking radius R_C choose a
positive projection gap. In the mass-weighted force sum of
the group above the gap, internal terms cancel, while forces
from other members of the same cluster are nonnegative in
projection. The heavy contributes at least m_H/(2R_C^2)
per grouped mass. Forces from all other limiting clusters
are bounded, and the left side remains bounded. This is
impossible. Thus every heavy-light force is O(S) in aggregate.

The heavy critical point of F_3=U_3+I_3/2 is nondegenerate
modulo rotation, for all positive masses. Here is a direct
check. At an equilateral configuration, on the weighted
centred subspace F_3 is the sum over pairs of m_i m_j times
the functions d -> d^(-1/2)+d/(2M) of squared distance d.
Each derivative vanishes at d=M^(2/3), each second
derivative is positive, and infinitesimal rigidity of a
nondegenerate triangle leaves exactly rotation in the kernel.
For collinear configurations the horizontal Hessian is I+2L
and vertical I-L in the mass metric, with L the positive
weighted force Laplacian. It has eigenvalue 1 on the centred
position vector. If its other centred eigenvalue equalled 1,
it would be identity on the centred subspace, forcing all
three distances cubed to equal M, impossible on a line.
The one vertical kernel is exactly rotation.

Rotate the heavy triples locally onto a transverse slice.
Their gradients in F_3 are O(S) by the summed heavy-light
force bound. The local inverse theorem and the centre
translation (the heavy weighted barycentre shift is O(S))
give O(S) displacement from q^*. Hence
F_3(q^H)-F_3(q^*)=O(S^2). Inserting the lights with their actual
positions q_j at the real six-body critical point gives

    (3/2)(U-U_*) = O(S^2)
      + sum_light m_j [sum_heavy m_i/r_ij + |q_j|^2/2]
      + sum_light pairs m_i m_j/r_ij.

The last sum is nonnegative. Also the absolute heavy position
of mass 1 has modulus less than 3/5 eventually, since its
squared norm at the limit is at most I_3=U_*. For r=|q_j|,
the bracket is at least 1/(r+3/5)+r^2/2, which is >=3/4:
split r into [0,1/2], [1/2,1], [1,3/2], [3/2,infinity).
On the second interval the two summands are at least 5/8
and 1/8; the other intervals give still larger bounds.
Thus liminf (U-U_*)/S >=1/2 on every such physical sequence.
On the signed block Puiseux arc after good-pole extraction
one may impose (U-U_*)/S >= tau for any fixed rational tau
strictly between b^(2/3) and 1/2: all sufficiently late
physical points used for extraction satisfy it. The same
constant U is used in the physical and signed parts. Choosing
this constraint does not impose positivity on a signed block
separately.

## 4. Signed linear upper bounds for S40 and S44

We show Re(U-U_*) <= b^(2/3) S + o(S) on every relevant signed
block arc. Comparison with section 3 rules out both equalities.

**Elementary blocks.** A two-extreme partial block with fixed
extreme h, light extreme u and fixed tail c has
Q^2 = (h+u)(h+u theta^2)/(h u), so Q^-3=O(u^(3/2)),
D^3=c+O(u^(3/2)), and U=(h+u theta^2)D^2.
The constant is h c^(2/3) up to phase and the correction per
light mass has modulus at most c^(2/3)+o(1). If both extremes
are light and the tail is fixed c or b, use
|(h+u theta^2)| >= (h+u)/2 for positive extreme masses
h,u. This makes |Q| bounded below independently of their
ratio and yields |D|^2 <= (tail mass)^(2/3)+o(1).
Thus their total slope is bounded by that fixed-tail constant.
A finite middle bond with a fixed attached c and a light
other label gives *exactly* c^(2/3) times that light mass up
to phase, and if the other label is fixed it contributes an
exact constant. A binary with fixed b and a light has slope
at most b^(2/3). All-light binaries/triples are o(S).

An honest triple with only fixed b gives limiting absolute
energy divided by its light mass sum at most b^(2/3).
For a noncollinear triple this is immediate from the signed
equal-cube formula. For a scalar signed triple the uniform
projection-gap position bound holds. Translate b to the
origin, which changes the linear force left-hand side by
O(S). Group the lights with equal limiting scalar position.
At a nonzero limiting light position q, the exact summed
forces, after division by the positive group mass, give
q^3=b sigma with sigma a limit of a positive-mass weighted
average of real signs. Indeed all inter-group light forces
vanish and rho_ij is a signed scalar difference. Hence
|q|^2<=b^(2/3); the zero limiting position gives no leading
inertia. Weighted inertia U=I then gives the asserted slope.
This argument does not need comparison of light ratios.

**Honest four with high (1,c) limit.** This is the low-light
finite nonbinary same-heavy double pole branch of v4; the
other possible high source is elementary, and the bounded
corner is C1. Label H=1 at the origin, Q=c with (Z,W) units,
and its two lights masses u,v, where label 3 has z pole and
label 4 w pole. Then w3->W, z4->Z, and their stress multipliers
have the same nonzero residue as alpha_H. The affine stress
gives u z3->Z and v w4->W, because c alpha_Q/alpha_H has
residue -1. Consequently the orders of the reciprocals
cubed on H3,H4,34 are equal to those of u^(3/2),v^(3/2),
(uv)^(3/2), respectively. Use exact Dziobek to write

    alpha_H^2 =
      (r_H3^(-3)-M^-1)(r_H4^(-3)-M^-1)/(r_34^(-3)-M^-1)
       = -M^-1 + o(u+v).

The products alpha_H alpha_3 and alpha_H alpha_4 are also
-M^-1+o(u+v). From the exact stress centre,
c alpha_Q=-alpha_H-u alpha_3-v alpha_4. It follows that
r_HQ^(-3)=1/c+o(u+v). The fixed pair potential thus has no
linear correction. The Q-to-light cubes tend to c by the
same product residues; the remaining pole potentials are
o(u+v). The slope bound is c^(2/3)(u+v)+o(S); the opposite
one-fixed binary adds at most b^(2/3) times its own light.
This covers the honest high source of S40.

**Partial four with fixed shared tail c.** This is needed
only for S44. Keep the v4 notation H of mass h, tail K of
fixed mass c, lights B,C of masses u,v. Translate y_K=0
and use x_H=1, x_K=0. The audited order cases give
x_B~ -h/u, x_C of order 2 ord v, y_H a unit and y_C a pole.
They also give ord(y_H-y_B)<ord u, hence r_HB is a pole.
We only use the available complete x rows and *differences*
of y rows from the extreme bodies.

First ord(y_H-y_B)<=0. Otherwise y_B leads with the same
unit as y_H, so BK is a pole. BC and HC are poles because
y_C diverges and x_B diverges while x_H is a unit. In the
H-B y difference the HK term c y_H/r_HK^3 is the sole
nonzero order-zero term (the v4 safe case has c/r_HK^3->1);
every other term is later. This contradicts a vanishing y
difference. It follows r_HB^-3=o(u) in the H x-row after
multiplication by u(1-x_B), which is bounded.

Next ord(y_B-y_C)<=0. Otherwise B,C have a common divergent
y-value, so HB and BK are poles. In the B x-row the only
term that can balance x_B is the C interaction, so
r_BC^3~v. In the C x-row its B term then has leading order
-ord v because u(x_C-x_B)->h. The H term tends to zero
because HC is a pole. The K term has order
-ord v-(3/2)ord y_C>-ord v, using x_C of order 2 ord v.
The left term is later as well. Unique earliest term is
impossible. Thus BC is a pole.

If y_B has nonpositive order, BK is a pole. Otherwise
the B x-row (HB and BC poles) forces r_BK^3->c.
For CK use the C-H y difference. Both HC and BC terms
are later than the pole y_C: for the BC factor
(y_C-y_B)/r_BC^3 the order is (3 ord u-ord(y_C-y_B))/2>0,
and the similar HB difference contribution is also later.
The HK term is a unit. Thus the tail term alone balances
y_C, forcing r_CK^3->c. Finally HC is a pole, so its
H-row x term is o(v); the HB term is o(u) as above.
The H x-row therefore gives r_HK^-3=1/c+o(u+v), and
h c/r_HK has no linear correction. Every nonpole light
potential has first-order modulus bounded by c^(2/3)
times its light mass. All remaining pole terms are o(S).
The acceptable linear upper bound follows.

To combine the estimates, (i) with high S40 from two
distinct singly attached middles the two honest triples of
section 1 apply; a scalar or noncollinear honest triple
with fixed pair only approaches a binary or zero, so cannot
give that high term; (ii) the remaining elementary S40
patterns have either an honest one-fixed opposite triple,
a one-fixed binary, a fixed-tail block with all-light
extremes, or a finite bond involving the already attached
fixed c and an otherwise unattached light; (iii) in S44
the two nonzero contributions share fixed c as tail or
as a finite middle-bond endpoint, and the only four
partial case is the fixed shared tail treated above.
No light is counted twice in these estimates: a light in
a finite middle bond with fixed attached c is unattached,
whereas if a remaining light is attached it cannot share
the middle bond; single and double shared-tail cases have
the *fixed* c in common. In the two-extreme shared-c case
the other middle cannot attach to either occupied side.
Every remaining light enters at most its own mass in the
above slope bounds. Summing gives the claimed upper
bound, contradictory to the physical first-order lower bound.

## Remaining obstacles

The exact algebraic logs distinguish the 12 surviving
necessary energy coincidences without ambiguity: one P11
and two C1 intervals for each of the four physical
three-body energy branches (Lagrange and three Euler orders).
They are not rational, all lie in (1/5,27/50), and are
genuine limiting-energy equalities. The P11 large-light
partial side and C1 bounded two-heavy corner are not
settled by the first-order estimates here. In particular
no claim is made that those poles are realized.
