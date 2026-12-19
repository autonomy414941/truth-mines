# Ordinary triangle with three auxiliary edges

Author argument and modular witness suite; no independent
review or complete divisor exclusion. This is the next
mixed-only detector after the sourced opposite pair.
The ordinary triangle is O,A,B. The three auxiliary
labels are A,B,E, with E sharing A's leading z row,
and all share the same nonzero leading absolute w site.
The earlier nonoverlap case is excluded by label count
and centre. Here write a=m_A, b=m_B, e=m_E, o=m_O,
L=a+e, S=L+b, x=b/S, and normalize the OA, AB, BO
weights to (-theta,1,-(1-theta)) times a common U.

## Detector hypersurface and role distinction

The exclusive triangle force equations and the far-row
moment give
theta^3=o^2*S/b^3 and (1-theta)^3=o^2*S/(a^2*L).
Since the normal is real up to scale, the two ratios
are real at a generic positive mass point (the normal
entry of O is -U and the row formulas express theta
linearly in a normalized real normal). The cube
equations then make both ratios positive. Put
h=(a^2*L)^(1/3)>0. The mass surface and its log normal
on O,A,B,E are

    theta=h/(b+h),      o^2=a^2*L*b^3/(S*(b+h)^3),
    N/U=(-1, 1-theta+a*(x-theta)/(2*L),
           theta-(x-theta)/2, e*(x-theta)/(2*L)).

The last formula also follows by differentiation of
the mass surface. Ratios are over the irreducible
sixfold extension of C(a,b,e) obtained by adjoining h
and o. Indeed h^3=a^2*L is irreducible by the valuation
at L, and o^2 is not a square in the cubic field:
at S=0, h is a unit and the extension is unramified,
b+h is generically nonzero, and the expression has
a simple pole. At positive masses the selected branch
has all four normal components nonzero generically,
and the absolute normal entries have no generically
opposite-equal pair. Nor are there two identically
equal normal-to-mass ratios. One liftable finite-field
witness (below) directly verifies these nonidentities.
Consequently projections to any three active masses
are dominant; the two exterior masses are free.

No different assignment of these four roles has the
same generic positive mass locus. Send e to 0 at
fixed positive a,b. Only the aux-only E can tend
to zero while the other three masses remain
strictly positive: if either far mass tends to
zero then o must vanish too, whereas if only o
tends to zero its positive defining formula is
violated. When e=0 the limiting sourced opposite
pair formula has o strictly smaller than either
far mass, distinguishing the O role. Finally
the logarithmic derivative with respect to e at
zero is (b-a)/(2*a*(a+b)); swapping A and B
changes it to (a-b)/(2*b*(a+b)). Hence the
remaining far roles are distinct at generic
positive a,b. When discussing detector loci, these
calculations concern generic identities, not
individual points in their intersections.

## Strongest partner checks

Using the strongest depth-shape reductions of the prior
audits, this detector's other strongest-pole alternatives
reduce as follows; these arguments do not yet say that
external distances have no weak zeros.

* No source-free ordinary triangle or sourced two-auxiliary
  triangle relation can occur on any triple, by dominance
  of triple projections. A purely auxiliary product
  equality is also impossible: if involving a free label
  that label varies independently, and on the four active
  singleton labels it would make o rational in a,b,e,
  contrary to the degree-six extension. Pure K4 with
  nonzero normal is excluded by the prior demonstrations
  that this very O3+A3 shape is incompatible with generic
  pure K4 mass loci. Zero-normal K4, pure K5/K6, and pure
  split triangles were already excluded (or have the
  wrong support), as in the preceding audits.

* For a single literal ordinary triangle, two auxiliaries
  give an already excluded three-label or product relation.
  Three auxiliaries must be this detector and same roles
  by the preceding uniqueness. Four auxiliaries give an
  opposite-equal pair for a split w class. In one w class
  the origin and two aux-only entries are nonzero. If the
  aux-only positions share a row their N/m ratios agree;
  otherwise their two row totals obey a linear relation
  weighted by their nonzero N/m ratios, varying the
  omitted freely variable far mass. (If an additional
  ordinary far label has zero normal too, the support
  would have size three rather than four.) These
  contradictions are the same as for the pure K4 locus.
  Five auxiliaries with origin require both far entries
  zero to have support four, impossible by the opposite
  inequalities for theta; without origin there is the
  exterior opposite pair. Six auxiliaries split 4+2 or
  3+3: the first has that pair, and in the second a whole
  outside trio has nonzero entries summing to zero, so
  cannot leave only one additional nonzero entry.

* Sourced single literal K4 with A3 and A4 is excluded by
  the finite-field tests below, including the zero-normal
  A3 case. For zero normal when the clique does not
  contain the whole four-label support, its masses are
  free by dominance of the projection to three detector
  coordinates. A4 already has a nonzero aux-only entry.
  A5/A6 require an exterior opposite-equal pair or a
  centre contradiction. Two adjacent auxiliary groups
  and a literal K4 have the same geometric obstructions
  as in the pure K4 audit.

* For two O3 groups, any inactive/source-free triangle
  is impossible. The finite exceptions in the central
  A2/A3 paths are the already excluded three-label
  relations. For A4/A5, the cubic relation that depends
  irreducibly on all six variables cannot contain this
  four-label detector; in the cube-extension formulas
  the positive right sides vary nontrivially in every
  indicated mass (tend to zero with x or v small or
  y,h,e large, as detailed in the K4 audit). At least
  one of the five or six labels is independent here.
  For central A6 apply the dedicated saturated test
  below. The previous longer and disconnected path
  geometry used only label heights and excluded
  three-mass conditions; unlike on the O3+A2 source
  surface, there is no matching opposite-pair exception.

* A split ordinary six-edge group with A2--A5 needs an
  excluded opposite-pair condition or the earlier
  geometric contradictions. At A6, the two literal
  triples each have zero normal sum; four supported
  labels would split 2+2, giving opposite-equal pairs
  which are not identities here. For K4 plus literal
  triangle, an isolated triangle would be source-free;
  the reverse isolated case is excluded by the prior
  common-cell and height analysis. The connected and
  disconnected cases reduce to geometry or three-mass
  source conditions as in the preceding audits. In
  particular there is no matching O3--A4--K4 residue
  condition on a three-label supported subtriple.

Thus, conditional on the earlier depth-shape list and
the exact lifts described next, the only remaining
positive-order strongest pole on this generic surface is
the original O3+A3, with the same four labels and roles.
This reduces the global question to excluding exterior
distance zeros at this specific pole.

## Exact witnesses and forbidden collision factors

The companion verify-interior-three-aux-triangle-partners.py
uses F_1009 and (o,a,b,e,h)=(823,2,3,4,381), with the
normal in that order (-1,292,875,852). The defining
equations have invertible derivatives in h and o at the
sample, so the specialization lifts by Hensel to the
irreducible characteristic-zero parameter field.
Every selected conormal entry, pair sum and difference
of normal-to-mass ratios required above is nonzero
there. Free exterior masses can be specialized
independently.

For K4+A3 the resultant test uses the usual universal
H^9 division with degree at most 42. If the actual
auxiliary-triangle O is the sourced K4 origin, there
is an additional universal factor r-1 in the
normalized chart: when the A and E z rows coincide,
the three O3 weights extended by zero to E satisfy
the cleared force polynomials, and the detector
normal and moment give the same z scale. The
origin force equation is the actual O3 origin
equation with the three far masses; the collapsed
E row is not separately tested by the distinct-row
Vandermonde repair. This is a forbidden repeated
row, not an admissible solution. In the other
origin placements no such factor is needed.
All four origin cases attain full reduced degree
(41 or 42) with coprime resultants. The four
zero-normal conic tests also pass.

For K4+A4 test 48 active-role assignments modulo
interchange of the two singleton far rows. Two
assignments contain the embedding of the O3+A3
detector at t=0: the omitted free K4 vertex
collides in z with the true O, while the aux-only
E still shares its original far row. In these
assignments the moment quadratic has a universal
t factor: at t=0 the barycentre and z moment
are exactly those of the detector, with the
extra K4 origin/far coordinate zero and its normal
zero. Divide out that factor (not the other
moment root); the reduced conic quotient has
joint gcd one with the three force resultants.
This also excludes the other 46 assignments,
where the full quadratic is used.

For O3--A6--O3 use the established one-variable
equations, with E aux-only in the four supported
labels. The two unsupported labels have three
orbits (common+arm, two arms on one triangle,
one arm on each). There are 72 role/orbit tests.
When both arms of the first triangle are
unsupported, their normal entries vanish, so
those two degree sums contain no copy of the
possibly singular normal-scale factor. The
first force equation and two cubics are then
regular at r=1; divide the unnecessary cleared
denominator factors r-1 and (r-1)^3 on those
rows before the gcd. The normalized chart
requires r!=1, so no admissible solution is
lost. Full degree two after this division
(or three without it) and gcd degree zero
give the witness. All tests print their counts
on successful execution.

## Secondary exterior orders: reductions and remaining threshold

Normalize the strongest order to gamma>0 and the internal
triangle depths to gamma in both columns. The four detector
labels have a common nonzero absolute w site at depth
b_0=-2*gamma. E shares A's nonzero z site at gamma, while O
has zero z site. Let alpha_E=v_0(z_E-z_A)>gamma and
delta=v_0(w_E-w_A). Then b_0<delta<gamma (otherwise the
E-A ordinary edge would be stronger); all three w differences
from E to the literal triangle have that same delta.
There are only two exterior labels p,q. Let s>0 be their
maximum exterior ordinary order, with s<gamma. Each exterior
auxiliary order is <=s from its constant A.

First alpha_E<2*gamma. Otherwise the E-A term of the
individual w forces at A and E has order
(3*alpha_E+delta)/2>2*gamma. Other core terms have order at
most 2*gamma (E-to-other-triangle z depth gamma, w depth
delta; A's triangle terms have depths gamma). Thus each of
A,E would need an exterior label with z distance depth
strictly greater than alpha_E to balance that deep force.
To see the strictness, whenever an exterior z site matches
A/E it has absolute z depth gamma, so its absolute w depth
is >b_0 by the exterior auxiliary bound; its w difference
to A or E is then b_0, strictly below delta. An exterior
not matching the A/E z site has z depth at most gamma
and by the exterior order bound cannot compete. At depth
at most alpha_E, a matching label's force order is at
most (3*alpha_E+b_0)/2, strictly too small. The two deeply
matched exterior labels for A and E would have to be
distinct. But two labels with absolute w depths >b_0 are
impossible by w centre, since all four core sites have
the common nonzero W at b_0. Thus alpha_E<2*gamma.

More generally at most one exterior label can have absolute
w depth >b_0. If an exterior label has absolute w depth
<=b_0, its absolute z depth is >=-s-v_0(w)>gamma, by
the auxiliary bound. A maximal exterior pair edge with
z depth <=gamma would require w depth 2*s-minus-that-depth
greater than -gamma>b_0; both endpoints then have absolute
w depth >b_0, since if both shared a nonzero site at b_0
or shallower their z depth would instead be >gamma.
This excludes such a maximal exterior pair edge.

An exterior label p with absolute w depth >b_0 has
w differences to the whole core at b_0. If it has a
nonzero z site matching A,B, or E, a maximal core
edge would need z depth 2*s-b_0>2*gamma. Hence it
can touch only one of these labels (including A/E,
by alpha_E<2*gamma). Its mutual edge to the other
exterior label is lower, since that label has abs w
depth <=b_0 and z depth >gamma. The fixed A would force
a maximal auxiliary; the z-force comparison would then
require w_p/(w_p-w_core)=-2 at the leading scale, which
cannot hold with absolute w deeper than b_0. A shallower
z site for such p also cannot supply a positive core
order at w depth b_0. Thus no matching nonzero core
site can be maximal in this way.

For an exterior label with abs w depth <=b_0, its
z depth >gamma makes the z differences to A,B,E all
of depth gamma. Those three core edges are lower than
its O-edge unless it aligns in w with E at the relative
depth delta from the triangle and has w difference to E
of depth beta>delta; alignments with the literal triangle
at its internal depth gamma or deeper would already
give too strong an O-edge. This only potential exceptional
maximal E-edge would have depths (gamma,beta), where
beta=2*s-gamma<gamma. Its w coarse class misses both the
literal triangle and the origin. The normalized exterior
z-force right sides in that class are lower: the
exterior labels that share E's nonzero absolute w
site at b_0 have z order at least -s-b_0 from their
auxiliary bounds and beta>b_0. Thus the deeper w
subclass balances must hold, with only E's subclass
potentially missing and then inferred by antisymmetry.
An exterior mutual edge at beta would have z depth gamma
and was just excluded. Hence the possible maximal E-edge
would require the second exterior-to-E edge at beta.
Two such edges force the exterior pair to be in a
deeper w subclass (a singleton among the exterior
subclasses would be unbalanced). Their z difference
has depth >gamma, since both their absolute z depths
are >gamma; this creates a stronger exterior pair
edge, contradiction.

Consequently a maximal exterior ordinary edge can only be
p-O, q-O, or p-q, and all selected z depths are >gamma.
This does not assert that a lower E-edge can be dropped
from an individual normalized z force: its w denominator
can amplify it.

If neither exterior auxiliary is maximal, the fixed A
equations require all three of those ordinary edges or
none, and the p-O and q-O weights are opposite to p-q.
For three selected edges of equal ordinary order s, the
ultrametric minimum in each coordinate must occur twice.
As the two depths sum to 2*s on each ordinary edge,
both triples of depths must be constant, say alpha,eta.
The two w-force equations on the exterior labels
have no amplified core term (A,B,E z denominators
have depth gamma<alpha). If eta<=b_0 their right
sides are lower after normalization, since absolute
w depths are at least eta and s+alpha+eta=3*s>0.
If eta>b_0 both exterior absolute w sites have depth
b_0. A stronger right side would be impossible, and
an equal right side requires s+alpha+b_0=0; then
both lower auxiliary orders imply their absolute z
depths are >alpha, contradicting the selected mutual
z depth. Hence the right sides are lower in all cases.
Opposite weights at exterior p then require equal
scaled z differences to O and q, contradicting the
selected O-q depth. Thus an exterior zero would need
at least one maximal exterior auxiliary.

A specific remaining difficulty occurs when an exterior
p is aligned with E in w, at its relative triangle
depth delta, while the selected graph contains only
p-O and p's auxiliary. In a depth-graph treatment
one can have a missing z depth sum at the O-to-origin
depth and missing w sums at b_0 (the origin versus
the common detector w site) and delta (the separate
E and literal-triangle sites). The class of E at
delta can contain p despite its E-edge being below
maximum. Thus dropping E's equation or the amplified
p-E term is not allowed. The minimal two-edge path
with the three defects has z depth alpha=v_0(z_p),
aux w depth b_0, and ordinary w depth delta=b_0+3*s.
This is also compatible with alpha_E=(4*gamma-delta)/3
if E-A balances its own w force, so the internal
E-A ordinary order can equal s. That explains why
the two-missing-vertex argument for a sourced pair
cannot simply be repeated. Other auxiliary-presence
patterns at the weak order are also not yet excluded.

## A coefficient model for the remaining aligned threshold

In the minimal selected pattern consisting only of p--O
and p's auxiliary, suppose the two w defects and the z
defect are all used. A two-edge selected tree then has
its common z vertex and its two w vertices defective.
The primary depth equations force the auxiliary w depth
to be b_0, ordinary w depth delta=b_0+3*s, and common z
depth alpha=2*gamma-s. The lower E-p edge is amplified
only if p shares E's w site at the intermediate depth.
The other exterior label q must have a different
nonzero absolute coarse w site: all five core-and-p
labels have the same nonzero site at b_0, so the
w centre fixes q's coefficient to their negative
mass-weighted sum divided by m_q. In particular
p-q has w depth b_0.

The q auxiliary is lower by hypothesis; hence
v_0(z_q)>alpha, since its absolute w depth is b_0.
The p auxiliary is maximal with v_0(z_p)=alpha,
so the mutual z difference has depth alpha.
Consequently q cannot cause an amplified lower
term in p's w force at alpha. Every other p-to-core
z denominator is shallower than alpha, except
p--O itself. Its fixed gradient and its w-force
right side therefore give
z_p/(z_p-z_O)=-2, or the leading alpha-scale
coefficient z_p=(2/3)*z_O.

At the particularly tight internal balance where
the E--A edge alone supplies E's 2*gamma w-force
right side, its z depth is
alpha_E=(4*gamma-delta)/3=2*gamma-s.
Its ordinary weight then has order exactly s.
To go further one must treat both A--E and O--p
as internal edges of their respective fine z
classes, not remove one of them while keeping the
other. The z-force of E may also contain an
amplified p--E term; summing the suitable w
fine class removes it but leaves the internal
A--E contribution at scale s. No contradiction
from just the two exterior fixed rows is claimed.
One concrete next route is the first core
mass-gradient and force variation about the
detector, summing the A/E and O/p/q classes in
z and using the exact centre equations. The E--A z-force has order s+delta, not s-delta,
because it divides the weight by the w difference.
At the critical s=gamma/4 this force is regular and
does not enter the exclusive internal triangle forces
at relative order gamma-s. The absolute w offset
variation at relative order delta-b_0=3*s does meet
the ordinary potential correction there. These are
the orders used in the next section.
This is a blocker in a concrete surviving
necessary model, not an assertion that every
maximal weak exterior support has this form.

## Exhausting the weak supports and the last order

The earlier local reductions allow only five selected
edges: the exterior ordinary edges a=p--O, b=q--O,
c=p--q, and the auxiliaries j=0--p,k=0--q. Every
selected auxiliary has z depth >gamma as well. Indeed
if its z depth were <=gamma its w depth would be
-s-minus-that-depth >b_0. It could not have a selected
ordinary edge to O at z depth >gamma, and an exterior
mutual edge at z depth >gamma would force the other
label to have the same shallow absolute z depth and
hence also absolute w depth >b_0 (by the auxiliary
bound). That would contradict w centre. But an
auxiliary cannot be selected without an ordinary
edge at its vertex by the fixed A row.

Make the composite depth graph as in the sourced
pair proof. Its z column may miss a balance only at
the full O-to-origin depth. In w, for depths below
or equal to delta, the literal triangle stays one
fine subclass; at delta, E may split from that
subclass; at lower depths E is in it if the coarse
class also meets E. The origin can split from the
common coarse detector site only at b_0 with its
full refined depth. At depths higher than delta,
only one of E and the literal triangle can occur
in the relevant coarse class. In the latter case
its three labels are in one fine subclass until
gamma; a coarse class meeting an exterior label
at gamma or deeper would give a too-strong O-edge
because both share that w site and the exterior
z depth is greater than gamma. This explains the
at-most-three possible exceptional depth vertices:
one in z and the two in w with strictly ordered
primary depths b_0,delta. Every exterior-only
subclass equation retains its actual lower terms
before summing, so lower amplified E terms are
not omitted by this graph construction.

Every simple cycle is impossible by the same
parity and least-free-label argument as before:
every selected exterior label has at most one
selected core neighbor (O), so the projected
third side is still exterior. Therefore the
selected graph is a forest. At most three
exceptional vertices can be leaves; hence it is
one tree. If it has at most two exceptional
vertices it is a path, its normalized coefficients
alternate +/-1, and the exterior A equations
would make a surviving auxiliary half-integral,
impossible. The no-auxiliary case is already
excluded above. Thus all three possible defects
are used, with the two w defects in strictly
increasing order b_0 then delta.

The exact enumeration verify-interior-three-aux-weak-supports.py
lists the necessary trees. It uses all set
partitions of the selected five edge endpoints in
each column, and checks tree connectivity, that
every leaf is exceptional, and that homogeneous
balanced depth rows and the two exterior gradient
rows admit nonzero values on all edges. The last
criterion is an exact rational rank test: over
an infinite field a finite union of coordinate
hyperplanes cannot cover a nullspace unless a
single hyperplane contains it. Primary depth
offsets along the tree follow from ordinary
edge sums 2*s and auxiliary sums -s. When a,b,c
are all present their two triples of primary
depths are each constant by the ultrametric
minimum test. These necessary checks leave 12
trees and only these support types, up to
swapping p,q:

  (I) a,j; or (II) a,b,c,j.

In every survivor the absolute w depth of the
selected auxiliary is b_0 and the selected
ordinary pair is (alpha,delta), where
delta=b_0+3*s, alpha=2*gamma-s. This finite
statement is a necessary support reduction, not
a proof that any survivor is realized.

For (II), write the leading z sites at alpha
as Z for O, X for p, and 0 for q (q's fixed A
has no auxiliary, and both exterior absolute w
depths are b_0). At delta take the relative w
sites of p,q from the literal triangle to be
u,v, nonzero and distinct. All three ordinary
edges are selected, so X,Z,X-Z are nonzero.
Let a,b,c denote their coefficients as well,
so b=-c. If q did not align with E at delta,
its z-force would have no amplified E term and
its two opposite weights at differences v
and v-u would fail to balance. Thus q aligns
with E and p does not. The p z-force gives
a=-c*u/(u-v); its fixed A gives
c*v/(u-v)=P*X*W/2 with P=m_p.
Put Q=m_q, D=m_O, r=X/Z and k=v/(u-v).
The q w force gives
k=P*(r-1)/(2*Q). The squared metric on
q--O and q--p, whose weights are opposite, gives
-k/r=D^2/P^2. The p w force gives
-1=k*(3*r-2). The right sides in the w
forces are P*W and Q*W; all lower core
z denominators have depth gamma<alpha.
It follows that
r=P^3/(P^3+2*Q*D^2) and
r*(3*r-2)*D^2=P^2, which is not an identity
in the free exterior masses (set P=Q=D).
Hence type (II) is excluded.

For (I), the previous coefficient model
applies. Only p aligns with E; q is at its
different coarse w site. The E w force at
the 2*gamma order fixes its internal A--E
force: all E-to-exterior z differences are
of depth gamma and their weights are below
gamma, and all other core terms at E are
weaker there. Therefore alpha_E=2*gamma-s
and the A--E weight has order s. Let L be
that weight and let Z be the leading O z
value at alpha. Use W for the leading
coarse w value of the cluster and u for
the leading delta-scale w differences
w_p-w_O and w_E-w_A (equal since p
aligns with E). The p w force and A give
z_p=(2/3)*Z and a=-P*W*Z/3.
The two squared metrics and the E w force give

    a^3*u=P^3*D^2,
    L^3*u=m_A^2*m_E^3*W.

In these equations the first right side
carries the same W scale as the second:
equivalently set W=1, allowed by the
rotation and pole-coordinate scales, and
then both formulas have exactly the
displayed numerical masses on the right.
Directly before that normalization the
first identity is a^3*u=P^3*D^2*W.
Now sum the E and p z forces at scale
s+delta. Their mutual amplified term
cancels. The only remaining contributing
terms are the two weights L,a divided
by the common u: their other core edges
have z depth gamma, and the q edges have
shallower w depth b_0 and lower weight.
The two RHS terms consist of E at z
depth gamma and p at the deeper z depth
alpha. If s<gamma/4 then
s+delta+gamma=4*s-gamma<0, so E's
right side is too strong. If s>gamma/4,
both RHS terms disappear, leaving L=-a.
Cubing and using the two metric relations
would give m_A^2*m_E^3=-P^3*D^2,
impossible at positive masses.

Therefore the only surviving weak support
in this argument is type (I) at s=gamma/4.
The E and p z-force sum now gives the
nonzero relation (L+a)/u=m_E*Z_A, where
Z_A is the original leading z site at
gamma. This is compatible with the
displayed leading equations alone. Any
full exclusion must address the subsequent
core correction terms (or use the global
curve differently); the generic divisor
is not yet closed.

## Closing the coefficient resonance at s=gamma/4

Keep the surviving type (I), with p the selected exterior
label, q the other, P=m_p, and s=gamma/4. Put h=gamma-s;
here h=3*s and delta=-2*gamma+h. In degree bookkeeping,
the pole order of U/w is weight pole order **plus** the
valuation of w. Thus the E--A and p--O z forces at this
resonance have degree s+delta=-gamma and are regular.
They do not enter the leading or first corrected
exclusive triangle z-force rows.

Use the rotation gauge and a change of local parameter
(after finite ramification if necessary) to set the
actual z_A=x*t^gamma and w_A=t^(-2*gamma) identically.
There is no loss of freedom here: their product has
order -gamma, so choose the parameter from their product
and then set the coordinate ratio by rotation. The
leading far ratio is x=b/S and let y=1-x. The three
ordinary labels have w differences of depth gamma,
so their absolute w expansions through relative order
h from -2*gamma agree with w_A. The E and p absolute
w offsets first enter at relative h and have the
same coefficient u because they align at delta.
The other exterior label q has absolute w depth
-2*gamma and a different nonzero leading site; its
auxiliary is lower and hence its z depth exceeds
alpha=2*gamma-s=gamma+h.

Let Z be the nonzero coefficient of z_O at alpha,
C_1 the coefficient of z_B there, and D_1 the
coefficient of z_E-z_A there. The earlier leading
w-force ratios give z_p coefficient 2*Z/3 and
L=e*D_1, where L is the internal E-A weak weight.
The separation to q is not an amplified p force
here: their z difference has depth alpha and the
mutual weight is lower. The same check applies
in E's w force, where both exterior z denominators
are at depth gamma. Summing the centre equation in
z shows that z_B has no intermediate terms between
gamma and alpha, because O,p,E-A first appear at
alpha and q is deeper. Thus the scaled triangle
z positions are (0,x,-y) with first corrections
(Z,0,C_1) at relative order h.

Through that order the internal exclusive
triangle z forces are source-free. In fact all
nontriangle terms have lower pole order than
gamma+s: the E and p w denominators have depth
delta, the q w denominator has depth -2*gamma,
and all corresponding ordinary weights are at
most s (the E-to-B/O weights are lower because
their z depth is gamma). By the triangle z
forces, its directed w differences are
proportional to its residues to this precision;
their sum gives the residue sum zero, and the
metric cubes give inverse proportional changes
of each weight cube to its directed z difference.
The base residues on OA,AB,BO are
(-theta*U,U,-(1-theta)*U). Writing lambda for
the contribution of the common scale to the
relative residue correction, the three relative
changes at h are

    lambda+Z/(3*x), lambda+C_1/3,
    lambda-(Z-C_1)/(3*y).

The residue sum then gives
(x-theta)*(Z/x-C_1)=0. Generically x!=theta,
so C_1=Z/x, and all three corrections have the
same scalar mu=lambda+Z/(3*x). There are no
earlier relative shape corrections: the ratio
equations already show the intermediate terms
in the residue ratios are zero. A common scalar
intermediate correction is zero too, since the
normal line has nonzero E component, while E's
gradient has no intermediate term between the
leading and weak orders (its first changes are
its aux correction and the E-A weight at s).
Thus products of earlier corrections are absent
in these coefficient equations.

Normalize the leading log-normal entries as
actual coefficients N_i (including the leading
weight scale U). They are

    N_O=-U,             N_A=(1-theta)*U+a*x/2,
    N_B=theta*U-b*y/2,  N_E=e*x/2,
    b*y=U*(x-theta).

At order s the new normal coefficient must be
nu*N, since the whole gradient vector on the
physical curve lies on one affine line. Put
sigma=nu-mu. The exterior p--O weight is
-P*Z/3; the O aux correction is o*Z/2.
The four core coefficient equations give

    sigma*N_O=(o/2-P/3)*Z,
    L=sigma*(1-theta)*U+nu*a*x/2,
    nu*b*y/2=sigma*theta*U-b*Z/(2*x),
    nu*e*x/2=3*L/2+e*x*u/2.

Here the A aux correction is zero by the gauge,
the B aux correction is b*Z/(2*x), and the E
aux correction is e*(D_1+x*u)/2 with e*D_1=L
from the E w force. The E+p summed z force
at this order gives L-P*Z/3=e*x*u.
Consequently 4*L=e*x*nu+P*Z/3. Eliminating
nu,sigma,L and dividing by Z!=0 now yields

    K*(P/3-o/2)-(2*a-e)/y=P/3,
    K=4*(1-theta)+2*(2*a-e)*x*theta/(b*y)
      =4-6*e*theta/(a+e).

This cannot be an identity in the independent
exterior mass P, since K is not identically
one on the detector locus (e tending to zero
gives K tending to four). This finishes the
last surviving two-edge weak support.

Thus the strongest-partner classification and
the exhaustive secondary exterior test together
give a generic divisor-exclusion candidate for
the O3+A3 detector: any external distance zero
would be at a positive strongest pole of this
same model, which has just been ruled out.
Two exterior distance anchors then make the
physical fibre finite as in the earlier detector
arguments. This is author-checked; in particular
the exact depth-tree test does not constitute an
independent formal verification of the geometric
reduction or this coefficient expansion. Other
mixed detectors and smaller-dimensional positive
exception sets are not addressed.

Audit addendum: ThreeAuxCriticalCoefficient.lean checks the
four coefficient equations' implication for K and the
simplification using b*y=(a+e)*x, over any characteristic
zero field. For fixed active masses and K != 1 the affine
equation permits at most one P. This certifies the elimination
step, not the Laurent coefficient derivation or its generic
mass hypotheses. In codimension two the secondary gradient
coefficient need not be on the leading normal line, and its
exterior coordinates need not vanish. Thus the affine
equation for P cannot be imposed on a general exceptional
codimension-two stratum by this audit.
