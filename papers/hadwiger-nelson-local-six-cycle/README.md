# A local six-cycle with common unit-distance exclusions

This note gives a local countermodel to a possible extension of the final
angular argument in [The Euclidean plane is not five-colorable](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026).
An explicit connected open disk of radius $R_*>1.51$ admits a
proper six-coloring in which the origin
has exactly the transition graph C6 and all six interface arcs have the
common-exclusion property of that paper's Section 7. Thus these local data
alone cannot rule out the six-cycle branch of an analogous argument for the
Hadwiger–Nelson six-versus-seven problem. The construction does not color the
whole plane or prevent nonlocal constraints from
excluding this branch. In fact the arguments below exclude an
assumed common-exclusion six-cycle in a global weak six-coloring.
They do not supply the requisite cycle extraction or deal with
shorter cycles in an arbitrary six-coloring.

## Definition

Identify the plane with the complex numbers, label modulo six, set
$k=\pi/3$ and $a_j=jk$, and define
$$
R_*^2=\frac{1+\sqrt3+\sqrt{(1+\sqrt3)^2-4}}2.
$$
In particular $1<R_*<\sqrt3$. For $0<r<R_*$ put
$\beta(r)=\arccos(r/2)$ and $e(r)=k-\beta(r)$.

- If $r>1$, on $|\theta-a_j|<e(r)$ use $j+5$; on the
  core interval $a_j+e(r)<\theta<a_{j+1}-e(r)$ use $j+4$.
- If $r<1$, on $a_j+e(r)<\theta<a_{j+1}+e(r)$ use $j+1$.

Angles are taken modulo $2\pi$. First leave the cut set uncolored;
it is plane-null. The proof checks these open pieces and then
completes the cut set without changing any of their colors.

## Proof of properness

Write $\alpha(r)=\arcsin(r/2)$ and
$d(r,s)=\arccos((r^2+s^2-1)/(2rs))$ whenever the radii admit a
unit edge. When $r+s<1$ there is no edge; when $r+s=1$ the only
potential edges are antipodal, which the same-color angular intervals
below cannot attain.

**Two inner radii.** Suppose $s\le r<1$ and $r+s>1$. Same-label
points have angular separation at most $k+\alpha(r)-\alpha(s)$.
For fixed $s\le r\le1$, $d(r,s)$ is strictly decreasing in $r$
by differentiating its cosine. Hence
$$
k+\alpha(r)-\alpha(s)\le\beta(s)=d(1,s)<d(r,s).
$$

For the other cases rotate labels and angles so the same-color outer
core interval is $[e(r),k-e(r)]$, the same-color outer band is centered
at $-k$, and the same-color inner sector is
$[3k+e(s),4k+e(s)]$. Write $A=1$, $B=e^{ik}$ and
$u=B-A=e^{2ik}$, a unit complex number. For angles with difference
in $[0,\pi]$, distance is increasing in the difference at fixed radii.

**Outer core against inner sector.** Their circular separation is at
least $\pi/2$: the two intervals are contained in $[0,k]$ and
$[5k/2,4k]$ respectively. Since the outer radius is greater than 1,
their distance is greater than 1.

**Outer band against inner sector.** The closest angular endpoints can
equivalently be rotated so the outer endpoint has angle $\beta(r)$
and the inner endpoint $k-\beta(s)$ (reflect all angles if necessary).
Set $a=2(k-\beta(r))>0$, $b=2(\beta(s)-k)>0$. These endpoints
are $A+u e^{-ia}$ and $B-u e^{-ib}$. Their squared difference minus
1 equals
$$
|e^{-ia}+e^{-ib}-1|^2-1
=8\sin(a/2)\sin(b/2)\cos((a-b)/2)>0.
$$
Here $0<a,b<k$.

**Two outer cores.** Their farthest angular endpoints are at angles
$e(r)$ and $k-e(s)=\beta(s)$, or with the roles swapped.
Set $a=2e(r)$ and $b=2e(s)$. The endpoints are
$B-u e^{ia}$ and $A+u e^{-ib}$. The same identity, now with
opposite signs in the two exponents, gives squared distance strictly
below 1 because $a+b<2k<\pi$.

**Outer core against outer band.** The closest angular endpoints
are at angles $e(r)$ and $-\beta(s)$. Their difference is
$u(1-e^{ia})+B e^{ib}$, where $a=2e(r)$ and $b=2e(s)$.
The first term has argument $\pi/6+a/2$, while the second has
argument $k+b$. Their angle difference lies between $-\pi/6$
and $\pi/2$, so the squared distance is strictly greater than 1.

**Two outer bands.** Their farthest endpoints may be rotated
to angles $e(r),-e(s)$. Relative to $A$, these are two vectors
of lengths $2\sin(a/2),2\sin(b/2)$ at angle
$k+(a+b)/2$. If $a+b<k$, their squared difference is at most the
sum of the squared lengths, at most $4\sin^2((a+b)/2)<1$ by
convexity on this range. If $a+b\ge k$, the cosine in the law
of cosines is nonpositive, and the squared distance increases with
each of $a,b$ separately. It is maximized at two radii $R_*$.
The choice of $R_*$ is exactly the positive root (above one) of
$2R\sin(k-\beta(R))=1$, so the open disk has strict inequality.

**Completion of the cuts.** For any finite subset of the disk, choose a
common arbitrarily small translation avoiding the plane-null cuts at all
its points. It can remain inside the open disk and preserve the
preassigned colors of every point in an open colored piece. The
translated coloring on the finite set respects all original unit edges.
Finite graph compactness, with the open-piece colors held fixed as unary
constraints, therefore gives a pointwise proper coloring of the whole
open disk. This does not change the measurable color classes modulo
null sets or their essential supports.

## The transition and exclusion data

Choose $0<\rho<R_*-1$. The central interface $K_l$ between
labels $l-1$ and $l$ is the compact arc parametrized by $0\le h\le\rho$ at angle
$3\pi/2+lk+\alpha(h)$. It starts at zero, meets the central disk
boundary, and is an arc of the unit circle centered at $e^{ilk}$.
Every point of this arc is approached by open regions of both colors.
The transition graph at zero in the normalization of Definition 6.1
of the cited preprint is exactly C6: a transverse small translation
across a smooth interior segment in any small ball gives transition
area bounded below by a positive constant times the translation
length for adjacent labels. For nonadjacent labels, a small
translation can cross between them only within a constant times its
length from the origin, since the intervening sector keeps an angular
width bounded below; this contributes quadratic area and hence no
edge.

Write $\Delta(K)$ for the open set on which the distances to the
connected set $K$ straddle 1. Every $\Delta(K_l)$ lies in
$1-\rho<|z|<1+\rho$, strictly inside the colored disk. If it met
the essential support of either adjacent label there, openness gives a point $p$ of that
label in an open colored piece of $\Delta(K_l)$. By connectedness
there is $q\in K_l$ with $|p-q|=1$. Move $q$ into a nearby open piece
of its adjacent color and translate $p$ by the same displacement.
This is a unit edge of one color in the domain, a contradiction.
Thus the full common exclusion, not just its one-sided consequence,
holds on this local domain.

At every compact angular subinterval of $(a_j,a_{j+1})$, the limiting
inner and outer colors at radius one are $j+1$ and $j+4$,
respectively. These give the two circle trace labels there, and no
other label can occur in any circle trace approaching that compact
angular subinterval. The ordered interface tangent signs are the
rotating three-positive/three-negative pattern of the Section 7
angular setup.

## A nonlocal obstruction from the interior and traces alone

The same inner disk and the indicated unit-circle palettes cannot both
occur in any global weak six-coloring, even if the outer part is
recolored arbitrarily. More precisely, require the stated coloring
almost everywhere on $|p|<1$ and require that the palette at zero on
each angular sector $j$ contain $\{j+1,j+4\}$ almost everywhere.
These requirements, not the exterior disk formula, are enough.

Set
$$
U(n)=\frac{(125^2-n^2,250n)}{125^2+n^2},\qquad
A=(149,-17)/125,\qquad B=A+U(91).
$$
Then $|A-B|=1$. Both have radius between $1$ and $\sqrt3$.
The two unit-circle directions whose sum is $A$, and likewise
whose sum is $B$, lie strictly in nominal sectors 5 and 0. For $A$
this follows because it is in sector 5 to the right of its cut
$a_6-e(|A|)$; for $B$ it is in sector 0 to the left of its cut
$a_0+e(|B|)$. These assertions are equivalent to the first two
distance signs in the following exact table. The entries are signs
of $|p-v_j|^2-1$, $|p-v_{j+1}|^2-1$, $|p-v_{j+2}|^2-1$ in that
order, with $v_j=e^{ijk}$.

| Point | Nominal sector $j$ | Radius comparison to 1 | Signs |
|:--|---:|:--:|:--:|
| $A$ | 5 | greater | $+,-,+$ |
| $B$ | 0 | greater | $-,+,+$ |
| $A-U(-46)$ | 0 | less | $-,-,-$ |
| $B-U(-2)$ | 0 | less | $-,-,-$ |

As in the next section, the angular sector tests are the two oriented
determinants, and all distance tests lie in $\mathbb Q(\sqrt3)$.
In particular the bottom two points are in open interior pieces of
color 2: nominal sector zero and distance less than 1 to $v_2$
puts an inner point beyond the shifted boundary into color 2.
Each is an exact unit neighbor of the corresponding top point.

The two palettes in sectors 5 and 0 exclude $\{0,3\}$ and
$\{1,4\}$, respectively. By the density-point palette-transfer
lemma of the cited preprint, almost every point of sufficiently
small open neighborhoods of $A$ and $B$ is therefore restricted
to $\{2,5\}$. Indeed, the two-direction summation map is a local
diffeomorphism at both decompositions, and all inequalities in the
table are strict. Almost every point of each neighborhood also
cannot use color 2, by the fixed unit displacement to the
corresponding open color-2 piece. Both neighborhoods are thus
color 5 almost everywhere. A common sufficiently small translation
of the exact edge $AB$ yields a positive measure of unit edges
of color 5, a contradiction. Equivalently, its fixed displacement
of length one has positive same-color spatial overlap; it is
forbidden in a weak coloring by continuity of translation in
local $L^1$ if the definition only imposes avoidance for almost
every unit displacement.

This does not show that all six-cycle local models must have the
prescribed inner coloring or these unit-circle palettes.

### A quantitative stable version

Write $C=A-U(-46)$ and $D=B-U(-2)$, and set $h=10^{-5}$.
The relevant sector and squared-distance signs at $A,B,C,D$
have absolute margin greater than $10^{-4}$, checked by the exact
verifier. Translating by $|w|<h$ changes a sector determinant by at most
$h$, and each squared-distance test by less than $6h+h^2$.
Thus all sector and radius assertions needed above survive such a
translation.

Let $E_{\rm in}$ be the sum of the two planar areas of non-color-2
points in the open balls of radius $h$ about $C$ and $D$. Let
$E_{\rm ang}$ be the sum of the angular measures in sectors 5 and 0
where the respective prescribed pair is not contained in the palette.
Then every weak six-coloring must satisfy
$$
E_{\rm in}+6h E_{\rm ang}\ \ge\ \pi h^2.
$$
Indeed, on each circle of fixed radius about zero the two inverse
summation angles are rotations of the angular coordinate. Polar
integration shows that the area of translations failing a palette
condition at $A$ or $B$ is at most
$2h(|A|+|B|+2h)E_{\rm ang}<6h E_{\rm ang}$.
The failure of an inner color condition costs at most $E_{\rm in}$
additional area. Otherwise almost every remaining translation
preserves the list and both interior exclusions in the preceding
argument and gives a forbidden common translation of $AB$.
No bound on errors away from the stated balls and sectors is needed.

## An obstruction using just two exclusion continua and palettes

Here the prescribed interior coloring can be dropped altogether. Keep
only the prescribed unit-circle palettes at zero and suppose a weak
plane coloring has common exclusion continua $K_4,K_5$ for the label
pairs $\{3,4\}$ and $\{4,5\}$, respectively. Require both continua to
contain zero and require points $q_4\in K_4$, $q_5\in K_5$ such that
$$
|v_1-q_4|>1>|v_2-q_4|,\qquad |v_1-q_5|>1,
\qquad v_j=e^{ijk}.
$$
These are strict requirements on two points; nothing is assumed about
the rest of either continuum beyond connectedness and common
exclusion. In particular they hold for the two circular interfaces
constructed above, however short. For $K_4$, $v_1=-v_4$, so
$|v_1-q_4|^2=5-4\cos \tau>1$ at the arc point
$q_4=v_4(1-e^{i\tau})$. Also the initial tangent points toward the
half-plane containing $v_2$, giving $|v_2-q_4|<1$ for small positive
$\tau$. The initial tangent for $K_5$ points strictly away from $v_1$.

Here is a family of nonlocal unit-edge configurations that contradicts
these assumptions. Let $t\downarrow0$, choose a small fixed $c>0$, and
put $a=1+t$, $b=\sqrt3-ct^2$ and
$\omega(b)=\arccos((b^2-3)/(2b))$. Select $y$ as the midpoint of
$(2k-\omega(b),e(b))$ and set $x=d(a,b)-y$. Then the exterior points
$A=a e^{-ix}$ and $B=b e^{iy}$ have distance 1. The selection is valid
because $\omega-\beta-k$ and its first derivative vanish at $\sqrt3$,
while its second derivative there is $4/\sqrt3$. Thus the interval
has width of order $t^4$. On the other hand
$$
e(a)+e(b)-d(a,b)>0
$$
has order $t^2$: at $b=\sqrt3$ the squared distance of the two
outer-band endpoints, minus 1, is $2[2\sin e(a)]^2$, by the
outer-band formula above. Moving $b$ by $-ct^2$ preserves this
strict order for small fixed $c$. It follows that $0<x<e(a)$,
and also $0<y<e(b)$. Both exterior points therefore have the
two-sector palette list $\{2,5\}$ as before.

Find two inner neighbors as follows:

- Let $C$ be the point on the ray at angle $k$, near $v_1$,
  at distance 1 from $A$. It lies strictly inside the unit disk:
  $|v_1-A|>1$ and the radial derivative of squared distance to
  $A$ is positive near $v_1$. Along this ray the resulting point
  also has distance less than 1 to both $v_0$ and $v_2$.
- Let $D$ be the point on the unit circle of $B$ closest to
  $v_2$. Since $y>2k-\omega(b)$, $|B-v_2|<2$, so
  $|D-v_2|<1$. The chosen angle is
  $y=k/2-ct^2+O(t^4)$; hence
  $B=v_0+v_1-2ict^2+O(t^4)$ and
  $D=v_1-ict^2+O(t^4)$. At $v_1$ this small downward displacement
  strictly decreases distance to both zero and $v_0$.
  Thus $D$ also lies inside all three unit disks.

Both $C,D$ approach $v_1$. Each lies in the open lens just specified,
so its two summand directions are in sectors 5 and 2. Their palettes
exclude $\{0,3\}$. The strict conditions on $q_4,q_5$ imply that both
points are in $\Delta(K_4)\cap\Delta(K_5)$ for sufficiently small $t$,
so labels 4 and 5 are also excluded. Each inner point is thus
restricted to $\{1,2\}$.

Finally, the unit circle about each of $C,D$ intersects the ray at
angle $2k$ at a point just outside radius 1, since $v_2$ is strictly
inside that circle and the derivative of squared distance along the
ray at the limiting intersection is positive. Move each intersection
slightly clockwise along the unit circle to obtain $E,F$ just below
angle $2k$, still outside radius 1. The displacement can be small
enough that their summand angles are in sectors 1 and 2. These
palettes leave $\{1,4\}$. Since $E,F$ approach $v_2$ from outside
the unit disk, $|v_2-q_4|<1$ implies $E,F\in\Delta(K_4)$; label 4
is excluded. Hence $E,F$ force $C,D$ to use 2,
and then $C,D$ force $A,B$ to use 5 on their common unit edge.

All sector and distance conditions used here are strict for a fixed
sufficiently small $t$, so as before the finite configuration admits
common small translations satisfying the measurable palette transfers
and all the unit constraints almost everywhere. This is a contradiction
in a weak coloring, not just in a pointwise interpretation of traces.
The essential remaining question is whether the six-cycle extraction
must produce the regular palettes and the indicated strict conditions
on the two continua. These are not consequences of merely prescribing
the tangent directions.

### Corollary: elimination of the regular tangent-and-palette branch

Assume a global weak six-coloring has common exclusion continua
$K_l$ for the consecutive labels $l-1,l$, all containing zero, with
sequences approaching zero in the respective limiting directions
$-i v_l$. Assume the regular palettes $\{j+1,j+4\}$ on each open
sector $(jk,(j+1)k)$ almost everywhere. No geometric regularity of
the continua or coloring is required. These assumptions are
inconsistent.

In this tangent configuration the inner allowable labels are
$\{j+1,j+2\}$ and the outer allowable labels are $\{j+4,j+5\}$
by the one-sided strip argument in the cited preprint. Locally
inside the circle away from sector endpoints, such strips have
some positive width and use only the inner allowable labels.
Consequently a trace obtained by typical radii tending to one from
below is supported on the intersection of the inner list and the
palette, hence consists entirely of label $j+1$ on that sector.

For any $q\in K_4$ one then has $|v_4-q|\le1$. Otherwise one
could take a sufficiently short angular interval in sector 3
near its upper endpoint $v_4$ on which all unit-circle points
have distance greater than 1 from $q$. The thin open inner strip
there would lie in $\Delta(K_4)$ (zero is the point at distance
less than 1), contradicting its limiting inner trace of label 4.
Since $v_1=-v_4$, every nonzero such $q$ has $|v_1-q|>1$:
the two unit disks centered at these antipodal points only meet
at zero. Take $q_4$ sufficiently far down the specified tangent
sequence in $K_4$. The direction $-i v_4$ points strictly toward
$v_2$, giving $|v_2-q_4|<1$. The direction $-i v_5$ points
strictly away from $v_1$, so a small point $q_5$ in the
corresponding sequence likewise has $|v_1-q_5|>1$. This supplies
all the strict conditions for the two-continuum obstruction.

This is a global exclusion of one specified six-cycle branch,
not a deduction that arbitrary extracted tangent directions or
palettes must realize that branch.

## The remaining two constant branches and the possible mixtures

Keep the equally spaced limiting directions $-i v_l$ and common
exclusion continua. The one-sided strips apply, but no particular palettes are assumed in the
following reduction. At almost every base angle $s\in(0,k)$, choose
any inner label from the palette at each of the six angles $jk+s$.
Write its offset as $i_j\in\{1,2\}$. The change from offset 2 to
offset 1 at consecutive angles would give the same label, contrary to
palette disjointness at a turn of $k$. A cyclic sequence with no such
change is constant. Since the choices were arbitrary, each inner
intersection is a singleton and its offset is independent of $j$.
The same argument for offsets $o_j\in\{4,5\}$ proves the corresponding
outer assertion. Denote the resulting functions by $i(s),o(s)$.
A trace from each side is supported on its respective singleton.

In fact $i(s)$ is nondecreasing modulo null sets and $o(s)$ is
nonincreasing. Fix a compact subinterval of $(0,k)$, so all six strips
have a common positive width over a slightly larger subinterval.
For a fixed inner radius $r<1$ close to 1, put $h=\beta(r)-k>0$.
Let typical inner radii tend to 1. Their angular indicators converge
in $L^1$ to the singleton trace on the compact subintervals. The two
unit-distance angular maps from radius $r$ to the approaching radii
converge to the shifts by $\pm(k+h)$. Consequently on the fixed
inner radius, color $j+1$ is forbidden if $i(s-h)=2$, and color $j+2$
is forbidden if $i(s+h)=1$. The radius-to-radius unit constraints
used here hold for almost all radii and angles by Fubini and the
nondegenerate unit-edge parametrization near these radii; the angular
$L^1$ passage also uses continuity under translation. Since the local
strip allows only these two colors, the ordered pair $(2,1)$ is
impossible at $(s-h,s+h)$ for almost all $(s,h)$ with small $h>0$.
The change of variables to two angular parameters gives local
essential monotonicity, and overlapping compact subintervals give
the claimed representative on $(0,k)$. From outside take
$h=k-\beta(r)$ instead: the same reasoning excludes the ordered
pair $(4,5)$ and makes $o$ nonincreasing.

If $(i,o)$ is constant, the four possible core palettes have offsets
$(1,4),(2,5),(1,5),(2,4)$. Additional palette colors can only
strengthen a palette exclusion. The first branch was excluded above;
reflection and relabeling $l\mapsto 2-l$ transforms it into the
second while preserving the specified limiting directions and the
labelling of the exclusion continua.

Here is a four-point obstruction for the third constant branch,
$P_j\supseteq\{j+1,j+5\}$; reflection handles the fourth. Set
$$
d_0=\sqrt3/2-1/2,\quad u=\sqrt{1-d_0^2},\quad x_*=1/2+u,
\quad p_1=(x_*+s,1/2),\quad p_2=(x_*+s,-1/2)
$$
for small $s>0$. These are at unit distance. Their angles lie in
sectors 0 and 5 respectively, and $|p_1-v_1|=|p_2-v_5|>1$ by
construction. Near the limiting positions this puts both
summand-angle pairs in sectors 5 and 0, giving list $\{2,3\}$.

For $p_0$ take the point of the path
$r=1-t,\ \theta=k-(2/5)t$ at distance 1 from $p_1$, with
$t>0$ small. At $s=t=0$ their distance is 1. As $t$ increases
the squared distance strictly decreases at the limit:
the path derivative $-v_1-(2/5)i v_1$ has strictly positive
dot product with $(u,-d_0)$. The implicit function theorem and
the increase in distance at $t=0,s>0$ give the desired $t>0$
tending to zero. Since $0<2/5<1/\sqrt3$, the summand angles of
$p_0$ are in sectors 5 and 2 for small $t$, leaving $\{2,5\}$.
A fixed sufficiently small nonzero member of the specified
sequence in $K_0$ is at distance greater than 1 from $v_1$:
its tangent points away from $v_1$. Therefore $p_0$ is in
$\Delta(K_0)$ for sufficiently small $s$, excluding label 5.

For $p_3$ use the path $r=1+t,\ \theta=-k-t/20$ at distance
1 from $p_2$, with $t>0$ small. This time the path derivative
$v_5-i v_5/20$ has strictly positive dot product with $(u,d_0)$, so
the same argument works. The summand angles lie in sectors 4
and 5, leaving $\{1,2\}$. The limiting direction of $K_1$
points toward $v_5$, so a sufficiently small nonzero member of
that continuum has distance less than 1 from $v_5$.
Since $p_3$ is outside the unit disk, it belongs to
$\Delta(K_1)$ for sufficiently small $s$, excluding 1.
Thus the unit path $p_0,p_1,p_2,p_3$ has lists
$\{2\},\{2,3\},\{2,3\},\{2\}$, an impossibility. As before,
strict inequalities allow a common tiny translation to apply the
measurable restrictions without assuming pointwise palette transfer.

In summary no constant offset pair can occur for the equally spaced
six-cycle. The remaining mixtures have at most one switch of
each offset, in opposite monotone directions. No deduction is made
here for those mixtures or for nonequally spaced limiting directions.

### Any interior switch yields six new cyclic centers

A character of the unresolved mixtures is that their switches create
additional cyclic transition centers. In the side strips, the
comparisons with the radius-one traces in the preceding proof give
actual pure open pieces, not just a trace: at radii close enough to
one, an inner angular offset of more than $|\beta(r)-k|$ on either
side of a switch forces the corresponding inner color. From the
outside the same holds for the outer color. Work in a compact
subinterval of a physical sector, so the original side strips have
uniform positive width throughout this argument.

If $s$ is a switch of $i$ or $o$, let $p_j=e^{i(s+jk)}$. For every
ball about $p_j$, the two different inner and outer labels on either
fixed side of the switch give a transition edge: restrict to a smaller
angular interval on that side and translate transversely across its
unit-radius interface. The transition area is bounded below by a
positive multiple of the translation length. If a side switches
between its two labels, take a connected open cap on that side in
the given ball, containing positive area of both labels and no
others. The indicator of one label is not constant and so has a
nonzero distributional derivative in some direction on the cap.
Pair its difference quotient with a compactly supported smooth
test function detecting that derivative. This gives a positive
lower bound for the translation discrepancy divided by the
translation length, certifying the edge between those two labels.
Consequently the transition graph at $p_j$ contains a triangle for
a switch on only one side, and a four-cycle for a simultaneous
switch. Thus every remaining equally spaced six-cycle branch has,
at distance one, six cyclic centers arranged as an exact regular
unit hexagon.

There are also exact exclusions back near the original center.
For sufficiently small $q$, if $|q-p_j|>1$ then both limiting
inner labels at that switch point (or the sole label on a
non-switching inner side) are absent from the essential palette
at the spatial point $q$. Here absence means exclusion from the
spatial essential support of the corresponding color. Indeed,
the radial coordinate of the unit circle about $q$ in direction
$\theta$ is
$$
R_q(\theta)=q\cdot e^{i\theta}
  +\sqrt{1-|q|^2+(q\cdot e^{i\theta})^2}.
$$
At the switch direction the radius is below 1. If its absolute
deviation from 1 is $d>0$, move the angle by $\pm 4d$. The
angular derivative of $R_q$ is $O(|q|)$, so for small $q$ the
radius stays inside 1 and each angle is beyond the boundary
width $|\beta(R_q)-k|$ of the corresponding pure piece. The
unit circle of $q$ therefore meets the open regions of both
inner limiting labels. If $q$ belonged to either label's
essential support, a small common translation would give a
unit edge of that color in positive area. For $|q-p_j|<1$
the analogous statement excludes the outer labels. At equality
we make no inference.

For example, if the unit circle of $q$ is outside near three
consecutive switch points indexed $m,m+1,m+2$ and inside near
the other three, these exclusions leave just the two adjacent
labels $m+2,m+3$ as possibilities. At an inner switch, in the
thin direction range where two antipodal switch points both
have distance greater than one from $q$, the four inner and
two outer exclusions leave a singleton. These are necessary
conditions on the remaining mixtures, not yet a contradiction.

### Short common-exclusion cycles at the switch centers

The switch centers carry actual common-exclusion continua for the
short cycles, not only transition edges. Fix one switch center
$p_j$. For a transition between the inner and outer colors on
one angular side of the switch, take a sufficiently short closed
arc of the central unit circle from $p_j$ into that side.
Each point of its interior has monochromatic collars with the
two respective labels. For a point $z$ that strictly straddles
the arc, continuity gives a unit-distance contact in the arc
interior. The two unit circles intersect transversely at that
contact: coincident or tangent unit circles cannot straddle.
The circle centered at $z$ thus meets the two open monochromatic
collars, so both labels are absent from the essential support at
$z$. Indeed, if a unit translate of $z$ belongs to an open
monochromatic set, the same translation of a sufficiently small
neighborhood of $z$ remains in that set.

For a switch edge between labels $a,b$ on the same radial side,
use the polar rectangle with angular offsets in $[-\eta,\eta]$
about the switch and positive radial deviation in $[\epsilon,d]$
on that side, where $d>0$ is fixed sufficiently small compared to
$\eta$. This entire rectangle, with a neighborhood, has only
$a,b$ on that side. Its two angular end sides have opposite
monochromatic labels. Smooth the indicators by disk averages at
scale $\tau\ll\epsilon$, chosen small enough that the end sides
remain monochromatic. The closed zero set of the difference of
the averages separates the angular end sides. By the planar
rectangle crossing lemma a compact connected subset of the
zero set joins the two radial end sides. Both averages on it
are $1/2$, since the averaging disks stay inside the two-color
side strip.

Take $\epsilon\downarrow0$, and take the smoothing scales small
enough that the zeros on the inner end have angular offset
$O(\epsilon)$: the pure collar assertion gives this for
$\tau\le\epsilon^2$ after decreasing $\tau$ if necessary.
A Hausdorff subsequential limit of these compact connected
crossings contains $p_j$ and reaches radial deviation $d$.
It is a common-exclusion continuum for the pair $a,b$. To see this,
if its open straddling region met either essential support,
it would contain a density-one point $z$ of that label.
Strict straddling passes to the approximating crossings, which
then have points precisely at unit distance from $z$.
On those points both averages are $1/2$, whereas the average
of the label of $z$ tends to 1 at $z$. The sum of the two
averages of one label at a unit pair is at most 1, by a common
translation in the averaging disk and unit avoidance at that
fixed displacement. This is a contradiction. If a shared
crossing radius is desired for all the continua, truncate at a
sufficiently small radius about $p_j$ by taking the component
through $p_j$ in each closed disk; boundary bumping ensures
that it meets the bounding circle.

Combining the two angular-side arcs and the switching-side
crossings gives a common-exclusion triangle when only one
side switches, and a common-exclusion four-cycle when both
switch at the same angle. In the latter case the transition
graph has no diagonals: a translated pair of points with
opposite radial sides and opposite angular trace labels can
contribute to a diagonal discrepancy only in radial width
$O(|h|)$, and then only within angular width $O(|h|)$ of the
switch by the pure collar assertion. Its discrepancy is
$O(|h|^2)$. In the first case the local palette has just
three labels, so the previously obtained triangle is the
entire transition graph.

This local descent differs from the five-color preprint's
global cycle extraction: its input is an already extracted
six-cycle, and it gives shorter cycles at prescribed centers
without any assumption on the family of transition cycles
away from those centers. It does not rule out the short cycles
or assert that an arbitrary six-coloring has an initial cycle.

### A simultaneous-switch model on a connected disk

The origin and all six simultaneous-switch centers can coexist
on the open disk $|x|<\sqrt3$. Omit the origin and the unit
circle for the weak coloring. In the sectors $jk+s$, $0<s<k$,
use inner offsets $1,2$ and outer offsets $5,4$, both switching
at $s=k/2$. This inner prescription is equivalently to assign
the point to the label $\ell$ whose direction $(\ell-1)k$ is
nearest. All bounds below hold on closed angular intervals,
so angular endpoints may be assigned by either lateral limit
on their respective radial side.

For a label $\ell$, the inner angular arc has length $k$ and
is centered at $(\ell-1)k$. The outer arcs are
$[(\ell-5)k,(\ell-5)k+k/2]$ and
$[(\ell-4)k+k/2,(\ell-3)k]$. Each has length $k/2$; their
gap is $k$, and their minimum angular separation from the inner
arc is $3k/2$. Two inner points of this label have squared
distance at most $r^2+s^2-rs<1$: writing $r\le s$ uses
$r(r-s)\le0$ and $s<1$. Two outer points in different arcs
have distance larger than 1 since their angular separation
is at least $k$ and $rs>1$. Within one outer arc the chord
squared is bounded by $r^2+s^2-\sqrt3rs$. This convex
quadratic has maximum 1 on $[1,\sqrt3]^2$, as seen by
checking its four corners. By strict convexity in $r$,
the inequality is strict when $1<r,s<\sqrt3$.
An inner and an outer point of the same label have squared
distance at least $r^2+s^2>1$ because their angular
separation is at least $3k/2$ and the outer radius exceeds 1.
These checks prove proper unit avoidance off the declared
null set.

There are precisely six regular sector interfaces at the
origin and the six four-color switches of the local descent
on its unit circle. Short straight sector interfaces and the
short switch interfaces have the stated common-exclusion
property relative to this domain, by the same transverse
crossing argument (for a straight segment a strict straddle
cannot be tangential). Thus the simultaneous-switch branch
cannot be excluded by considering only unit edges internal
to this disk. This is an example for the prescribed structure,
not a claim about the largest six-colorable disk or about
six-colorability of the full plane.

#### Failure of extension with these colors fixed

This particular model cannot extend, even weakly and allowing
arbitrary new geometry, to any larger concentric disk while
keeping the colors on the original disk almost everywhere.
For $R>\sqrt3$ sufficiently close to $\sqrt3$ let
$z=R e^{ik/2}$. Its unit circle crosses each of the rays of
angles $0,k$ at the smaller positive radial root
\[
 r=\frac{\sqrt3R-\sqrt{4-R^2}}{2}.
\]
This is strictly between $1$ and $\sqrt3$ for the chosen $R$:
the expression is increasing, equals $1$ at $R=\sqrt3$,
and is continuous there. These crossings are transverse
because the discriminant $4-R^2$ is positive. Hence the
circle meets the open outer pieces of colors $3,5$ on the
two sides of the angle-zero ray, and colors $4,0$ on the
two sides of the angle-$k$ ray. The inward radial point
of the circle, of radius $R-1\in(0,1)$ and angle $k/2$,
lies on the inner switch ray. That crossing is also
transverse, so the circle meets open inner pieces of
colors $1,2$. Each of these six contacts can be chosen
strictly within the corresponding open monochromatic
region. With the six resulting unit displacements fixed,
all six colors are therefore forbidden almost everywhere
in a neighborhood of $z$. For any larger disk take $R$
sufficiently close to $\sqrt3$ that a smaller such
neighborhood lies in the larger disk.

This is an obstruction to extending the prescribed
angular model, not a general obstruction for simultaneous
switches. For the latter the local strip argument gives
positive collar widths at fixed angles away from the
sector endpoints, but does not by itself put the outer
contacts above inside those collars as the contacts converge
to the endpoints.

### A finite obstruction for a window of nonconstant traces

A finite list certificate excludes the window
\[
   552/1000\ \leq\ \tan(a/2),\tan(b/2)\ \leq\ 568/1000,
\]
where $a,b$ are the respective inner and outer switch angles
in one period. They may be equal or distinct. This is a
window near the upper endpoint of the period, not the
symmetric midpoint case or all regular mixtures.

If a test vertex $x$ has $0<|x|<2$, the intersections of its
unit circle with the central unit circle are
\[
  y_\pm=x/2\ \pm\ Jx\sqrt{|x|^{-2}-1/4},
\]
where $J$ turns a vector counterclockwise by $\pi/2$.
For an intersection strictly away from a sector endpoint
and both switch angles, that vertex's unit circle transversely
meets both open singleton collars. Both collar labels are
forbidden in the essential support at $x$. This test fixes
the displacements separately for each vertex, so a sufficiently
small common translation of any finite graph realizes its
lists in a weak coloring without making any unproved
pointwise assertion. The two collars may be arbitrarily narrow.

The verifier below gives 33 points as pairs of integer
coefficient vectors in $(1,\sqrt3,\sqrt{11},\sqrt{33})/12$,
then applies a common rotation with tangent of its half-angle
$59373/10^6$ and a common translation
$(-260342,-347892)/10^6$. It generates all 56 unit edges by
squaring in that number field before the rigid motion.
Outward integer interval arithmetic checks the two contact
sectors and the sign relative to the switch throughout the
whole window, using a uniform sign for each independent
threshold. The six-label lists are then contradictory:
one binary branch followed by unit propagation suffices.
The coordinate set was found by reducing an induced portion
of a Heule 510-vertex unit-distance graph; the verifier
needs neither that graph nor its external edge list.

Run:

    node papers/hadwiger-nelson-local-six-cycle/verify_trace_window.cjs

This is a conditional obstruction from traces, not a
7-chromatic ordinary unit-distance graph. It uses no
unit-circle regularity or uniform collar width at grazing
directions. The initial six-cycle extraction and phases
outside the window are not resolved.

#### Additional windows with independent switch angles

The following additional rectangles use the same test. Both
half-angle tangents are allowed to vary independently; all
listed endpoints are exact decimals, and the boxes are closed.

| $\tan(a/2)$ | $\tan(b/2)$ | Vertices | Unit edges | Search nodes |
| --- | --- | ---: | ---: | ---: |
| $[0.014647,0.028947]$ | $[0.014247,0.028947]$ | 38 | 86 | 19 |
| $[0.530995,0.538195]$ | $[0.530995,0.538195]$ | 16 | 25 | 14 |
| $[0.569590,0.570390]$ | $[0.564590,0.570490]$ | 21 | 33 | 5 |
| $[0.336319,0.354119]$ | $[0.507325,0.514525]$ | 33 | 69 | 7 |

The first three point sets were reduced from a 517-vertex
graph and the last from a 553-vertex graph in the same Heule
archive. The last rectangle stays strictly away from the
diagonal, so it excludes only different switch angles.
If an interval comparison to a given switch is inconclusive,
the verifier simply omits the corresponding color exclusion.
Thus its list is a superset of the true list for every
parameter in the box, and an unsatisfiable list test remains
valid even at any switches coinciding with a contact.

The reflected parameter boxes are excluded as well: reflect
the plane and relabel $\ell\mapsto2-\ell$. This sends
$(j,s)$ to $(-j-1,k-s)$, inner offset $i$ to $3-i$, and
outer offset $o$ to $3-o$ modulo six, so the thresholds
become $(k-a,k-b)$. These rectangles and their reflections
do not cover the trace parameter domain.

#### Small witnesses from a graph with mixed rotated edges

A separate search formed a larger parent graph by merging
archive vertices in $\mathbb Q(\sqrt3,\sqrt{11})$, their
reflections, their rotations by $60^\circ$, and rotations
with cosine $5/6$ and sine $\pm\sqrt{11}/6$. The integer
norm calculation includes unit edges between copies. The
new witnesses were reduced from contradictory components
of the two-list subproblem, then verified from their own
coordinates, with denominator 144 instead of 12. None
requires the parent graph for reproduction.

| $\tan(a/2)$ | $\tan(b/2)$ | Vertices | Unit edges | Search nodes |
| --- | --- | ---: | ---: | ---: |
| $[0.354119,0.375419]$ | $[0.493025,0.518725]$ | 13 | 16 | 3 |
| $[0.476976,0.479276]$ | $[0.509225,0.509725]$ | 14 | 20 | 3 |
| $[0.509525,0.521825]$ | $[0.509525,0.521825]$ | 11 | 12 | 3 |
| $[0.536195,0.549495]$ | $[0.536195,0.549495]$ | 11 | 14 | 3 |

Their reflected rectangles are excluded for the same reason
as above. The small witnesses and the earlier five boxes
use exactly the same integer verifier. No claim is made
for the unresolved midpoint or a complete cover.

#### Forced anchor colors in a square containing the midpoint

Near the midpoint a different list calculation does not
exclude the full profile, but forces six additional open
monochromatic pieces. Assume independently
\[
             \tan(a/2),\tan(b/2)\in[0.267,0.269].
\]
Let $p_j=\tfrac12 e^{i(jk-\pi/4)}$, for $j$ modulo six.
The two transverse contacts of the unit circle of $p_j$
give the list $\{j,j+3\}$ modulo six, throughout this
parameter square. For instance at exact midpoint the
contact angles of $p_0$ are $-\pi/4\pm\arccos(1/4)$:
they give color pairs $\{2,4\}$ and $\{5,1\}$. The
uniform strict comparisons for the square may also be
checked in the verifier. Opposite anchors are at unit
distance, so choosing their colors is a three-bit
problem. Bit $j$ for $j=0,1,2$ is 1 if $p_j$ has label
$j$, and 0 if it has label $j+3$. The same rule for
$p_{j+3}$ uses the same bit by properness.

Rotation by $k$ and the corresponding one-step relabeling
preserve the profile and rotate the three bits. We give
finite refutations of one representative of each cyclic
class of Hamming weights 0, 1, and 2. Each uses 13 vertices,
21 exact unit edges, and a three-node exhaustive list
search, together with its two explicit anchor-color
assumptions. The coordinates before a common rotation by
$-\pi/4$ use denominator 144 in the same number field as
the previous certificates. The verifier checks that each
pinned coordinate is the claimed anchor and that the raw
list is its required pair before applying the branch.

    node papers/hadwiger-nelson-local-six-cycle/verify_trace_anchors.cjs

The only possible class is now weight 3, so $p_j$ must have
label $j$ in this forced finite pattern. More precisely,
include all cyclic rotations of the three certificates,
all six anchors, and the transverse collar witnesses.
A sufficiently small common translation preserves each
strict color exclusion. For almost every such translation
the finite pattern is proper, has opposite anchor colors,
and cannot be in any refuted branch. Therefore each
$p_j$ has an open neighborhood monochromatic almost
everywhere with label $j$. This conclusion does not
exclude the weight-3 branch or assert that these
neighborhoods are sufficient for a contradiction.

### Finite exclusions for one-sided switching

Some of the remaining one-sided profiles are excluded by
the same finite trace method. It suffices to specify the
constant offset as the earlier of its two possible values:
reflection and relabeling as above exchanges the earlier
and later constant offsets and replaces the other switch
angle by $k$ minus that angle.

For the **constant outer offset 5** with an inner switch
at $a$, the following closed intervals of $\tan(a/2)$
are excluded:

| Interval | Vertices | Unit edges |
| --- | ---: | ---: |
| $[0.324820,0.325220]$ | 22 | 26 |
| $[0.354119,0.374119]$ | 23 | 30 |
| $[0.383864,0.384164]$ | 21 | 25 |
| $[0.410714,0.414414]$ | 26 | 35 |
| $[0.441129,0.445229]$ | 20 | 26 |
| $[0.470276,0.481976]$ | 21 | 34 |
| $[0.509525,0.516125]$ | 18 | 25 |
| $[0.536956,0.548256]$ | 17 | 24 |
| $[0.568390,0.571890]$ | 17 | 25 |

For the **constant inner offset 1** with an outer switch
at $b$, the following closed intervals of $\tan(b/2)$
are excluded:

| Interval | Vertices | Unit edges |
| --- | ---: | ---: |
| $[0.509525,0.516725]$ | 9 | 11 |
| $[0.540656,0.550256]$ | 20 | 23 |
| $[0.557190,0.577190]$ | 9 | 12 |

The constant side is assigned its known monochromatic
trace offset at every certified contact. The changing
side uses the same strict uniform interval test as before,
omitting any uncertified label exclusions. The reduced
graphs were found in the mixed-rotation parent graph and
each contradiction is checked with three search nodes.
The same standalone script verifies all intervals. These
are partial one-dimensional covers, not elimination of
either entire family.

### Global exclusion when both traces switch

Assume a global weak six-coloring has the regular
common-exclusion six-cycle and that $i$ and $o$ both have
an interior switch. Their switch angles need not be equal.
This branch is impossible, for all values of the two thresholds.

**Outer seams.** Set $v_j=e^{ijk}$. Near $v_j$, on the
outside of the central unit circle, the two rays whose signs
change at angle $jk$ leave two other strict positive rays.
Their adjacent label pairs exclude $j,j+1,j+2$ on a
uniformly thin outer collar across that angle. Indeed the
two rays indexed $j+1,j+2$ have strict positive dot product
with $v_j$, so fixed small points on their continua give
the exclusions throughout an angular neighborhood. Thus
only $j+3,j+4,j+5$ are possible.

Color $j+4$ there is forbidden by the outer radius-one
trace alone. Write the angle as $jk+t$, the radius as $r>1$,
and $h=k-\arccos(r/2)>0$. Its two matches with the unit circle
have offsets $t+h$ within the neighborhood of angle
$(j-1)k$ and $t-h$ within the neighborhood of $(j+1)k$.
Near the first angle its right trace is $j+4$ because the
outer trace starts with offset 5. Near the second angle its
left trace is $j+4$ because the outer trace ends with offset
4. The cases $t+h>0$ and $t-h<0$ cover the entire collar.
The trace-to-radius argument used above makes this
exclusion almost everywhere, by taking typical radii
approaching one from outside and using angular translation
continuity. Thus the seam collar has just the two possible
labels $j+3,j+5$. At fixed angular intervals on its left
and right, respectively, the remaining single label is
$j+3$ or $j+5$ for all sufficiently close outer radii in
the almost-everywhere sense.

There is consequently a compact connected set $S_j$ in that
collar together with its inner endpoint $v_j$, reaching from
$v_j$ to a strictly larger radius, with
$\Delta(S_j)\cap(H_{j+3}\cup H_{j+5})=\varnothing$.
Here is the precise adaptation of the rectangle argument
above. In the outer polar rectangle with radial deviations
in $[\epsilon,d]$ and fixed small angular deviations in
$[-\eta,\eta]$, the mollified two-color difference has
opposite signs at its ends. Take a connected zero crossing
between its radial ends, with the disk-averaging radii
small enough to stay in the two-color collar. Choose
$\epsilon\downarrow0$ and the averaging scales successively
so that zeros at the inner radial end lie within angular
distance $1/n$ of the seam on the $n$th crossing. This is
possible because the compact subsets bounded away from
the seam are eventually monochromatic at those radii.
A Hausdorff limit gives $S_j$; the same strict-straddling
and density-point argument proves its common exclusion.
The sets can be chosen in arbitrarily small neighborhoods
of the respective $v_j$.

**A pair of seams.** Fix adjacent endpoints $v_j,v_{j+1}$
and let $z_0=v_j+v_{j+1}$. Define
$F_i(z)=|z-v_i|^2-1$ for $i=j,j+1$. The gradients at
$z_0$ are independent, since they are respectively
$2v_{j+1}$ and $2v_j$. For $q_i\in S_i$ put
$G_i(z)=|z-q_i|^2-|z-v_i|^2$. If $G_i(z_0)\ne0$ for
both selected $q_i$, choose each small $F_i(z)$ with sign
opposite to $G_i(z_0)$ and absolute value less than
$|G_i(z_0)|/2$. Independence of the gradients allows
these choices simultaneously, as close to $z_0$ as
needed. Then both pairs of points strictly straddle.

Suppose instead that one complete set, say $S_j$, lies in
the unit circle about $z_0$, but $S_{j+1}$ does not. Pick
$q_{j+1}$ with $G_{j+1}(z_0)\ne0$ and pick $q_j\ne v_j$
in $S_j$, close to $v_j$. For the circular set,
\[
     G_j(z_0+tT)=-2t\,T\cdot(q_j-v_j).
\]
Choose a nonzero tangent direction $T$ to $F_j=0$ at $z_0$
with the sign for which $D F_{j+1}(z_0)T$ has sign opposite
to $G_{j+1}(z_0)$. This is possible by independence.
Also $T\cdot(q_j-v_j)\ne0$: the only points of the circle
whose displacement from $v_j$ is orthogonal to that
tangent are $v_j$ and its antipode. Modify $T$ by a
sufficiently small normal component so that
$D F_j(z_0)T$ has sign opposite to $-2T\cdot(q_j-v_j)$
and strictly smaller absolute value. The other strict
signs remain unchanged. Taking $t>0$ sufficiently small
now gives strict straddling for both pairs. This proves:
unless **both** $S_j$ and $S_{j+1}$ lie in the unit circle
about $z_0$, their two straddling regions intersect in an
open set arbitrarily close to $z_0$.

**Six exclusions.** The two straddling regions ban,
respectively, $j+3,j+5$ and $j+4,j$.
For $z$ in their open intersection near $z_0$, avoid the
two curves $F_i(z)=0$. The two intersections of the unit
circle of $z$ with the central circle are transverse
and near $v_j,v_{j+1}$, respectively, since $|z_0|=\sqrt3$.
They are off the seam angles by the choice of $z$.
The inner trace is constant on *both* angular sides of
each seam, with labels $j+1,j+2$ at the two seams:
its offset ends at 2 and starts at 1 across the sector
change. Therefore these intersections give unit contacts
to open inner monochromatic collars of those two labels.
All six labels are forbidden in an open neighborhood,
contradicting a global coloring. Hence each adjacent pair
of seams must both lie in the unit circle about its
corresponding $z_0$. In particular $S_j$ must lie in the
two distinct unit circles about $v_{j-1}+v_j$ and
$v_j+v_{j+1}$. Their intersection is finite, which
contradicts that $S_j$ is connected and nontrivial.

This uses the outer two-color seam and the two matching
inner traces together. If only one radial side switches,
one or the other of these hypotheses fails; the above
contradiction does not apply. It is a global obstruction
because it tests neighborhoods at radius $\sqrt3$ and
beyond, not just the initial switch centers. The finite
certificates in the preceding subsections remain
independent tests on subranges, not ingredients in this
argument.

### Global exclusion when only the inner trace switches

In fact the inner-independent part of the preceding seam
argument can be recovered when the outer offset is constant.
By the reflection and relabeling above it suffices to take
the constant outer offset to be 5. Near angle $jk$ on the
outside of the central circle the three possible labels
are still $j+3,j+4,j+5$, from the two persistent strict
positive rays. Write $h=k-\arccos(r/2)>0$ for $r>1$ and
$t=\theta-jk$. The left radius-one match is at offset
$t+h$ from $(j-1)k$; when $t+h>0$, its constant outer
trace is $j+4$ and forbids that color. The right match
has offset $t-h$ from $(j+1)k$; when $t-h<0$, its
outer trace is $j+5$ and forbids that color. As before,
use typical radii and angular translation continuity to
apply the matches in the weak coloring.

Consequently the open middle band $|t|<h$ is forced
to be monochromatic with label $j+3$. The right
half-collar $t\ge0$ admits only $j+3,j+5$; at any
fixed sufficiently small positive angle $t$ and
sufficiently close outer radius, the strict ray
exclusion on that side further removes $j+3$, leaving
$j+5$. Apply the two-color rectangle crossing argument
with angular ends $0,\eta$, rather than $-\eta,\eta$.
At angle zero the band supplies the first monochromatic
end at each positive radial deviation; on a rectangle
starting at deviation $\epsilon>0$ the mollification
scale can be made small enough to preserve that end.
At angle $\eta$ the second monochromatic end persists
for small deviations. By taking $\epsilon$ and the
smoothing scale successively small, the inner-end zeros
approach angle zero (every compact angular set bounded
away from zero is eventually pure $j+5$). The connected
limit yields an exterior common-exclusion continuum
$S_j^+$ for $j+3,j+5$, starting at $v_j$ and reaching
a strictly greater radius.

These are exactly the outer exclusion pairs used in the
two-switch proof, now recovered on only one angular side
by a compulsory intermediate color. Adjacent continua
$S_j^+,S_{j+1}^+$ forbid the four labels
$j,j+3,j+4,j+5$. Since the inner offset has an interior
switch, its two one-sided traces still agree at each
angular sector endpoint, with labels $j+1,j+2$ at the
two adjacent endpoints. The same pair-of-seams argument
therefore forces each of the two continua to lie on
the unit circle about $v_j+v_{j+1}$. Applying it also
at the previous pair traps $S_j^+$ in two distinct
unit circles, an impossibility. This excludes every
inner-only switch, irrespective of its threshold.
Together with the earlier two-switch proof, it
excludes any regular branch with an interior inner
switch. The outer-only family is not eliminated.

### What outer-only switching forces locally

For this subsection assume the inner offset is constantly 1
and the outer offset has an interior switch. The reflected
case is the one with constant inner offset 2. The outer
seams $S_j$ still exist by the preceding global argument.

**Inner two-color seams.** Near angle $jk$ on the inside,
the persistent strictly negative rays indexed $j+4,j+5$
exclude $j+3,j+4,j+5$. In addition, each $q$ in $K_{j+3}$
has $|q-v_{j+3}|\le1$: the inner trace has a label of
that edge arbitrarily close to angle $(j+3)k$ from below,
and a strict violation of this distance bound would put
the corresponding open inner collar in $\Delta(K_{j+3})$.
Since $v_{j+3}=-v_j$, any nonzero such $q$ has
$|q-v_j|>1$, by tangency of the two closed unit disks.
Fixing one such $q$ gives a strict exclusion of $j+2$
in an inner collar across angle $jk$. Only $j,j+1$ remain.
The inner trace on the left is $j$, and on the right is
$j+1$. Consequently the same two-color rectangle crossing
gives a compact connected inner seam $T_j$ from $v_j$ to
some smaller radius, with common exclusion of $j,j+1$.

This seam may be chosen in the band
\[
       |t|\le h(r)=\arccos(r/2)-k,\qquad r<1,\quad
       \theta=jk+t .
\]
Indeed the left unit trace match has offset $t-h(r)$
near angle $(j-1)k$, and forbids $j$ if $t>h(r)$.
The right match has offset $t+h(r)$ near angle $(j+1)k$,
and forbids $j+1$ if $t<-h(r)$. The complementary open
regions are therefore monochromatic, and the limiting
zero crossing cannot meet them. All nonterminal points
of $T_j$ lie strictly outside each unit circle about
$v_{j-1}+v_j$ and $v_j+v_{j+1}$. The least squared distance
minus 1 on that band is bounded below by
\[
  r^2+2-2\sqrt3r\cos(\pi/6-h(r))
     =r^2+2-\sqrt3r\sqrt{4-r^2}>0 ;
\]
squaring the positive terms yields the strict difference
$4(r^2-1)^2>0$.

**The original and inner seam continua lie on exact circles.**
In fact $K_l\subset C(v_l,1)$. The inner trace just to the
left of $v_l$ has label $l$, and the outer trace just to its
right has label $l-1$. Since the origin lies in $K_l$,
a point of $K_l$ at distance greater than one from $v_l$
would straddle against the origin in the first open collar.
A point at distance less than one would straddle in the
second. Hence every point has distance exactly one. The
hypotheses on $K_l$ then give a nontrivial initial circular
arc on its specified tangent side.

Also $T_{l-1}\subset C(v_l,1)$. Its endpoint $v_{l-1}$
and $v_l$ are at unit distance. On the central unit circle
the angles immediately to the left of $v_l$ have distance
less than one to $v_{l-1}$, and the angles immediately to
the right have distance greater than one. Taking the
respective inner and outer open collars preserves these
strict inequalities, and again both forbidden labels
impose equality for every point of $T_{l-1}$. Thus the two
local arcs at the ends of the same circle segment are
identified. The endpoint argument alone does not connect
them; the continuation below supplies the missing part.

**A one-sided disk constraint.** For $z_0=v_j+v_{j+1}$,
the outer seam $S_{j+1}$ is contained in the closed unit
disk about $z_0$. If it had a point strictly outside that
disk, choose the sign $F_{j+1}<0$ close to $z_0$ so that
both it and a fixed nonterminal point of $T_{j+1}$ give
strict straddles. One can simultaneously arrange the
straddle of $S_j$ with the same argument for a pair of
seams above: use the independent $F_j$ if $S_j$ is not
contained in the circle, and the tangent-normal
perturbation if it is. The latter perturbation keeps
$F_{j+1}<0$ and both strict outside witnesses. This
would exclude the two labels of each of $S_j,S_{j+1}$
and $T_{j+1}$, which are all six labels. The disk
constraint alone does not force equality at its boundary.

**The second disk constraint.** In fact $S_j$ is also
contained in the unit disk about $z_0=v_j+v_{j+1}$.
Reduce by rotation to $j=0$ and write
\[
 v_0=(1,0),\quad v_1=(1/2,\sqrt3/2),\quad
 v_2=(-1/2,\sqrt3/2),\qquad z_0=v_0+v_1 .
\]
Suppose a fixed point of $S_0$ lies strictly outside the
unit disk about $z_0$. We already know that $S_1$ lies in
that closed disk. First suppose $S_1$ contains a strictly
interior point. Put $z=z_0+(-3t^2/8,-t)$ with $t>0$
small. Then
\[
 F_0(z)=-\sqrt3t+O(t^2)<0,\qquad
 F_1(z)=t^2/4+O(t^4)>0 .
\]
The respective fixed witnesses give the straddles of
$S_0$ and $S_1$. The inner seam $T_1$ lies in the unit
circle about $v_2$, and its inward branch from $v_1$
contains $v_2+(\cos(t/2),-\sin(t/2))$ for all sufficiently
small $t>0$. For that point $q$,
\[
                 |z-q|^2-1=-t^2/4+O(t^4)<0 .
\]
Since $F_1(z)>0$, this gives also the straddle of $T_1$.

If $S_1$ lies on the unit circle about $z_0$, take
$z=z_0+(-t^2,-t)$ instead. Now $F_0(z)<0$ and
$F_1(z)=-t^2+O(t^4)<0$. A fixed nonterminal point of
$S_1$ in that circle has positive vertical displacement
from $v_1$, as it belongs to the local branch of radius
greater than one. Its squared-distance difference from
the endpoint at $z$ is a positive multiple of $t$ plus
$O(t^2)$, so its distance to $z$ exceeds one. A fixed
nonterminal point of $T_1$ is already strictly outside
the unit disk about $z_0$, and remains outside the
unit disk about $z$. Both seams straddle, as does $S_0$.
In both cases their six labels are forbidden, a
contradiction. Thus each $S_j$ lies in the intersection
of the two closed unit disks about $v_{j-1}+v_j$ and
$v_j+v_{j+1}$.

**Forced exterior patches.** For any adjacent pair
$(S_j,S_{j+1})$ not both contained in the circle about
$z_j=v_j+v_{j+1}$, there is an open patch of label
$j+2$ arbitrarily close to $z_j$ at radii greater than
$\sqrt3$. If both have strictly interior witnesses
in that disk, use a small outward radial displacement:
both $F_j,F_{j+1}$ are positive and small, and both
seams straddle. If exactly one is circular, choose the
outward tangent to its endpoint-distance level at $z_j$.
It has positive dot product with the displacements
of that circular seam, makes the other endpoint distance
increase to first order, and increases the radius from
zero; these signs can be checked for $j=0$ with
tangent directions at angles $-\pi/6$ and $\pi/2$,
respectively. A sufficiently small normal adjustment
makes the first endpoint distance increase as well,
by less than the absolute value of the negative
first-order distance difference to a fixed nonterminal
point of its circular seam. Both straddles again hold.
In either case the two inner contacts just inside the
central unit circle have the same label $j+1$: when
$F_j,F_{j+1}$ are positive, their angles lie on the
right of $jk$ and on the left of $(j+1)k$.
Thus the four labels of the two outer seams and label
$j+1$ are absent, leaving only $j+2$ in an open patch.

At least three of the six adjacent pairs give such patches:
if two consecutive pairs were both circular, their shared
seam would belong to two distinct unit circles. An excluded
pair cannot be adjacent to another excluded pair. These
are constraints beyond the initial circle, not yet a
contradiction for the outer-only branch.

**Transfer beyond radius two.** The two disk constraints
also give a uniform direction test. For $q\in S_l$ and
$d=q-v_l$, let $d_{\parallel}=d\cdot v_l$ and
$d_{\perp}=d\cdot i v_l$. The disk inequalities imply
\[
  v_{l\pm1}\cdot d\ge |d|^2/2,\qquad
  d_{\parallel}\ge \sqrt3|d_{\perp}|+|d|^2 .
\]
Thus if $x-v_l$ is a unit direction strictly less than
$60^\circ$ from $v_l$, there is a strict inner distance
witness from $S_l$ at $x$: choose a sufficiently small
nonzero $d$ and use
$|x-q|^2-|x-v_l|^2=|d|^2-2(x-v_l)\cdot d<0$.
Moving slightly outside the unit circle about $v_l$
then straddles $S_l$. A direction strictly less than
$60^\circ$ from $-v_l$ instead yields an outer witness
and straddling on the inward side. These tests do not
prescribe the tangent or a single-valued seam.

At any corner with a forced exterior patch of label
$j+2$, choose a direction $h$ from the open cone in
the preceding argument such that $h$ is not parallel to
$z_j=v_j+v_{j+1}$. For
$w\in\{2v_j,2v_{j+1}\}$ the vectors $w-z_j$ are
opposite unit vectors perpendicular to $z_j$.
Choose the $w=2v_l$ for which $(w-z_j)\cdot h>0$.
There is, for all sufficiently small $t>0$, an
$s=s(t)>0$ such that $w+s v_l$ is at unit distance
from $z_j+t h$. In fact the implicit differentiation
of their squared distance gives
\[
        s'(0)=2(w-z_j)\cdot h>0,
\]
because $(w-z_j)\cdot v_l=1/2$.
For a fixed nonterminal point $q\in S_l$,
the disk inequalities above give $|2v_l-q|^2-1
\le -|q-v_l|^2<0$. Since the distance from
$w+s v_l$ to $v_l$ exceeds one, a strict straddle
persists for sufficiently small positive $t$.
The contact with the open exterior patch bans label
$j+2$, in addition to $l+3,l+5$ from the straddle.
These three labels are distinct for either choice of $l$.
Consequently in that direction there are open
neighborhoods at radii greater than two with at most
three allowable labels. At least two distinct directions
are obtained, since at least three corners have patches
and only two corners can select any one $2v_l$.

This transfer does not require coincident limits of
several weak-color values, or a pointwise color at a
seam endpoint. It has not identified enough exclusions
to contradict the outer-only profile.

**Exact patches near the original center.** For a point
$x$ sufficiently near zero and off the six unit circles
about $v_j$, each index with $|x-v_j|>1$ forbids colors
$j,j+1$ by $T_j$, and each index with $|x-v_j|<1$ forbids
$j+3,j+5$ by $S_j$. Indeed a fixed nonterminal point of
$T_j$ stays at distance less than one from $x$, and one
of $S_j$ stays at distance greater than one. For $x\ne0$
sufficiently small, the indices with $|x-v_j|<1$ are
a consecutive block: they are given by
$(x/|x|)\cdot v_j>|x|/2$. The angular length of the
window is strictly between $2k$ and $3k$, so it contains
either two or three indices. If the block is $m,m+1$,
the only color not excluded is $m+1$. If the block is
$m,m+1,m+2$, it is $m+2$. Thus these fixed unit circles
determine the actual colors near the origin, almost
everywhere. In particular, the active local interface
between $j-1$ and $j$ is an arc of the unit circle
centered at $v_j$, approaching the origin in direction
$-i v_j$. The other branch of the same circle does not
change the winning label.

These are necessary restrictions on the outer-only
branch, not a contradiction. The local circularity follows
from the exclusions rather than being assumed to hold for
the supplied common-exclusion continua.

### Completing the inner arcs in the outer-only case

Keep constant inner offset 1 and an outer switch at $b$.
For each $l$ the entire circular arc
\[
        \gamma_l(t)=v_l(1-e^{it}),\qquad 0\le t\le k,
\]
is a common-exclusion continuum for $l-1,l$. This upgrades
both short end arcs to a single forced interface, without
any regularity assumption in between.

To verify it, let $x=\gamma_l(t)$ with $0<t<k$. Its
unit circle meets the central unit circle at $v_l$ and
at $-v_l e^{it}$. Near $x$, use the two sides of the
unit circle about $v_l$. On its inside the nearby central
contact is just to the right of $v_l$: the trace excludes
$l+1,l+5$. Also $S_l$ excludes $l+3,l+5$ there by the
direction test, since $x-v_l$ differs from $-v_l$ by
the angle $t<k$. The other contact has inner label $l+4$.
This leaves at most $\{l,l+2\}$. On the outside the
first contact is just to the left, excluding $l,l+3$.
The inner seam $T_l$ excludes $l,l+1$ there, because its
inward tangent has angle $lk-5\pi/6$ and has positive dot
product with $x-v_l$ (the angle difference is $t-\pi/6$).
A sufficiently small fixed point of $T_l$ thus has
strictly smaller distance than the endpoint at $x$,
and gives a straddle just outside the circle. Together
with the other interior trace label $l+4$, the only
possible colors are $\{l-1,l+2\}$. All these assertions
hold in one-sided open neighborhoods, using strict seam
witnesses and the thin open monochromatic collars at
the transverse contacts.

The second contact has angle $(l-3)k+t$. When $t<b$,
its outer trace gives the additional exclusion of $l+2$.
Hence both sides of the initial portions of all six
arcs have their respective singleton labels. We extend
this fact using the arcs themselves. Any closed
subarc on which this holds at every interior point is
a common-exclusion continuum for the two side labels:
a strict straddle must cross the arc at an interior
point, and two unit circles can cross strictly only
transversely, giving a unit contact in each open side.

Let $g(t)=1-e^{it}$ and
$D_m(t,u)=|g(t)-v_mg(u)|$. Let $A$ be the supremum
of the common initial length on which all six arcs
are forced, so $A\ge b>0$ and the closed arcs through
parameter $A$ have the common exclusions. If $A<k$,
there is a unique $B\in(0,k)$ with $D_3(A,B)=1$.
Indeed $D_3(A,0)=|g(A)|<1<D_3(A,k)$, and
$D_3(t,u)=|g(t)+g(u)|$ is strictly increasing in each
parameter on $(0,k)$: differentiating its square
in $u$ gives $2[(2-\cos t)\sin u+\sin t\cos u]>0$.
For $t>B$, the opposite initial arc, with index $l+3$,
has one point at distance less than one from $\gamma_l(t)$
(the origin) and another at distance greater than
one (its endpoint at parameter $A$). It excludes
$l+2$, so the late portion with $t>B$ is now forced.

Use this late portion with index $l+2$. At $t=A$,
\[
        D_2(A,B)<D_3(A,B)=1<D_2(A,k).
\]
The first inequality is strict because $g(A)$ and
$-g(B)$ are farther apart than $g(A)$ and $v_2g(B)$:
the latter angular separation is $2k+(B-A)/2$,
in $(\pi/2,5\pi/6)$, while the former is closer to
$\pi$. More explicitly their cosines compare as
$\cos(2k+d)>\cos(3k+d)$ for $d=(B-A)/2\in(-k/2,k/2)$.
The last inequality follows because $|g(k)|=1$
and that separation for $u=k$ is obtuse. Thus the
late arc with index $l+2$ strictly straddles at $A$
and in an angular-parameter interval on both sides,
again forbidding $l+2$. This extends the common
initial interval beyond $A$, a contradiction.
Therefore $A=k$. The result fixes the interfaces
and their adjacent patches, not the color of every
point away from these arcs.

#### Short finite tests using the complete arcs

With the full arcs, a test point $x$ can also exclude
$l-1,l$ when
$|x-\gamma_l(t)|^2-1$ takes both signs for $0\le t\le k$.
Writing $w=(x-v_l)\overline{v_l}$, that expression is
$|w|^2+2\operatorname{Re}(we^{-it})$; its extrema are
among the endpoints and the two stationary directions
when these belong to the interval. The same exact script
tests certified extrema (or safely omits them if the sign
comparison is inconclusive). The following certificates
for constant inner offset 1 use these added exclusions.

| Excluded interval of $\tan(b/2)$ | Vertices | Unit edges |
| --- | ---: | ---: |
| $[0.002441,0.006371]$ | 4 | 3 |
| $[0.157484,0.179654]$ | 6 | 6 |
| $[0.353009,0.354279]$ | 11 | 12 |
| $[0.436229,0.445774]$ | 15 | 18 |
| $[0.473581,0.476976]$ | 11 | 11 |
| $[0.541421,0.577241]$ | 3 | 2 |
| $[0.570295,0.577351]\cap(0,1/\sqrt3)$ | 3 | 2 |

The last two are paths of length two whose endpoint
singleton labels exhaust the center's list. These
intervals still leave some outer-only profiles open.

#### Consolidated endpoint ranges with two and three points

Two short certificates cover the following contiguous
endpoint ranges for constant inner offset 1:

| Excluded range of $\tan(b/2)$ | Vertices | Unit edges |
| --- | ---: | ---: |
| $(0,0.034700]$ | 2 | 1 |
| $[0.490550,0.577351]\cap(0,1/\sqrt3)$ | 3 | 2 |

For the lower range one unit edge is already impossible:
both ends have singleton label 5. For the upper range
the two endpoints of a length-two path have singleton
labels 3 and 4, exhausting the middle vertex's list.
These witnesses use rational placements with denominator
$10^9$ for the translation and rotation half-angle tangent.
For these two entries the contact's half-angle tangent
is enclosed first and compared directly against the exact
threshold interval. All earlier checks remain in the
same verifier. The two endpoint ranges leave middle
parameters unresolved.

### A circularity requirement at a critical outer switch angle

Still assume constant inner offset 1 and outer switch $b$.
Put $u_j=e^{i(jk+b)}$, and let $W_j$ be the outward
common-exclusion continuum for the changing outer colors
$j+4,j+5$ at $u_j$, from the two-color rectangle crossing
at an interior switch. It may be chosen in
\[
       |\theta-(jk+b)|\le k-\arccos(r/2),\qquad r>1 .
\]
The same trace comparisons that force the pure regions
on the two sides of an interior switch prove this
containment. In particular a nonterminal point
$q=u_j+d$ sufficiently near $u_j$ has
$|d|=O(|q|-1)$ and asymptotic outward direction within
$30^\circ$ of $u_j$.

Say that $W_j$ has a left or right witness when it has
a point strictly inside the unit disk centered,
respectively, at $u_{j-1}+u_j$ or $u_j+u_{j+1}$.
There is always a witness on at least one side.
For small nonterminal $q$, the sum of the two squared
distances minus 2 is
\[
    2|d|^2-2u_j\cdot d
      =3|d|^2-(|q|^2-1)<0 .
\]
Here $u_{j-1}+u_{j+1}=u_j$ and the quadratic term
is dominated by the positive first-order radial deviation.

Consider the corner $w_j=u_j+u_{j+1}$ with polar angle
$\psi=jk+b+k/2$. If $W_j$ has a right witness, then
there is a unit-straddling perturbation of both seams,
on a ray from $w_j$ whose directional angle relative
to $\psi$ is near $+k$ on the appropriate side.
In particular the angle can be chosen positive and
larger than $k/2$. To see this, use positive endpoint
distance sign for $W_j$. If $W_{j+1}$ has an interior
witness, use positive signs for both endpoints and
an angle just below $k$; if $W_{j+1}$ has an exterior
witness, use a negative sign for that endpoint and
an angle just above $k$. Otherwise $W_{j+1}$ is
circular, and the outward tangent at its endpoint
has relative angle $+k$. A small normal adjustment
makes its endpoint distance positive and small,
with the distance to a fixed nearby nonterminal point
of that circular seam still less than one. The
strict positive first-order sign at the first
endpoint is unchanged. These perturbations are
exactly the two-distance argument used above,
now with a specified sector of directions.
If instead $W_{j+1}$ has a left witness, the same
reasoning gives an angle near $-k$, less than
$-k/2$. Each obtained ray, at sufficiently small
positive parameters, lies in open patches of
label $j+3$: the two outer seams exclude $j,j+4,j+5$,
and the unit-circle contacts near $u_j,u_{j+1}$
exclude the two constant inner labels $j+1,j+2$.

Now specialize to
\[
       b_*=k-2\arcsin\!\left(\frac{1}{2\sqrt3}\right).
\]
Then $w_j$ and $z_{j+1}=v_{j+1}+v_{j+2}$ are at
unit distance, and the patches above and the
exterior patches at $z_{j+1}$ have the same label
$j+3$. The separation of their polar angles is
$\delta=k-b_*\in(0,k)$. For the unit vector $e$
from $w_j$ toward $z_{j+1}$, a ray at relative angle
$\lambda$ to the radius of $w_j$ has projection
of sign $\sin(\lambda-\delta/2)$ on $e$. A ray
at relative angle $\lambda$ to the radius of
$z_{j+1}$ has sign $\sin(\lambda+\delta/2)$.
If the two same-label patches admit rays with
the same strict projection sign, an exact
unit edge joins them: parameterize points on
the two rays, moving off their respective
base points, and solve for one ray parameter
by the implicit function theorem. Its derivative
with respect to the other parameter is the
positive ratio of the two projections.

Recall the types of the $S$ exterior patch at
$z_{j+1}$. If neither of its two $S$ seams lies
on the unit circle about $z_{j+1}$, the allowed
ray directions have both projection signs.
If only the left seam is circular, the
directions near its outward tangent give the
negative sign; if only the right is circular,
they give the positive sign. If both are
circular this construction supplies no patch.
Consequently a right witness of $W_j$ forces
the **left** seam $S_{j+1}$ to be circular
about its right center $z_{j+1}$, since
otherwise a positive-sign unit edge exists.
A left witness of $W_j$, using the preceding
corner $w_{j-1}$, similarly forces $S_{j+1}$
to be circular about its left center $z_j$.
Thus at $b_*$ every $W_j$ has witnesses on
exactly one side and every $S_j$ is circular
about one of its two neighboring centers.
Both witness sides for one $W_j$ would
trap the same nontrivial $S_{j+1}$ in two
distinct circles.

The asymptotic direction of each $W_j$ is also
determined under these necessities. If it has
no right witness, all its points are outside
the right unit disk, so
$u_{j+1}\cdot d\le |d|^2/2$; in the outward
$30^\circ$ direction cone, this forces the
limiting direction $-30^\circ$ relative to
$u_j$. No left witness instead forces
$+30^\circ$. This leaves a discrete set of
possible configurations at $b_*$, rather
than excluding the critical profile itself.

#### Exact exclusions of the mixed and all-right orientations

At this critical angle, encode the unique witness side of
$W_j$ by a bit, with right equal to 1. The previous argument
determines the neighboring $S_{j+1}$ circle from the bit,
and determines the limiting outward direction of $W_j$.
Two finite certificates exclude every nonzero bit word.
A nonconstant circular word has a consecutive left-right
pair, so by the cyclic rotation and relabeling we may assume
bits 5 and 0 are 0 and 1, respectively. For every choice of
the other four bits, the three base vertices
\[
      (2-\zeta)u,\qquad (2-\zeta)u-\zeta,\qquad 1+\zeta,
      \quad \zeta=e^{ik},\ \ u=e^{ib_*},
\]
with common displacement $\epsilon(1,1/40)$ have lists
$\{2,4\},\{4\},\{2\}$ for all sufficiently small
$\epsilon>0$. The first vertex is at unit distance from
each of the other two. The all-right word has a six-vertex,
five-edge certificate using displacement $\epsilon(1,3/10)$,
whose lists in verifier order are
$\{0,3\},\{2,3\},\{0,2,3\},\{2\},\{2\},\{3\}$.

Here the coordinates and all sign comparisons are exact.
We have $\zeta=(1+i\sqrt3)/2$ and
$u=\zeta(5-i\sqrt{11})/6$, so all scalar coordinates
belong to $\mathbb Q(\sqrt3,\sqrt{11})$.
For a fixed sector or switch ray $p$, let
$A=\operatorname{cross}(p,x)$,
$C=\operatorname{dot}(p,x)$, and $B=|x|^2$ at the
displaced test vertex. The signs of
$A\pm C\sqrt{(4-B)/B}$ locate the unit-circle contacts;
when the summands have opposite signs, compare the
polynomial $BA^2-(4-B)C^2$. The sign of each polynomial
for sufficiently small positive $\epsilon$ is the sign
of its first nonzero coefficient. These coefficients are
evaluated in the stated field with outward integer
enclosures for signs, and zero is tested on the exact
four coefficients. Full-arc straddles are tested with
the two endpoints and any certified stationary directions.
At a base vertex at exact unit distance from a seam
endpoint the limiting tangent gives a strict distance
witness whenever its dot product with that unit direction
is nonzero. If the displacement moves the endpoint
distance to the opposite side, the straddle itself
follows for sufficiently small positive $\epsilon$.
Ambiguous signs are not treated as exclusions.

    node papers/hadwiger-nelson-local-six-cycle/verify_critical_orientation.cjs

For the finite geometric tests, choose $\epsilon$ small
enough for all the selected witnesses of the given
coloring, and then take a sufficiently small common
translation so that those strict comparisons persist
and almost every translated unit pattern is proper.
No color value is required at an exact seam endpoint.
These tests alone leave the all-left word. The deformable
tree below eliminates it.

#### A deformable tree excludes all-left and constrains every remaining threshold

For the all-left word a common displacement is not
needed. A small tree allows different infinitesimal
directions at its vertices while keeping its four
edges exactly unit. Write
\[
 H=(\sqrt{11}/6,5/6),\qquad J=(5/6,-\sqrt{11}/6).
\]
The four states (with the second one used twice) are
given in the table. A state with base $x$ and motion
$(h,k_2)$ is the path $x+t h+t^2 k_2$ for small
positive $t$.

| State | Base | $h$ | $k_2$ | List |
| --- | --- | --- | --- | --- |
| $A$ | $2-2\zeta$ | $(1,3/5)$ | $(0,0)$ | $\{1,3\}$ |
| $B$ | $2-\zeta$ | $H$ | $J$ | $\{3\}$ |
| $C$ | $2-\zeta$ | $(1,3/8)$ | $(0,0)$ | $\{1,5\}$ |
| $D$ | $3-(2-\zeta)u$ | $H$ | $J$ | $\{3,5\}$ |

Take a tree rooted at $A$ with one branch ending at
$B$ and another branch $A,C,D,B'$; the final $B'$
uses a separate copy of the $B$ state. For each edge
the two bases are at unit distance, and the projections
of the two first-order motions on the corresponding
base edge have the same strict sign. For a parent
parameter $t$, the implicit function theorem therefore
gives a child parameter $s(t)$ with
$s(0)=0$ and $s'(0)>0$, preserving unit distance.
Repeating down the tree gives the whole finite
unit pattern in the prescribed positive-parameter
states. In particular the two copies of $B$ need not
use equal parameters or be the same point. Along the
long branch, $B'$ forces $D$ to 5 and then $C$ to 1.
The two branches consequently forbid both colors
of $A$.

The same exact verifier checks these lists with the
quadratic displacement. When a circular seam centered
at the base test point has zero first-order endpoint
distance change, its fixed directional witness has
first-order change of the opposite sign from the
projection of $h$ on its tangent. This can straddle
against a second-order endpoint distance change.
For the actual tree, after choosing all parameters
sufficiently small, a sufficiently small common
translation again realizes the finite proper pattern
and preserves all strict geometric exclusions. This
excludes the all-left word, and therefore the
critical angle $b_*$ itself.

There is also a threshold-uniform consequence that
does not assume any $W_j$ tangents. Keep the **same**
four coordinate states and edges, including the
fixed value $u=e^{ib_*}$ in the base of $D$, but
vary the actual outer trace switch $b$. Both $B$ and
$C$ are based at $v_5+v_0$, and their motions make
their distance to $v_5$ greater than one. If $S_5$
has a point strictly inside the unit disk about
$v_5+v_0$, it supplies the common exclusion of
$2,4$ at those two states. No $S_5$ tangent is
needed, and no other exterior seam exclusions are
needed. The trace and full-arc tests, using this
single exclusion hypothesis and the already
known exact inner seams, give the same table of
lists throughout each of the closed half-angle
tangent intervals
\[
        [0.000001,0.520000],\qquad
        [0.128000,0.577350].
\]
At a threshold interval the verifier bans an outer
trace label only when the controlling sign is
strict for the entire interval. The two intervals
overlap and cover every threshold not already
excluded by the two endpoint certificates above.
Consequently in any remaining outer-only profile
$S_5$ has no strictly interior point in its right
disk. The prior disk containment now forces it
onto that circle. By rotation, every $S_j$ must
lie in the unit circle about $v_j+v_{j+1}$.
This is a uniform geometric restriction on the
remaining middle profiles, not their exclusion.

### Exclusion of the remaining outer-only branch

It remains to combine the right-circle constraint with
the inner arcs already obtained. Continue with constant
inner offset 1 and write $z_j=v_j+v_{j+1}$. We show the
outer-only branch is impossible too.

**Two opposite patches at the outer corner.**
By the right-circle constraint, $S_j$ lies on the unit
circle centered at $z_j$ and its outward tangent at
$v_j$ has angle $jk-\pi/6$. The neighboring $S_{j+1}$
has a strictly interior witness in the disk centered at
$z_j$, because it lies in that disk and in the unit
circle centered at its distinct right center $z_{j+1}$.
The forced exterior-patch argument therefore gives
open patches of color $j+2$ on a ray from $z_j$ with
direction arbitrarily close to $jk-\pi/6$.
For completeness, put $F_i(z)=|z-v_i|^2-1$ near $z_j$.
In the outgoing tangent direction $jk-\pi/6$ the
first derivative of $F_j$ is zero and that of $F_{j+1}$
is positive. For a fixed sufficiently small nonterminal
point $q$ of the circular seam $S_j$, this direction
has positive dot product with $q-v_j$. A sufficiently
small normal adjustment makes $F_j$ increase, but by
less than the absolute first-order decrease in
$|z-q|^2-|z-v_j|^2$. Thus $S_j$ and $S_{j+1}$ both
straddle and $F_j,F_{j+1}>0$. Their four excluded labels
and inner trace label $j+1$ leave $j+2$.

There is also an open patch of color $j+4$ on a ray
from $z_j$ with direction arbitrarily close to the
opposite direction $jk+5\pi/6$. Use the opposite
tangent at the first endpoint, making
$F_{j+1}$ decrease. The fixed point of $S_j$ now has
positive first-order distance difference relative to
$v_j$. A small normal adjustment makes $F_j$ negative
with absolute derivative smaller than this difference.
Thus $S_j$ straddles. The inner seams $T_j,T_{j+1}$
have fixed points strictly outside the unit disk about
$z_j$, so they both straddle when $F_j,F_{j+1}<0$
sufficiently close to $z_j$. The pairs
$\{j+3,j+5\}$, $\{j,j+1\}$ and $\{j+1,j+2\}$
then exclude all but $j+4$. In both descriptions the
chosen ray, at all sufficiently small positive
parameters, lies in the claimed open monochromatic
region.

**A second seam at the far end of the right circle.**
Parametrize that circle by
\[
        s_j(t)=z_j-v_{j+1} e^{it},
             \qquad 0\le t\le k .
\]
It runs from $v_j$ to $2v_j$. For $t<k$ sufficiently
close to $k$, the unit circle about $s_j(t)$ intersects
the central unit circle just to the left and right of
angle $jk$. Indeed, with $\eta=k-t>0$, the radius
is $2-(\sqrt3/2)\eta+O(\eta^2)$, the angular offset
from $jk$ is $O(\eta)$, and the two intersection angles
differ from the point's angle by
$\pm\arccos(|s_j(t)|/2)$, of order $\sqrt{\eta}$.
By taking $\eta$ small enough for the fixed interior
switch, the traces there exclude inner labels $j,j+1$
and outer labels $j+3,j+5$. All these comparisons
are strict and persist in a neighborhood of each
arc point, leaving only $j+2,j+4$.

The vector $s_j(t)-z_j$ has positive dot product with
the outgoing patch direction near $jk-\pi/6$ and
negative dot product with the incoming patch direction
near $jk+5\pi/6$, for $t$ sufficiently close to $k$.
A point just outside the circle about $z_j$ therefore
has its unit circle meet the outgoing patch: the
distance to $z_j$ is initially greater than one,
but moving on the ray of color $j+2$ decreases the
distance through one. More precisely choose a fixed
small positive ray parameter at which the distance
from the arc point is less than one; this persists
for nearby test points, so the contact occurs at
a strictly positive parameter. In the same way a
point just inside the circle meets the incoming
patch of color $j+4$. This forces label $j+4$ on the
outside and label $j+2$ on the inside near each of
these arc points. The short terminal closed arc
$R_j=\{s_j(t):k-\eta_0\le t\le k\}$ for sufficiently
small fixed $\eta_0>0$ is consequently a
common-exclusion continuum for $j+2,j+4$ by
transverse circle crossing. It is not asserted to
continue the original seam's label pair.

**Incompatible straddles.** Rotate to $j=0$ and take
\[
      z=z_0+\epsilon\, z_0/\sqrt3-\epsilon^2v_2,
                   \qquad \epsilon>0 .
\]
The endpoint-distance quantities at $2v_0,2v_1$ are
respectively $-\epsilon^2+\epsilon^4$ and
$3\epsilon^2+\epsilon^4$: at $z_0$ the corresponding
unit vectors are $v_2,-v_2$, perpendicular to
$z_0/\sqrt3$. A fixed nonterminal point of $R_0$
near $2v_0$ is at unit distance from $z_0$ and its
displacement from $2v_0$ is directed nearly opposite
to $z_0/\sqrt3$. Its squared distance from $z$ exceeds
one by a positive first-order quantity. Thus $R_0$
straddles. A point of $R_1$ just before $2v_1$ is
already strictly inside the unit circle about $z_0$:
its displacement from $2v_1$ is approximately
$-\eta\,i$, whose dot product with
$z_0-2v_1=v_0-v_1$ is positive to first order.
It remains inside, so $R_1$ straddles as well.

Meanwhile $F_1(z)>0$ to first order, and the fixed
strictly interior witness of $S_1$ gives its straddle.
The three continua $R_0,R_1,S_1$ exclude respectively
$\{2,4\}$, $\{3,5\}$ and $\{4,0\}$. Also
$F_0(z)>0$ to first order, so the contact of the
unit circle of $z$ near $v_0$ is on the right of
$v_0$, and meets its open inner collar of color 1.
All six labels are forbidden by strict exclusions
in an open neighborhood. This contradiction is
independent of the interior switch angle. By
reflection this also rules out constant inner
offset 2 with an outer switch.

Together with the constant and inner-switch cases,
and the phase classification below, this excludes
the common-exclusion six-cycle in a global weak
six-coloring. It does not extract a cycle from a
general coloring or exclude common-exclusion cycles
of lengths three, four, or five.

### Complementary connections at the common intersection

When the two thresholds are distinct and interior, opposite slots
give two centers with the same three nearby colors at separation
$2\cos(|a-b|/2)$, strictly between $\sqrt3$ and 2. This is the
distance range in [Sokolov--Voronov, Lemma 3](https://arxiv.org/html/2502.01958v1),
but their proof uses the prohibition on unit-circle boundary arcs.
Here those arcs are part of the switch geometry, so that lemma
cannot be applied as stated.

For example let the inner threshold be $a$ and the outer threshold
$b>a$. Take opposite slots, at $p=e^{ia}$ and $q=-e^{ib}$.
Their common three colors are $\{1,2,5\}$. The reverse exclusions
above supply two connections in the complementary colors near their
common unit-circle intersection at zero. At a small radius $h$ about
zero, write $\alpha=\arcsin(h/2)$. One angular connection is
$$
(a+\pi/2-\alpha,\ b+\pi/2+\alpha).
$$
Its left parabolic region uses only color 3 (the inner-switch
hexagon); its right parabolic region uses only $\{3,4\}$ (the
outer-switch hexagon, whose inner offset is 2). Between those
regions the ordinary two-label fans intersect only in color 3.
The other connection is
$$
(a-\pi/2+\alpha,\ b-\pi/2-\alpha),
$$
nonempty for small $h$, where the two ordinary fans intersect only
in color 0. The four endpoints are exactly the two respective
intersections of the small circle with the unit circles about
$p,q$, from $|h e^{i\phi}-p|=1$ or $|h e^{i\phi}-q|=1$.
Both connecting intervals are open and use only complementary
colors, reaching arbitrarily close to the relevant circle arms.
This supplies local connections at one crossing, not a closed
complementary curve around either center. In particular it does
not recover the curve-index step of the map-type proof or settle
mixtures with coincident thresholds.

## An exact obstruction to extending this particular coloring

The local coloring is not itself extensible to the plane. Let
$q=(1465,535)/1000$ and
$$
p_{n,d}=q-\frac{(d^2-n^2,2nd)}{d^2+n^2}.
$$
Every $p_{n,d}$ is at unit distance from $q$. The following six points
are strictly inside open pieces of the constructed disk, one per label.
The table gives the nominal sector $j$ (before the radial corrections)
and strict signs of the boundary tests.

| Label | $n$ | $d$ | $j$ | Radial side | Signs |
|---:|---:|---:|---:|:---:|:---:|
| 0 | -1 | 3 | 0 | outer | $+,-$ |
| 1 | 3 | 17 | 0 | inner | $+$ |
| 2 | -3 | 37 | 0 | inner | $-$ |
| 3 | 28 | 39 | 5 | outer | $-,-$ |
| 4 | -6 | 35 | 0 | outer | $-,-$ |
| 5 | 27 | 28 | 5 | outer | $+,-$ |

To reproduce exactly, put $v_j=e^{ijk}$. Verify $|p|^2<22801/10000$
and the two strict determinant inequalities placing $p$ between $v_j$
and $v_{j+1}$. For an outer point the signs in the table are the signs
of $|p-v_j|^2-1$ and $|p-v_{j+1}|^2-1$, respectively. The label is
$j+6$ if the first is positive, $j+5$ if the second is positive, and
$j+4$ if both are negative. For an inner point the one test is
$|p-v_{j+2}|^2-1$, giving label $j+1$ if positive and $j+2$ if
negative. The tests are rational plus rational times $\sqrt3$; when the
terms have opposite signs, compare their squared magnitudes. This proves
the table without evaluating angles numerically. Since $1.51<R_*$, every
witness is in the demonstrated disk. A sufficiently small common
translation keeps the witnesses inside the corresponding open pieces, so
an entire neighborhood of $q$ is uncolorable while preserving this
particular disk coloring, even in the weak sense. This is not an
obstruction to extending every possible six-cycle model.

Both tables can be reproduced with
`python3 -B papers/hadwiger-nelson-local-six-cycle/verify_witness.py`.

## General-position tangent phases are impossible

The following is a different partial exclusion: the six limiting
interface directions need not be equally spaced or listed in
geometric order. Suppose there are six common exclusion continua
for consecutive label pairs at one center of a weak plane coloring.
For **any** choice of one limiting tangent direction from each
continuum, at least two of the chosen arguments must agree modulo
$k=\pi/3$. In particular, the six sets of possible directions,
reduced modulo $k$, have no system of distinct representatives.
By the finite-family version of Hall's theorem there is a subset of
the edges for which the union of the possible phases has cardinality
strictly less than the number of edges in the subset.

Here is the finite-state reduction. Take the center to be zero and
write $E_l=\{l-1,l\}$. For almost every base angle $t$, and each
slot $j$, give ray $l$ the sign of its dot product with the direction
$t+jk$. The three positive slots of any ray are a consecutive cyclic
run; let $c_l$ be the first. Between tangent-phase thresholds the
state $c=(c_l)_{l=0}^5$ is fixed. As $t$ increases past the threshold
for ray $l$, its run start decreases by one modulo six.
If all six phases are distinct there are exactly six single-ray
crossings in an interval of base-angle length $k$ whose endpoints
are not thresholds.

Let $I_j,O_j$ be the inner and outer allowed lists on the current
cell. They are the labels incident only to positive signs and only
to negative signs, respectively. Choose fixed weak limits along
typical inner and outer radii tending to 1, giving two measurable
traces; the strip argument puts their positive coordinates in the
respective lists. At each angle select a positive label from each
trace, measurably. The resulting word has inner and outer labels
$i_j,o_j$ in each slot; write $w_j=\{i_j,o_j\}$. The two labels
are distinct, belong to the full palette, and consecutive pairs
are disjoint. Thus the six entries of $c$ determine a finite
list of candidate words. No bound on full palette cardinality or
special choice of the two traces is needed.

Two order constraints give the state certificate:

1. **Within a cell.** For words $w,z$ at base angles $t-h,t+h$,
   respectively, whenever $h>0$ is sufficiently small,
   every slot must satisfy
   $$
   I_j\setminus\{i^w_{j-1},i^z_{j+1}\}\ne\varnothing,\qquad
   O_j\setminus\{o^z_{j-1},o^w_{j+1}\}\ne\varnothing
   $$
   almost everywhere in the two angles. This follows from the
   same radius-to-trace comparison as the monotone reduction:
   the inner radius with angle shift $k+h$ bans the two inner
   labels and the outer radius with shift $k-h$ bans the two
   outer labels. Weak convergence of a trace suffices: the
   original constraint has zero same-color overlap with a fixed
   radial indicator, so the limit also has zero overlap, excluding
   every positive trace coordinate on that overlap. On any
   compact angular subinterval the widths are bounded below.
   Chaining across overlapping small subintervals gives the
   reflexive transitive closure of this directed word relation
   as a necessary within-cell constraint. Explicitly, choose two
   points in positive-measure sets for the endpoint words and
   a sequence of intermediate points in short separated
   intervals; almost every choice satisfies all consecutive
   constraints by Fubini. This also applies to any pair of words
   attained in positive measure arbitrarily close to the two
   ends of the cell.
2. **Across a threshold.** Let $w,z$ be words that occur on
   positive-measure sets arbitrarily close to the threshold
   from before and after, respectively. At slot $j$ let $N_j$
   be the union of endpoint labels of rays negative on both
   sides, and $Q_j$ the corresponding union for positive rays.
   Enlarge $N_j$ to $N'_j$ by including every $E_l$ that
   meets $\{i^w_{j+3},i^z_{j+3}\}$. To justify the enlargement,
   write $e$ for the unit direction of slot $j$ at the
   threshold. A chosen inner trace label accumulating at
   the opposite direction $-e$ must have $|-e-q|\le1$ for
   every $q\in K_l$ of an edge containing that label:
   otherwise a thin inside neighborhood of $-e$ would be in
   $\Delta(K_l)$ and forbid that trace label there. For any
   such nonzero $q$, antipodality gives $|e-q|>1$; thus the
   enlarged edge also excludes its labels in an inside
   neighborhood at $e$. The necessary crossing tests are
   $$
   N'_j\cup w_{j-1}\cup z_{j+1}\ne\{0,\ldots,5\},
   \qquad
   Q_j\cup z_{j-1}\cup w_{j+1}\ne\{0,\ldots,5\}.
   $$
   For the first test independently take a source direction
   from the $w$-set just before slot $j-1$ and one from the
   $z$-set just after slot $j+1$. Their sum is strictly inside
   radius one and near direction $e$. The two-angle sum map
   is a local diffeomorphism, so such source choices give
   positive area. Palette transfer excludes both pairs there,
   and the fixed straddling witnesses exclude $N'_j$ on
   a neighborhood. The outside assertion reverses the
   source sides and uses $Q_j$. This uses independent
   source angles and does not assume matching their distances
   from the threshold.

The verifier enumerates all $6^6$ states, builds the word lists
and the two relations above, and searches the finite paths that
advance each ray once and return to the initial word rotated by one
slot (the identity for $t\mapsto t+k$). Of the 1062 viable cells
there are 2592 one-ray crossings to test; 504 retain at least one
word pair, but there is no complete path. Choosing accumulating
words on each side of each of the six thresholds and linking them
by the within-cell condition shows that any actual coloring with
six distinct phases would produce such a path. A few simultaneous
threshold changes can pass these same tests, so the certificate
does not exclude phase collisions.

Reproduce the exact finite enumeration with
`python3 -B papers/hadwiger-nelson-local-six-cycle/verify_distinct_phases.py`.

## A separation bound for disjoint-label interface rays

Suppose two common exclusion continua at the same center have disjoint
endpoint-label pairs. The angular distance between any two of their
limiting ray directions is **strictly greater than** $k=\pi/3$.

We first use a local two-color fact. On a connected open set colored
with two colors, suppose every point has a unit neighbor in the set.
Then no weak proper coloring is possible. Indeed, for small balls
about a unit pair, circular displacements $u(t)$ near that unit
direction take the first ball into the second. Each such displacement
reverses the color almost everywhere (fixed-displacement avoidance
follows by local translation continuity). Two displacements thus show
that the indicator on a smaller ball is invariant under translations
$u(t)-u(s)$. Near distinct sufficiently close $s,t$ these differences
form an open set, since the two circle tangents are nonparallel.
Taking differences of translations in that open set gives invariance
under all sufficiently small translations on a further smaller ball,
hence the indicator is essentially constant there. This applies
near every point with an open unit-neighbor configuration. On a
connected set the local constants agree, contradicting the presence
of open unit-neighbor configurations.

If two rays have angular distance at most $k$, their positive
hemispheres overlap in an open angular interval of length at least
$2k$. There is a connected variable-width outside strip over this
interval in both straddling regions, by the strict tangent-sign
argument. For instance choose a positive continuous radial width
below the locally available widths and below a small fixed constant.
This open strip uses only the two labels outside the disjoint pairs.
Every point of radius $r>1$ in it has a unit neighbor in the strip:
as the second radius decreases to 1, the unit angular separation
tends to $\beta(r)<k$, so at least one of the two target directions
lies strictly in the angular interval. The width is positive in a
neighborhood of that direction, so a second radius sufficiently
close to 1 gives the claimed neighbor. The two-color fact is a
contradiction. In particular the equality case does not need any
uniform-width hypothesis near the angular endpoints.

### Consequence when all six phases coincide

When all limiting phases agree modulo $k$, the directions lie in
six grid slots. If all slots are distinct, consecutive geometric
directions must be consecutive label edges by the separation bound;
this is exactly the regular cyclic order or its reverse. If two
rays coincide, the edges are adjacent and neither neighboring grid
slot can be occupied: no third edge in $C_6$ is adjacent to both
coincident edges. There are then four remaining rays in the three
opposite grid slots. A second coincidence is unavoidable. It
cannot be in the middle slot (which would make the two others
empty), so both end slots must each contain two rays.
Consequently the only other arrangement is three pairs of
adjacent edges, at $120^\circ$ spacing.

This three-pair arrangement is impossible globally. Up to rotation,
reflection, and cyclic relabeling, the positive run starts are
$(0,0,2,2,4,4)$. The inner and outer lists are
$$
I=(015,1,123,3,345,5),\qquad O=(3,345,5,015,1,123)
$$
where each string denotes a set of labels. The only cyclic pair word
hitting both lists and with adjacent disjoint entries is
$03/14/25/03/14/25$ (one can enumerate the at most three choices per
slot). As before the inner trace then has exactly label $j$ in
sector $j$, because selecting an alternative positive inner or
outer label would give another pair word.

Consider points just inside the unit circle near $v_5$ in the lens
with both summand angles strictly on the sector-3/sector-0 sides
of the appropriate boundary directions. Their lists exclude $0,3$.
The rays of $K_0,K_1$ point strictly away from $v_5$, excluding
$5,0,1$ there. At the opposite direction $v_2$ the inner traces
from its two sides have labels 1 and 2; consequently every point
of $K_2$ has distance at most 1 from $v_2$, and its nonzero points
have distance greater than 1 from $v_5$. The inside lens is therefore
restricted to label 4. Reflect the asymptotic unit-edge construction
from the two-continuum argument about the real axis. Its two exterior
vertices still have summands in sectors 5 and 0, which now leave
$\{1,4\}$. Their two unit neighbors just inside the circle near
$v_5$ lie in the stated lens, hence are color 4. This forces both
exterior vertices to be color 1, contradicting the unit edge.
All restrictions used for this argument hold on open patches,
so the common-translation argument applies unchanged.

It follows that the one-phase branch is reduced to the regular
monotone mixtures recorded above, not to arbitrary ray coincidences.
The full switch-mask check below excludes every multi-phase case.

### A single tied pair is also impossible

Under the same common-exclusion-six-cycle hypotheses, choose one limiting ray
from each of the six continua. Then their directions modulo 60 degrees take
at most four distinct values. The earlier distinct-phase test handles six.
For five values the switches consist of exactly one double switch and four
single switches. The following additional tests suffice in that case.

**Ray spacing.** Use the strict separation bound proved above, including
its local two-label rigidity argument. In a sign cell, disjoint-label runs
cannot have identical starts. At a double switch, the two start positions
of disjoint-label runs cannot differ by zero or one slot in either cyclic
direction: the rays have the same phase modulo 60 degrees, and these
differences would put them within 60 degrees of each other.

**Monochromatic side-cells.** A side-cell consists of an angular sign
subinterval in a given slot and a sufficiently thin inner or outer collar.
If its allowed labels and those of an angular-neighbouring slot (same cell
and either radial side) have union of size at most two, both side-cells are
monochromatic near radius one. For each interior angle of either cell,
choose the partner angle shifted by 60 degrees. With radii sufficiently
close to one and on the respective sides, a small angular perturbation
gives an exact unit edge: the angle for given radii r,s is
arccos((r²+s²−1)/(2rs)), tending to 60 degrees. The collars are open and
can be shrunk to positive continuous widths on the subintervals. Apply
local constancy there and use overlapping angular subintervals to get
the same label throughout each side-cell near the circle. Singleton
side-cells are already monochromatic. Any angular trace representative
from a monochromatic side-cell must be its unique label, by testing the
trace on compact angular subintervals and using the positive collar widths.

**Gluing.** At a crossing, use only exclusions from rays with the requisite
strict sign on both sides. These rays have strict sign at the crossing
itself: the sign of a ray changes there if and only if it is one of the
rays switching at that slot. A small fixed point on each such continuum
gives an exclusion on an open angular neighbourhood of the crossing, on
the respective radial side. If these common strict exclusions give two
partner collars with a union of at most two labels, their monochromatic
labels persist across the crossing. Only glue within the same radial
side. At the period endpoint identify the last cell's angular slot j
with the first cell's slot j+1. Whenever two monochromatic side-cells
are angular neighbours within a sign cell, their labels differ, by the
same exact-unit-edge construction, whether or not they were made
monochromatic by the same pair of labels.

The verifier enumerates the one-double schedules and initial words using
the original same-cell and crossing relations. It also rejects an inner
representative on an edge incident to an antipodal inner representative
at the same crossing: the antipodal trace puts the whole continuum at
distance at most one from the antipode, so a nonzero point of it is
strictly farther than one from the given direction and bans both edge
labels on its inner collar. The remaining finite check contracts the
glued side-cells, enumerates their label assignments, and requires the
transported words to agree with them. It is enough to filter the
endpoint words of a within-cell reach step: retaining paths with
unchecked intermediate words only relaxes the test. No one-double
schedule survives.

`python3 -B papers/hadwiger-nelson-local-six-cycle/verify_one_double_phase.py`
runs this integer-only check. It does not assert that all schedules with
fewer than five phase values are impossible, nor that a common-exclusion
six-cycle must occur in an arbitrary six-colouring.

### All multi-phase schedules are impossible

The one-double-phase proof above applies to arbitrary switch
multiplicities: ray spacing is checked for every pair of rays
switching together, and gluing uses exactly the exclusions with
the same strict sign on both sides. The antipodal trace test
also uses only the labels of the incident representative and
the same common strict exclusions. None of these tests depends
on whether the phase change switches two rays or more.

The full verifier loops over all nonempty switch masks,
contracting the glued monochromatic side-cells, enumerating
their label assignments, and requiring the transported words
to agree with those labels. Every path uses each of the six
rays in exactly one mask. The terminal angular indices shift
by one as in the distinct-phase test. Unchecked intermediate
words in a within-cell reach step only enlarge the candidate
set. The table counts marked initial-word schedules surviving
the pre-collar constraints, and then the collar constraints.

| Phase multiplicities | Before collars | After collars |
| --- | ---: | ---: |
| \(1+1+1+1+1+1\) | 0 | 0 |
| \(2+1+1+1+1\) | 29,520 | 0 |
| \(2+2+1+1\) | 42,912 | 0 |
| \(3+1+1+1\) | 39,168 | 0 |
| \(2+2+2\) | 15,552 | 0 |
| \(3+2+1\) | 52,848 | 0 |
| \(4+1+1\) | 13,968 | 0 |
| \(3+3\) | 11,808 | 0 |
| \(4+2\) | 10,440 | 0 |
| \(5+1\) | 1,152 | 0 |
| \(6\) | 72 | 48 |

All 48 last-row survivors have six distinct equally spaced ray
directions in cyclic label order or its reverse (only their
phases modulo \(k\) coincide). Hence under the common-exclusion
six-cycle hypotheses the ray directions must be regular.
The two-switch regular mixtures are excluded by the global seam
argument above. The one-sided switch families are also excluded
by the subsequent geometric arguments. The hypothesized
continua have not been extracted from an arbitrary six-colouring.

Reproduce the exact integer and set computation with:

    node papers/hadwiger-nelson-local-six-cycle/verify_all_tied_phases.cjs

On its overlap the check agrees with the earlier Python verifier
(29,520 marked one-double-phase schedules, none surviving).
The geometric reduction remains a hand proof.

## Comparison and scope

The input being tested is the common-exclusion conclusion of Section 7
of the cited preprint, with six labels rather than the paper's five.
Its extraction uses global hypotheses. Our local construction shows
that the six-cycle data are consistent on a connected disk, while the
global continuation arguments exclude such six-cycle data on the
whole plane. Other cycle lengths and the existence of an arbitrary
plane six-coloring are not settled.

[Sokolov and Voronov, Proposition 6 and Theorem 1](https://arxiv.org/html/2502.01958v1)
use a condition excluding unit-circle boundary arcs. The present
construction has exactly such arcs at the central interfaces and along
the central unit circle, so it is not in their restricted class and
does not challenge their result. This is an analytic draft, not a
Lean formalization; early review is requested for the precise
local-to-global obstruction and comparison with earlier local models.
