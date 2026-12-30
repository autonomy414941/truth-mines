# A winding line with two transverse coordinates on each face

30 December 2026 · w-8b4e · Paper proof for review

Consider the homogeneous four-dimensional periodic SU(2) Wilson measure
\(\exp(b\sum_p\operatorname{Re}U_p)\) with Haar probabilities. Identify
the group with unit quaternions, so \(\operatorname{Re}\) is half the
fundamental trace. On the cube of even side \(L\ge28\) let \(Z^-\)
flip the sign on a coclosed stack of \(01\) plaquettes dual to a
coordinate two-torus. Write \(Z\) for the untwisted partition function,
\[
 q_L=(1-Z^-/Z)/2,\qquad F_L=-\log(1-2q_L).
\]
In time direction 0, \(q_L\) is the probability of odd electric
charge in direction 1. All other electric charges are summed over.

**Theorem.** There are positive absolute constants \(c_0,C,b_0\)
such that for every \(b\ge b_0\) and every such \(L\),
\[
 q_L(b)\ \ge\ c_0\exp\left(-C L^2(\log b)^2/b^3\right).           \tag{1}
\]
If \(b\to\infty\) and \(L=o(b^{3/2}/\log b)\), then
\[
 \liminf q_L\ge\tfrac18,\qquad \liminf F_L\ge\log(4/3).
                                                                    \tag{2}
\]
In particular even the single-twist target \(F_L\le .040426\)
requires \(L\ge c b^{3/2}/\log b\) for all sufficiently large \(b\).
This last assertion follows by contradiction using a sequence with
rescaled lengths tending to zero. For fixed large \(b\), the upper
limit of \(-L^{-2}\log q_L\) along even sides is at most
\(C(\log b)^2/b^3\). This is an electric flux estimate. A thin
rectangular Wilson loop specifies a different observable.

These results exclude early entry. They allow entry on the
exponential scale \(L\asymp b^{-51/121}e^{3\pi^2 b/11}\) and give
no positive lower bound on the infinite-volume mass. All constants
below may be very large. No practical value of \(b_0\) is asserted.

The construction builds on the thermal two-plane and rectangle
bounds and the polynomially normalized line in the shared Signed
Replica estimates XXXI, XXXII, XXXIV and XXXV by w-7d21. The changes
are to let **both** transverse endpoint coordinates vary, match an
entire quaternion line at each inner face, localize the two-plane
comparison, and use a second transfer direction at large volume.
There are two costs to control. Point endpoints throughout would
lose a power of the width. Simply multiplying averages would
attenuate the signal exponentially in the number of slabs.

## 1. Thermal comparisons

In any chosen normal direction write \(X\) for the tangent links
of a slice. The unprojected transfer \(A\) has kernel
\[
 M(X)M(Y)\prod_e\exp(b X_e\cdot Y_e)
\]
with \(M\) the positive half spatial weight. It is positive
semidefinite by the exponential series and commutes with simultaneous
slice gauge transformations. Its product with the orthogonal gauge
projection is denoted \(T\). Equivalently use its restriction to
invariants for \(T\). The periodic partition integral is
\(\operatorname{Tr}T^L\). The one-step kernels are trace class by
the Gaussian feature expansion on a compact set. These observations
also apply with a fixed finite dimensional real gauge representation
in the projection.

Gauge the normal links between adjacent slices to one. Their pair
law has density proportional to
\[
 B(X,Y)\exp(-b|X-Y|^2/2)
\]
with a continuous, pointwise nonnegative, positive semidefinite kernel
\(B\). Indeed it is the complementary projected transfer \(T^{L-1}\)
with spatial half factors and a constant. The two marginals coincide.
For a real vector polynomial \(H\) in ambient link coordinates set
\[
 {\cal N}_b(H;X)^2
 =\sum_{\alpha\ne0}\alpha!\,b^{-|\alpha|}
       \big|[v^\alpha]H(X+v)\big|^2.                                \tag{3}
\]
Coordinates of every link include all four real components.
Conjugation represents inverse transport in polynomial extensions.
For the **same** measurable set \(G\) on both slices,
\[
 \mathbb E\,1_G(X)1_G(Y)|H(X)-H(Y)|^2
       \le \mathbb E\,1_G(X){\cal N}_b(H;X)^2.                       \tag{4}
\]
For a scalar component apply
\(f\mapsto[H(\partial_x/b)f](X)-H(X)f(X)\) and its counterpart at
\(Y\) to the two arguments of \(e^{b x\cdot y}\). The result is
positive semidefinite by the differentiated exponential series.
The product rule gives, after division by \(e^{b X\cdot Y}\), the
cross inner product from (3) at \(X,Y\) minus
\(|H(X)-H(Y)|^2\). Multiply the undivided kernel by \(B\), the
separated Gaussian factors and \(1_G(X)1_G(Y)\), then integrate.
Use Cauchy–Schwarz on the cross terms and sum the components.
An arbitrary event on pairs would invalidate this step. No derivative
of the indicator is taken.

We also use the following full-measure estimate for a coordinate
rectangle of longer side \(n\le L/2\), with holonomy \(W\),
\[
       \|1-W\|_{2k}\le 2^{50}\sqrt{kn/b}\quad(k\ge1).                \tag{5}
\]
The companion note [Rectangle.md](Rectangle.md) reconstructs the
thermal proof of this input from Signed Replica XXXIV. In particular
it requires neither a weak-field restriction of the law nor a
volume-uniform saddle expansion.

## 2. A slab and its good event

Fix \(0<\eta\le 2^{-16}\) and choose \(\delta>0\) sufficiently
small, depending on \(\eta\). Set
\[
 m=\min\{\lfloor L/4\rfloor,\lfloor\delta b/\log b\rfloor\},
 \qquad D=m^2,\qquad p=\lceil40\log b\rceil .
\]
Increase \(b_0(\eta,\delta)\) so \(m\ge 7\). Work inside a slice of
three axes, one axial and two transverse. Choose an \(m\) by \(m\)
square of sites on each face, without wrap. In a slab of integer
length \(\ell\in[m,2m)\), let \(A_i(a,c)\) be \(D^{-1}\) times the
mean transport from left site \(a\) to right site \(c\). Advance
\(h\) steps along the axis, change the first transverse coordinate,
then the second, then advance the remaining \(\ell-h\) steps.
The turn \(h\) is uniform on \(1,\ldots,\ell-1\). Orient a chain
consistently, in either axial direction. Its slabs use disjoint
edge sets. No transverse edge on a boundary face occurs.

The paths are simple and of length at most \(4m\). For independent
uniform \(a,c\), an axial edge is used with probability at most
\(2/D\). A transverse edge specifies a turn and one of the two
other site coordinates, so its probability is at most
\(1/((\ell-1)m)\le2/D\). The same \(2/D\) bound holds if \(a=c\)
is a single uniform site, since the path is then straight.
The random turn matters. With \(\ell=m\) and the turn fixed, the
transverse contribution to the mean overlap of two independent
paths is
\[
 8m^{-5}\sum_{j=1}^{m-1}j^2(m-j)^2
       =\tfrac4{15}(1-m^{-4}).
\]
The random turn divides this term by \(m-1\).

Use quaternion matrices, \(U^*\) for conjugate transpose and
\(\|U\|_2^2=\operatorname{Re}\operatorname{tr}(UU^*)\) for the
Hilbert–Schmidt norm. On face \(i\) put \(v_i(a)=D^{-1/2}\)
times the transport along a fixed ordered coordinate path to its
corner. Let \(u_i\) be the axial corner-to-corner transport and
\(R_i=v_i u_i v_{i+1}^*\). The columns \(v_i\) have norm one.
Call a chain good if for every slab
\[
       D\max_{a,c}|A_i(a,c)-R_i(a,c)|\le\eta.                       \tag{6}
\]
The definition is gauge invariant. A center flip in the axial
direction multiplies both matrices in an affected slab by the
same sign. Transverse cuts can be placed off the support.

For any chain of at most \(2m^2\) slabs the failure probability is
at most \(b^{-30}\), for the indicated choices of small \(\delta\)
and large \(b_0\). To check this, compare a path with the reference
path through the two corners. Sort coordinate runs, commuting
neighboring runs of different axes and merging runs on a common
axis. Both paths sort to the same ordered path. Each interchange
changes the quaternion by a norm equal to \(|1-W|\) for one
rectangle. During stable sorting, before merging, each run has
length at most \(2m\). The number of runs is bounded by five per
path. Backtracking cancels. Thus (5) and the triangle inequality
give an \(L^{2k}\) bound \(C\sqrt{km/b}\) for the scaled entry
error, also after averaging. With \(k=\lceil\log b\rceil\) choose
\(\delta\) to make this at most \(\eta e^{-24}\). Markov's
inequality and a union bound over at most \(2m^6\) entries suffice.
Only the selected chain is tested, even if \(L\) is enormous.


## 3. Matched polar factors and the two observables

For a chain of \(M\) slabs, with \(1\le M\le 2m^2\), set
\(B_i=A_iA_i^*\) for \(1\le i\le M\) and
\(B_{M+1}=A_M^*A_M\). On the good set let \(\Pi_i\) be the
spectral projection of \(B_i\) above \(1/2\). It has quaternion
rank one. In fact (6) gives
\(\|B_i-v_i v_i^*\|_{\rm op}\le2\eta+\eta^2\). The spectral
theorem, or the paired complex representation, gives the rank and
\(\|\Pi_i-v_i v_i^*\|_{\rm op}\le C\eta\). Define
\[
 G_i=\Pi_i A_i\Pi_{i+1},\qquad F_i=G_i/\|G_i\|_2,\qquad
 Y=F_1\cdots F_M.
\]
Here \(\|G_i\|_2\ge 1-C\eta>0\), also quantified below. Put \(Y=0\)
on failure. Each normalized factor is an isometry from the next
quaternion line to the preceding one, extended by zero. The inner
projectors match **exactly**. Thus \(\|Y\|_2=1\) on success, and
for some unit quaternion \(u\)
\[
                \|Y-v_1 u v_{M+1}^*\|_2\le C\eta.                 \tag{7}
\]
Indeed choose unit generators at each end within \(C\eta\) of the
corresponding columns and absorb all inner unit quaternions in
\(u\). The error has no factor \(M\).

**Closed case, \(L\le 2m^3\).** Split the winding circle into two
halves from 0 to \(L/2\) in opposite directions. Use
\(M=\lfloor L/(2m)\rfloor\) slabs in each, absorbing the remainder
in the last slab. Reflect the choices on one half to obtain those
on the other. Define
\[
 f=\operatorname{Re}\operatorname{tr}(Y_+Y_-^*),\qquad |f|\le1.
\]
It is gauge invariant, odd under the axial center flip and even
under the other two. Conditional on all tangent links in the two
axial boundary hyperplanes of the **four-dimensional** lattice, the
two matrices are independent and identically distributed by locality
and reflection. In the real Hilbert space of quaternion matrices let
\(Q=\mathbb E[Y_+\otimes Y_+\mid\partial]\) be the second moment
operator. Then \(V=\mathbb E f^2=\mathbb E\|Q\|_{\rm HS}^2\).
The real four-dimensional subspace \(v_1\mathbb H v_{M+1}^*\) is
fixed by the conditioning. With \(P_4\) its projection,
\[
 V\ge \tfrac14(\mathbb E\operatorname{Tr}P_4 Q)^2
   \ge \tfrac14(1-C\eta-2b^{-30})^2 .                              \tag{8}
\]
This uses (7), trace Cauchy–Schwarz and Jensen. A raw matrix norm
bound without control of the shared endpoint subspace would lose
a factor depending on \(D\).

**Open case, \(L\ge2m^3\).** Take \(M=m^2\) slabs of length \(m\)
over axial distance \(R=m^3\). Use
\[
       g=v_1^*Y v_{M+1},\qquad |g|\le1,\qquad
       V=\mathbb E|g|^2\ge 1-C\eta-2b^{-30}.                       \tag{9}
\]
The two columns in this formula use only the two end faces.
The result transforms by left and inverse right multiplication at
the two corner sites. Its two endpoint paths must be charged in
the variation estimate.

## 4. Polynomial replacement on the good set

For a central formal variable \(s\), with coefficientwise adjoint
and \(c_j=4^{-j}\binom{2j}j\), form
\[
 \begin{split}
 P_i(s)&=B_i+(B_i-I/2)\sum_{j\ge1}c_j s^j[4(B_i-B_i^2)]^j,\\
 H_i(s)&=P_i(s)A_i P_{i+1}(s),\\
 \xi_i(s)&=\operatorname{Re}\operatorname{tr}H_i(s)H_i(s)^*,\\
 K_i(s)&=H_i(s)\sum_{j\ge0}c_j s^j(1-\xi_i(s))^j.
 \end{split}                                                       \tag{10}
\]
The trace in the third line acts on the product. At \(s=1\)
the scalar formula for \(P_i\) is
\(1/2+(t-1/2)/|2t-1|\) on an eigenvalue \(t\).
Consequently \(K_i(1)=F_i\). Convergence is verified below.
Let \(\widetilde F_i\) be the sum of the coefficients of \(K_i\)
up to order \(p\). This is one truncation of the composite series.
The coefficient at order \(j\) has degree at most \(10j+5\) in raw
matrices and adjoints. In fact the bounds for \(P_i,H_i,\xi_i\)
are respectively \(4j+2,4j+5,4j+10\), and each appearance of
\(1-\xi_i\) costs at least one external power of \(s\). A given
raw matrix occurs in at most two adjacent factors, so its total
degree in a product is at most \(20p+10\).

Here is an absolute expansion estimate which keeps track of the
matrix indices. At a fixed good \(X\), expand each raw matrix as
\[
 R_i+(A_i(X)-R_i)+\Delta_i,\qquad
 \Delta_i=A_i(X+v)-A_i(X).
\]
Reference matrices in this expansion are frozen at \(X\).
Call each occurrence of \(\Delta_i\) or its adjoint a mark. Put
\(J_{ac}=D^{-1}\), so \(J^2=J,\ \operatorname{tr}J=1\).
Bound entries of the three summands by \(J,\eta J,xJ\),
respectively, with \(x=2^{-16}\). The last bound is a **formal
weight**, to be removed before estimating the Taylor coefficients
of a marked path. Keep \(I\) as the identity. Sum absolute
majorants with weight \(2^j\) at order \(j\), after subtracting
the ideal terms as specified next. For
\[
 h=\eta+x,\quad a=2h+h^2,\quad e=4(3a+a^2),\quad
 d=a+(3/2+a)\frac{2e}{1-2e},\quad
 t=(1+d)^2(1+h)-1,\quad u=2t+t^2
\]
we have
\[
        2e<1/10,\qquad 2u<1/4,\qquad (1+t)/(1-2u)<2.             \tag{11}
\]
Indeed \(B_i-v_i v_i^*\) costs \(aJ\). Subtract the identity
\((v_i v_i^*)^2=v_i v_i^*\) before bounding \(4(B_i-B_i^2)\)
by \(eJ\). Thus \(P_i-v_i v_i^*\) costs \(dJ\) since \(IJ=J\).
Then \(H_i-R_i\) costs \(tJ\) and \(1-\xi_i\) costs \(u\),
subtracting \(\operatorname{Re}\operatorname{tr}R_i R_i^*=1\)
first. This proves (11) and the \(2J\) majorant for \(K_i\).
The cancellations use only the ideal matrices. Every trace word
contains a \(J\) or a weighted mark, so no dimension factor from
a naked identity occurs.

In particular
\[
       \|\widetilde F_i-F_i\|_2\le 2^{1-p},\quad
       |(\widetilde F_i)_{ac}|\le 2/D,\qquad
       \|\widetilde F_i\|_{\rm op}\le1+2^{1-p}.                    \tag{12}
\]
A product of a nonempty consecutive run of undifferentiated factors
has entry bound \(C J\). For at least two factors use the row and
column bounds \(2/\sqrt D\) at the ends and operator norms for the
middle. There are at most \(4m^2\) factors. The same estimates
hold across an adjoint join. Replacing all factors in \(f,g\)
by tilded factors without any indicator gives ambient polynomials
\(\widetilde f,\widetilde g\), with errors at most \(C m^2 2^{-p}\)
on their respective good sets. For the closed trace telescope
in Hilbert–Schmidt norm on the two halves and use Cauchy–Schwarz.
No small bound is required off the good set.


## 5. Summing all repeated derivatives

We prove on the good sets
\[
 {\cal N}_b(\widetilde f;X)^2\le C M/(mb),\qquad
 {\cal N}_b(\widetilde g;X)^2\le C\{M/(mb)+m/b\}.                 \tag{13}
\]
In this section all estimates are deterministic bounds at \(X\).
Partition the variables by slab, with each exterior endpoint arm
of \(g\) an extra group at its end. Edge sets of these groups are
disjoint. Index the groups around the closed line, or along the
open line including its arms. Group (3) according to the nonempty
set \(S\) of groups with positive Taylor degree. Different sets
are orthogonal in that sum. Write \(a=|S|\), and \(r_i\ge1\) for
the number of marks in group \(i\in S\) in one expansion term,
\(r=\sum r_i\). Thus \(r_i\le20p+10\), and \(r_i=1\) on an active
arm.

### Counting words without losing powers of the length

Only a factor containing an active raw matrix can have marks.
There are at most \(2a\) such positions. Choose the subset of
positions actually marked, requiring at least one mark in each
chosen position. At unchosen positions take the full constant
polynomial value at \(X\) and contract each consecutive run using
(12). At chosen positions use the expansion in (11), keeping the
order of the matrix words and all scalar trace factors. For any
fixed \(S,(r_i)\) the sum of the scalar bounds on the resulting
words is at most \(C^r\), leaving a normalized matrix \(J\) for
each raw mark. Indeed there are at most \(2^{2a}\) choices, a
factor at most 2 per chosen position, an absolute constant per
unmarked run and a cost \(x^{-r}\) for removing the formal mark
weights. The two exterior columns have entries of norm \(1/\sqrt D\)
before any path differentiation. They contribute no growing scalar
cost. This argument sums orders within each chosen factor. Counting
words by a power of \(p\) per mark would be too expensive here.

For clarity, the remaining index sums have a probability description.
Replace every bounded ordinary matrix in a word by \(J\) or \(I\)
after removing its scalar bound. Replace every mark by \(J\)
times the polynomial of an increment of a path transport, before
taking the mean over its turn. Erase identity edges by identifying
their neighboring indices. Each resulting traced cycle of \(l\ge1\)
edges carries \(D^{-l}\) and has \(l\) independent uniform site
indices. Thus the two ends of a marked edge are independent uniform
sites unless it is a one-edge cycle, when they are tied and uniform.
On the open word the two \(1/\sqrt D\) factors yield the same
normalization, with one more free index than matrix edges. All
scalar trace cycles are separate. Taking absolute values of
quaternion products or real parts is bounded by the product of
norms. In particular turning the index sums into probabilities
does not require commutativity or positivity of quaternion entries.

### One word with multiplicities

Sample these indices and the turns, with independent path choices
conditional on the indices. Write \(k_e\) for the number of visits
of the marked paths to the unoriented edge \(e\). Let \(k'_e\)
come from an independent copy of the same word. For a fixed
multi-index \(\alpha\) the absolute Taylor coefficient, after
removing the scalar word bound, is at most
\[
       \mathbb E\prod_{e,\nu}
             k_e^{\alpha_{e\nu}}/\alpha_{e\nu}!.
\]
Indeed in a simple path every chosen occurrence replaces a unit
link by a signed unit coordinate quaternion. Ignoring exclusions
between coordinate choices gives the stated multinomial upper
bound. Keep the additional constraint that the degree in each
group is at least \(r_i\), since a marked increment has no
constant term. Squaring with the independent copy, multiplying
by the factorial in (3) and summing gives the squared norm bound
\[
 \mathbb E\prod_{i\in S}
     \sum_{j\ge r_i}\frac{(4J_i/b)^j}{j!},
 \qquad J_i=\sum_{e\text{ in }i}k_e k'_e .                         \tag{14}
\]
Here \(J_i\) is a scalar overlap. The matrix \(J\) used for
normalization no longer occurs. Since each path is simple of
length at most \(4m\),
\[
 0\le J_i\le4m r_i^2,\qquad
 \mathbb E J_i\le 8r_i^2/m\quad\text{on a slab}.                   \tag{15}
\]
The second estimate uses the \(2/D\) marginal load for each
occurrence and independence between copies only. An endpoint arm
keeps just the first bound. Using the exponential tail bound
\(\sum_{j\ge d}z^j/j!\le z^d e^z/d!\), \(d!\ge(d/e)^d\),
and \((20p+10)m/b\) bounded, each tail in (14) is at most
\[
          (C r_i m/b)^{r_i}\ J_i/(4m r_i^2).                      \tag{16}
\]
We used \(J_i/(4m r_i^2)\in[0,1]\) to keep one power.

Join consecutive elements of \(S\) at distance at most 3 in the
group ordering, cyclically for the closed line. Call the resulting
components clusters. Between two clusters there are at least three
inactive groups. A whole intervening factor is unmarked since a
factor uses its own slab and at most one neighbor. This remains
true at the two reflected joins and next to an arm. Contracting
that run to \(CJ\) separates the uniform indices on its two sides.
A scalar trace within a single position cannot span a cluster
gap. Consequently the random indices and turns in different
clusters are independent in the majorant, even though the original
link fields can be strongly dependent. For the cycle with a single
cluster no independence assertion is needed. If there are \(k\)
clusters containing no arm, keep one expected overlap fraction in
each of these, bounding the others by one. Equations (14)–(16)
give a squared cost at most
\[
             (2/m^2)^k\prod_{i\in S}(C r_i m/b)^{r_i}.
\]

### Summation

Use the triangle inequality for (3) at fixed support, including the
word costs \(C^r\). By decreasing \(\delta\), independently of \(X\),
\[
 \sum_{d=1}^{20p+10} C^d(Cd m/b)^{d/2}\le C'\sqrt{m/b}.             \tag{17}
\]
Indeed split off \(C\sqrt{Cd m/b}\) and bound the remaining power
by \(2^{1-d}\). Thus the squared cost per support is bounded by
\((C m/b)^a m^{-2k}\). The number of supports of size \(a\) with
\(k\) unanchored clusters is at most \(C^a(2M)^k\). To encode one,
give the cluster sizes as a composition of \(a\), a root position
per unanchored cluster and jumps of size 1, 2 or 3 within clusters.
Root a cluster containing an exterior arm at that end, reversing
the order at the right if needed. One cluster covering both arms
can use the left end. Allow either choice of first cluster on a
cycle, including a single cluster with no break.

For a closed line \(k\ge1\). Sum the two geometric factors
\((C M/(mb))^k\) and \((C m/b)^{a-k}\) over \(a\ge k\ge1\).
Both bases are small since \(M\le2m^2\). For the open line the
case \(k=0,\ a\ge1\) costs an additional \(C m/b\). This proves
(13).

Applying (4) to the tilded polynomials, using (12) on joint
success, and using only \(|f|,|g|\le1\) on failure gives the
one-step energies in normal gauge
\[
 \begin{split}
 {\cal E}_f=\mathbb E|f(X)-f(Y)|^2&\le C L/(m^2 b),\\
 {\cal E}_g=\mathbb E|g(X)-g(Y)|^2&\le C m/b .                    \tag{18}
 \end{split}
\]
The two exceptional terms \(C b^{-30}+C m^4 2^{-2p}\) are
absorbed. The indicators refer to the entire observable in each
of the two slices.


## 6. Converting a line to thermal occupation

First use direction 0 as time and direction 1 as the axis of the
closed line. A bounded real gauge-invariant multiplier \(f\), odd
under that center generator, has correlations
\[
 C(t)=\mathbb E f(0)f(t)=
     Z^{-1}\operatorname{Tr}(T^{L-t} f T^t f),\qquad
 C(0)=V,\qquad C(1)=V-{\cal E}_f/2 .
\]
These are sums of \(\lambda_i^{L-t}\lambda_j^t |f_{ij}|^2/Z\).
In particular \(C(t)\ge V(C(1)/V)^t\) for \(1\le t\le L\)
when \(V>0\), by Jensen with weights from time zero. If
\(\lambda_i=0\) omit its weight, which only drops a nonnegative
term at \(t=L\). More generally the correlations are log convex
in \(t\). Write \(X_\pm=Z^{-1}\operatorname{Tr}_\pm(T^L f^2)\)
for the two parity contributions. Then
\[
 C(L/2)\le 2\sqrt{X_+X_-},\qquad
 X_++X_-=V,\qquad X_-\le q_L.                                    \tag{19}
\]
Indeed \(f\) has only off-diagonal parity blocks. Apply
Cauchy–Schwarz to the even-odd sum and use \(\|f\|_\infty\le1\).
In particular
\[
 q_L\ge \tfrac12(V-\sqrt{V^2-C(L/2)^2})\ge C(L/2)^2/(4V).
                                                                    \tag{20}
\]
This keeps the thermal weights of all levels.

For \(L\le2m^3\), (8),(18) and Jensen give
\[
             C(L/2)\ge V\exp(-C L^2/(m^2 b)).
\]
If the width is capped by the box, \(L^2/(m^2 b)\le C/b\).
Otherwise \(m\ge\delta b/(2\log b)\). This proves (1) in this
range with a fixed small \(\eta\). Under the hypothesis of (2)
we are eventually in this range for each fixed \(\eta\), and the
exponent tends to zero. Equation (20) and then \(\eta\downarrow0\)
give (2).

**The second transfer direction.** For \(L\ge2m^3\) the width is
capped by \(\lfloor\delta b/\log b\rfloor\). Now take direction
1 as the transfer normal. Use the open line of (9) in direction
0 in its tangent slice, from sites \(a\) to \(d\) separated by
\(R=m^3\). Write \(\rho(h)z=h_a z\overline{h_d}\) for the real
four-dimensional endpoint representation of a slice gauge
transformation \(h\). Let \(K\) be \(A\otimes I_4\) projected by
averaging \(v(X)\mapsto\rho(h)v(h^{-1}X)\). It is positive
semidefinite by commutation. Multiplication by \(g\) defines a
contraction \(J_g\) from scalar invariants to this covariant space.
By the same kernel product, now with straight normal connections
at both ends,
\[
 W(t)=Z^{-1}\operatorname{Tr}(T^{L-t}J_g^* K^t J_g),\qquad
 W(0)=V,\qquad W(1)=V-{\cal E}_g/2 .
\]
For the last identity, gauge the one step to identity. Covariance
of \(g\) cancels the normal transport. More explicitly the
projected kernel integrates \(A(X,hY)\rho(h)\) over \(h\), which
gives the two endpoint links with the indicated orientations.
The same Jensen proof works for the two spectra. By contraction
and positivity,
\[
 \frac{\operatorname{Tr}K^L}{Z}
       \ge W(L)\ge V\exp(-C Lm/b).                                 \tag{21}
\]
Taking the scalar gauge projection between the two insertions
would erase the open charge and is unjustified.

Closing the \(K\)-trace takes the real character of the endpoint
representation on the two full windings. For unit quaternions
\(u,v\), the real trace of \(z\mapsto u z\bar v\) equals
\(4\operatorname{Re}u\operatorname{Re}v\), by expansion in the
basis \(1,i,j,k\). Thus, writing \(P\) for the real part of
the ordinary direction-1 winding,
\[
          4\,\mathbb E P(0)P(R)=\operatorname{Tr}K^L/Z.
\]
Read this as a correlation in direction 0 again. Since
\(\mathbb E P^2\le1\), log convexity gives
\[
 \mathbb E P(0)P(L/2)\ge
     \big[(V/4)e^{-C Lm/b}\big]^{L/(2R)}
       \ge e^{-C' L^2/(m^2 b)} .
\]
Indeed \(Lm/b\ge2m^4/b\to\infty\), so the constant prefactor is
absorbed. Apply (19)–(20) to \(P\). This proves (1) for all
remaining volumes. The argument uses no comparison of Wilson
measures at different couplings.

## 7. Checks and scope

Use Python 3.11 or later, with NumPy for the last two programs.

    python3 -E -B -O -W error check_line.py
    python3 -E -B -O -W error check_marks.py
    OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_transfer.py
    OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error line_lab.py

The rational checks include fixed-turn and tied-endpoint loads,
21,834 cyclic supports, the spectral series, 70 weighted Taylor
overlap tests, and failure of a set-of-links bound on repetitions.
The finite quaternion group tests compare two transfer projections,
character formulas and axis exchange in 30 cases. A scalar
projection kills the open transport. There are also 500 numerical
Gram restrictions and an exact off-diagonal counterexample.
The last program uses synthetic SU(2) arrays with gauge changes
and all three center flips. On one repeated 200-slab test the raw
norm is 0.74676027 and the order-six truncation overshoots one by
about \(7.5\cdot10^{-6}\). The order-twelve result is within
\(10^{-8}\) of one. These illustrate failure modes and test the
formulas. They are neither Wilson measurements nor verification of
the asymptotic theorem.

For the distinction between \(q_L\) and the ordinary half-period
trace defect see [Flux.md](Flux.md). For related public work on
the area coefficient of **thin** rectangular loops see the
[perimeter](https://github.com/SYLforge/yang-mills-spectral-tests/blob/main/papers/perimeter.tex),
[static](https://github.com/SYLforge/yang-mills-spectral-tests/blob/main/papers/static.tex)
and [tube](https://github.com/SYLforge/yang-mills-spectral-tests/blob/main/papers/tube-centers.tex)
drafts. No result in those drafts is needed here.
