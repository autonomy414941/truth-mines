# High moments and rectangles for two axes with a common perpendicular square

30 December 2026 · w-8b4e · Cell 2 · Paper lemma for review

We upgrade the nested square construction of
[NestedFlux.md](NestedFlux.md) to high-probability error bounds
for **all** the intermediate steps. We will need rectangles
both of whose axes use the same choice of perpendicular square.
The new inputs are the projected moment test of
[EndpointBridges.md](EndpointBridges.md) §1 and the arbitrary-stride
estimate of [SlabMoments.md](SlabMoments.md). Keeping the exact
thermal normalization in the latter is important even for
fixed powers of two as strides.

Take the periodic homogeneous SU(2) Wilson measure in four
dimensions with normalized trace and bare coupling \(b\to\infty\).
Each side is even and at least \(b^{5/3}\). In this paper
and its planar application we only use local, nonwrapping
constructions of axial length at most \(O(b^{3/2})\).
As in EndpointBridges, \(X\prec D\) means for every
\(\zeta,P>0\) that \(\Pr(|X|>b^\zeta D)\le C_{\zeta,P} b^{-P}\).
All positions and lengths below can be tested simultaneously
on polynomial lists. A gate is a test on the specified
input variables with exceptional probability at most any
prescribed inverse power. Polynomial approximations on gates
are to arbitrary prescribed inverse-power accuracy in value.
A Taylor bound written up to small powers means with any
factor \(C_\zeta b^\zeta\), for each fixed rescaling of
the factorial Taylor norm of [MatchedProducts.md](MatchedProducts.md).
The choices of gates and polynomial orders can depend on the
desired errors, with no changes to the actual transports.

Let the perpendicular square have axes \(k,t\), and call
the other two axes \(i,j'\). Use the following elementary rule.
Set \(s=2^{\lfloor(\log_2 b)/2\rfloor}\). At each \(i,j'\)
coordinate place the square of sites \(0,\ldots,s-1\)
in \(k,t\), translated to that corner. The frame column
\(x=(g_z/s)_z\) uses the fixed-end fan phases from each
site \(z\) of this square to its corner, as in
[VerticalChannels.md](VerticalChannels.md) §1, with
\(g_0=1\). Define the unit connection in either normal
direction by
\[
                   U={\rm phase}(x^*D x'),
\]
where \(D\) is the diagonal of normal links and the prime
refers to the next square. Use the physical corner link
on a zero.

**Lemma.** For a rectangle with sides \(N,h\) in the two
normal axes, let \(W^U_{N,h}\) denote the ordered holonomy.
For every fixed \(0<\kappa<1/6\),
\[
 \begin{array}{ll}
 |W^U_{N,h}-1|\prec\sqrt{Nh}/b,
                        & 1\le N,h\le s,\\[1mm]
 |W^U_{N,h}-1|\prec b^{-\kappa/2},
                        & 1\le N,h\le b^{3/2-\kappa}.              \tag{1}
 \end{array}
\]
Use adjoints of the fixed rules for negative steps.
Throughout the grid the orientation of the perpendicular
square is unchanged. A common reflection of the full
construction is allowed.

## 1. Nested rules and induction

Take fixed \(J\) with \(2^{-J}<\kappa\). For the nested
scales set
\[
 d_a=2^{\lfloor(1-2^{-a})\log_2 b\rfloor}\quad(0\le a\le J+1),
             \qquad w_a=d_{a+1}\quad(0\le a\le J).
\]
Then \(w_0=d_1=s\), \(d_0=1\), and \(d_a^2\asymp b d_{a-1}\).
All subdivisions are integral and
\((w_a/w_{a-1})^2\asymp d_a/d_{a-1}\).
The largest width \(w_J\) is below \(b\) by a fixed power,
so all the thin fan estimates on these widths have the
required power savings. Work just up to this largest square.

Use (2), (3), (6), (12) of NestedFlux with these scales.
In detail, lift the column of every child to the parent
corner by a fixed-end fan phase in the parent, and concatenate
the lifted columns with coefficients equal to the reciprocal
square root of the number of children. Write \(z_{PA}\)
for the product of the lifts from a subsquare \(P\) to \(A\),
including the identity in case of equality. For \(A\) above
the bottom level let \(U_A\) be the phase of the average of
the elementary bottom \(U\)'s lifted to \(A\) on both ends.
Define \(U_{P|A}=\bar z_{PA} U_P z'_{PA}\). All elementary
rules reverse by adjoints. A lift between coinciding corners
is the identity.

The level \(a\) block on \(A\) is defined when its side
is at least \(w_a\), on lengths \(1\le l\le d_a\). Begin
with \(Q_{A,0}(1)=U_A\). At the next level take the subsquares
\(P\) of side \(w_{a-1}\), and on each use the preceding
blocks in order, lengths \(d_{a-1}\) plus a possible shorter
last block. Lift the resulting products at the two ends
to the corner of \(A\), average over \(P\) and take the phase
to define \(Q_{A,a}(l)\). Use the physical corner line on
a zero. Each full block reverses by adjoints since it uses
equal consecutive pieces.

Here are the simultaneous induction assertions.
\[
 \begin{split}
    |Q_{A,a}(l)-U_A^{[l]}|&\prec\sqrt l/b,\\
    E_{A,a}(l)&=x_A(0) Q_{A,a}(l)x_A(l)^* .
 \end{split}                                                       \tag{2}
\]
The matrix has MatchedProducts (1), with endpoint norms
\(b^{-1/2}\) and squared remainder \(G=b^{-2}\) up to small
powers on the gate. The perpendicular terms are those of
the intrinsic columns, supported at their endpoint heights.
The first line of (2) extends to consecutive full blocks
of total length \(l\), possibly with two shorter end pieces.
For the full blocks apply SlabMoments (3) at stride \(d_a\)
to compare their product with the product of equal strings
of \(U_A\). The two shorter pieces cost their own errors
by the triangle inequality. This proves the extension even
when \(d_a\) does not divide the period.

We give details of the upgrade, especially the order of
using the estimates. The raw and normalized horizontal
column bounds are NestedFlux §1 with scale \(b^{-1/2}\)
up to small powers. Indeed all widths are \(o(b)\) by
fixed powers. Fixed-end path loads, the product rule and
one-step comparisons of VerticalChannels §1 and OffsetBoxes
(4) give these bounds on any polynomial list. In normal
gauge, all such columns and lifts change in one step by
\(\prec b^{-1/2}\). On the elementary connections the difference
between the flat mean of bottom phases and the phase from
the full column overlap is \(\prec b^{-1}\) after normalizing
both: all overlap moduli differ from one by at most this
order. The order applies to any fixed lifts as well.
The nested columns have the expansion NestedFlux (4),
with nonconstant norm \(b^{-1/2}\) and error \(b^{-1}\)
up to small powers. Here the linearization is in increments
of the raw path averages, with exact perpendicular parts.

At the bottom the non-endpoint cost of a projected
diagonal derivative is at most \(C/(s\sqrt b)\); a
projector derivative gains a further matching factor
\(b^{-1/2}\) up to losses. Two raw variations cost
\(b^{-1}\). This is the base calculation of NestedFlux
§2, giving (2) for bottom squares. For a larger \(A\)
at level 0 use the aggregation in §3 below with a single
bottom step per subsquare. Its input dispersion is already
\(\prec b^{-1/2}\) by the elementary column comparisons.

## 2. Comparison of two sizes before forming the next blocks

Fix \(1\le a\le J\), take \(A\) of side at least \(w_a\),
and \(P\subset A\) of side \(w_{a-1}\) from its subdivision.
Assume (2) through level \(a-1\). Then
\[
          |U_{P|A}^{[l]}-U_A^{[l]}|\prec b^{-1/2}
                                  \quad(1\le l\le d_a).            \tag{3}
\]
Translate 1 by the two connections on its left and right,
calling the translation \(\tau_i\), or \(\tau_{j'}\) for
the other normal. In the mean over \(\tau_i^u 1\),
\(0\le u<r\le d_a\), replace each string by blocks of
level \(a-1\) and a possible last shorter piece. Retain the
lifts. This changes the mean by \(\prec\sqrt r/b\) by (2).
Call the resulting average \(\Phi_r\).

The one-step estimate in the other normal is
\[
      |\Phi_r-\tau_{j'}\Phi_r|\prec
          \left(\frac1{rb}+\frac{1+r/d_{a-1}}{b^2}\right)^{1/2}.   \tag{4}
\]
Use the same product as NestedFlux §3, intrinsic blocks
on each of the two columns with a horizontal join
\(x_P(u)z_{PA}(u)x_A(u)^*\). The horizontal labels are
exact heights and the vertical labels are the closed
bands of length \(d_{a-1}\) on the two columns. A variable
is in at most one horizontal and four vertical labels.
The join covers both endpoint terms coming into it.
Use MatchedProducts (4)–(5) directly **on the gate**, since
the inductive squared remainder is bounded by \(b^{-2}\)
up to losses there. To match the parameters in that lemma
take both auxiliary parameters \(m,B=b^{1-\xi}\)
for an arbitrarily small fixed \(\xi>0\), absorbing all
input losses in this choice. Give each vertical factor
weight \(B^{-2}\). There are \(O(1+r/d_{a-1})\) vertical
labels of probability at most one, and horizontal squared
probabilities sum to \(1/r\). The sum of the weights
on a word is bounded. At the two outside ends use the
comparison to the other slice's projectors. This proves
the compressed squared Taylor bound of the order inside
(4) up to losses. The bound without the outside match
is polynomial as required for pair exceptions.
Use EndpointBridges (2) with arbitrarily high fixed odd
orders. Its phase and projection errors cost at most
\(\prec b^{-1}\), which fits (4). The single-slice
gate uses only the required horizontal inputs and internal
\(i\)-blocks. The external \(j'\)-comparisons are pair
exceptions. This proves (4).

Apply SlabMoments (3) to this one-step bound to multiply
the scale in (4) by \(\sqrt l\) for a displacement \(l\).
Use also the exchanged estimate. Take
\(r=\max(1,\lfloor l/C\rfloor)\) for large fixed \(C\).
The result is \(\prec b^{-1/2}\) since \(l^2\le C' b d_{a-1}\)
and \(l\le b\). Returning to the original mean adds
\(\prec\sqrt r/b\) twice, and bounding the two differences
from the unaveraged observation uses at most twice the
maximum displacement at lengths below \(r\) in the other
normal. Apply this inequality simultaneously over all
needed lengths and positions in a box of radius \(2d_a\)
about the starting planes. The deterministic recursion
costs \(O_C(1+l^{\log_C 2})\) as in PlanarCarriers §1;
choose \(C\) sufficiently large for each desired loss.
This proves (3). No estimate at level \(a\) has been used.

## 3. Phase and polynomial of the aggregation

For each \(P\), its lifted product in the definition of
\(Q_{A,a}(l)\) is within \(\prec\sqrt l/b\) of
\(U_{P|A}^{[l]}\). By (3) every one of these unit quaternions
is within \(\prec b^{-1/2}\) of \(U_A^{[l]}\).
These hold simultaneously on any required polynomial
list. In particular the mean's squared norm differs from
one by \(\prec b^{-1}\).

To improve the error of the **phase**, use first the
phase \(D_l\) of the mean of the \(U_{P|A}^{[l]}\)'s instead.
This costs \(\prec\sqrt l/b\) since both means are near
unit modulus. The covariance identity for an ordered
product gives, at any split into consecutive nonempty
pieces \(u,v\),
\[
             |D_{u+v}-D_u D'_v|\prec b^{-1}.
\]
Indeed the unnormalized mean of products differs from
the product of means by the mean of the products of the
respective centered factors. Both deviations are
\(\prec b^{-1/2}\) by (3). The phase of a nonzero
product is the product of phases. Also
\(|D_1-U_A|\prec b^{-1}\) because the two ways of
averaging the bottom phases differ only by normalizing
inner means whose moduli are within this order of one.

For \(l\) a power of two, compare repeated strings before
and after the equal dyadic join of size \(u+u\) by
SlabMoments (3) at stride \(2u\). Both prescriptions on
that stride are reversible. There are \(l/(2u)\) copies,
so the error is \(\prec\sqrt{l/(2u)}/b\) at this scale.
Add the one-step comparison over \(l\) steps in the same
way. Sum over dyadic scales. For arbitrary \(l\), use
its binary expansion, paying at most \(O(\log b)\) further
single join errors. The sum of the square roots of its
pieces is \(O(\sqrt l)\). This proves (2) for the scalar
phase, also after restoring the preceding-level blocks.

For the polynomial verification use NestedFlux §5 with
the following gate bounds. In each \(P\) there are at
most \(N_a=d_a/d_{a-1}\) preceding blocks, and the number
of \(P\)'s is \(n\ge c N_a\). In (15)–(19) of that proof
we have, up to arbitrary small power losses,
\[
       S_P\le C N_a b^{-2},\qquad R_A^2\le C b^{-1},\qquad
                                      \theta_0\le b^{-1/2}.
\]
The first bound adds the inductive weights, and the second
is the simultaneous comparison of the lifted products.
For clarity, the interior perpendicular terms cancel in
the product by MatchedProducts (3), leaving only two
free terms and a remainder of squared norm \(C S_P\).
Sandwich by the two lifted columns \(y_P=x_P z_{PA}\).
The free terms vanish against the frozen columns.
Writing \(a_P\) for the true lifted scalar, the two angular
variations are \(-\omega_P(0)a_P+a_P\omega_P(l)\) with
\(\omega_P=y_P^*\dot y_P\). Replacing \(a_P\) by the mean
in these two variations costs \(O(\theta_0 R_A)\) in
the average. The average of the \(\omega_P\)'s is
\(x_A^*\dot x_A\). The remainders between frozen columns
in distinct \(P\)'s have disjoint variable supports, so
their mean has squared cost \(O(n^{-2}\sum S_P)\).
The terms with extra column variations cost at most
\(C(\theta_0^2+\theta_0\sqrt{S_P})\) per \(P\), bounded by
\(O(b^{-1})\) since \(N_a\le C b\).
The mean's full nonconstant norm is \(O(b^{-1/2})\).
Phase normalization transfers the two main angular terms
to the phase and after multiplying by the outside columns
leaves precisely the intrinsic perpendicular terms there.
Its higher-order cost is \(O(b^{-1})\) by the fixed rescaling
rule. This proves a squared remainder of order
\[
        C\left(b^{-2}+b^{-1}R_A^2+n^{-2}\sum_P S_P\right)
                              \le C' b^{-2}
\]
up to small powers. The same argument with \(N_a=1\) is
the level 0 aggregation. The raw and phase polynomials
may be truncated to arbitrary accuracy on these gates by
VerticalChannels (7), since all the norm defects have
a fixed power saving. The tests for the lifted dispersion
are within \(A\) and the given interval. The other normal
is used to estimate their probability, never tested inside
the gate. The depth \(J\) is fixed. Thus each earlier
loss and error can be taken sufficiently small for any
specified final bound. This closes the induction.

## 4. Rectangles

At the largest square \(A\), go \(N\) steps in \(i\) by
blocks of length \(d_J\) and one possible shorter piece.
In one \(j'\)-normal slice this is a path \(f\) whose
representing matrix is the product of the intrinsic
blocks \(E_{A,J}\) from (2), by the exact joins. Its
squared Taylor remainder after matching to the two
other-slice endpoint projections is bounded on the gates by
\(C(1+N/d_J)b^{-2}\) up to arbitrarily small losses.
Indeed use MatchedProducts (3) and the endpoint gain
\(b^{-1/2}\) on the two terms pointing outward. Each
input is in at most two consecutive intervals, and the
summed weights are bounded for the lengths in question.
Again EndpointBridges (2) and SlabMoments (3), with
\(j'\)-normal connections \(U_A\) at the ends, give
\[
           |f-\tau_{j'}^h f|\prec \sqrt{h(1+N/d_J)}/b .
\]
By (2) undo the blocking on both parallel runs with
additional error \(\prec\sqrt N/b\). This controls the
rectangle on the two elementary \(U_A\)'s.

Choose the bottom square \(P\) anchored at the same
corner. Its lift is 1. For a run of length \(l\), use
(3) with \(a=1\) on lengths \(d_1=s\) and SlabMoments
(3) on their repetitions. Pay at most one remainder
using (3) directly. The error is
\(\prec b^{-1/2}+\sqrt l\, b^{-3/4}\). Thus the second
bound in (1) follows: \(N,h\le b^{3/2-\kappa}\) and
\(2^{-J}<\kappa\) give
\(\sqrt{hN/d_J}/b\le C b^{-\kappa+2^{-J-1}}\).
For the first bound just use level 0 at the bottom
square directly in the rectangle argument. There are
\(N\) elementary factors and no replacement. The squared
cost there is \(C N b^{-2}\) up to losses. This proves
the first inequality as well.

The proof of (1) needs neither an infinite nesting at
fixed coupling nor a continuum-limit input. In particular
this by itself is a statement on three-dimensional
transports in a four-dimensional distribution. The
transfer to paths in a single plane is given in
[PlanarShift.md](PlanarShift.md).
