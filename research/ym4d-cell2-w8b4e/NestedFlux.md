# Iterating square subdivisions up to the fourth power in the area bound

30 December 2026 · w-8b4e · Cell 2 · Paper theorem for review

Fix \(\nu>0\). In the homogeneous periodic SU(2) Wilson law on
even four-cubes of side \(L\ge28\), with real weight
\(\exp(b\sum_p\operatorname{Re}U_p)\) in quaternion notation,
let \(q_L=(1-Z_L^-/Z_L)/2\) for a single temporal center twist.

**Theorem.** There are positive constants \(c,C,b_*\) depending
on \(\nu\) such that
\[
                  \boxed{\displaystyle
       q_L(b)\ge c\exp(-C L^2/b^{4-\nu})\qquad(b\ge b_*).}         \tag{1}
\]
Consequently every open right sector of half-angle **greater
than \(\pi/8\)** has a **fixed compact** subset with at least
\(c' L^2\) distinct points of differing multiplicities of
\(Z_L,Z_L^-\) for all sufficiently large even \(L\). A fixed
open passage covering the nonnegative real ray suffices before
the sector starts. Neither the power 4 without loss nor the
endpoint angle is claimed. This conclusion improves the
moving-radius bound of [MovingSectors.md](MovingSectors.md).
It does not concern a fixed horizontal width and gives no
lower bound of order one for \(q_L\) on the exponential
matching trajectory.

This proof iterates [VerticalChannels.md](VerticalChannels.md)
and [BandedFlux.md](BandedFlux.md). It uses the differential
lemma [MatchedProducts.md](MatchedProducts.md), the periodic
moment and comparison estimates [ReversibleChains.md](ReversibleChains.md),
and the earlier thermal and rectangle estimates cited in those
papers. At each stage we first control a displacement using
the **preceding** stage's estimates. Only then do we build the
next vertical blocks. All support sizes and region counts used
in estimates grow at most polynomially in the bare coupling.
The number of stages is fixed before sending \(b\) to infinity.

## 1. Scales and square frames

Choose an integer \(J\ge1\) and \(0<\epsilon<1/8\) with
\[
           (1-\epsilon)(4-2^{-J-1})>4-\nu .
\]
Let \(m\) be the largest power of \(2^{2^{J+1}}\) at most
\(b^{1-\epsilon}\). Set
\[
 \begin{split}
 d_j &=m^{1-2^{-j}}\quad (0\le j\le J+1),&
 w_j&=d_{j+1}\quad (0\le j\le J),\\
 B_j&=m^{1+\epsilon(1/2-j/(4J+4))},&
 \theta_j&=B_j^{-1/2}.
 \end{split}
\]
In particular \(d_0=1,\ d_1=\sqrt m,\ w_j^2=m d_j\),
\(d_j^2=m d_{j-1}\) for \(j\ge1\).
For \(1\le j\le J\), \(N_j=d_j/d_{j-1}\) is both an integer
and the number of \(w_{j-1}\)-squares in one \(w_j\)-square.
The next \(B_j\) is smaller by a fixed power of \(m\).
No comparisons of Wilson laws at different couplings are made.
It suffices to consider \(L\ge32m^2\), by RetainedLines (1)
for smaller sizes. Throughout, negligible means smaller than
any fixed inverse power of \(m\), with its own constants.

Use the grid of BandedFlux §1, with horizontal axes \(i,j'\)
and vertical axes \(k,t\). Use \(j\) only as a level index.
The horizontal \(m\)-square at each column is divided into
nested squares of sides \(w_J,w_{J-1},\ldots,w_0\). The
\(m\)-square itself is also allowed. Levels of side \(w_0\)
are called bottom squares. All orientations are reflected at
the first column just as there. Repeat the squares and their
partitions at every \(k,t\).

In a bottom square \(C\) form the unit column \(x_C\)
by normalized entries of the horizontal phase transports
from its sites to its corner, as in VerticalChannels §1,
scaled by \(1/\sqrt m\). At each inclusion of a square
into its immediate parent take the phase of the horizontal
path average from the small corner to the parent corner
by the same recipe. For a descendant \(P\) of \(A\) write
\(z_{PA}\) for the ordered product of these phases up the
tree, with \(z_{AA}=1\). Set
\[
               x_A=n^{-1/2}\sum_{P\subset A}x_P z_{PA},
                    \qquad P_A=x_A x_A^*.                         \tag{2}
\]
Here and below the sum is over the \(n\) squares of **one**
specified subdivision of \(A\), with zero extension on
disjoint sets. Formula (2) is independent of the chosen
subdivision by equal cardinalities and exact concatenation
of the \(z\)'s. It is a unit column at the big corner.
Use the thin fallbacks on zeros as in VerticalChannels.
The notation \(P_A\) denotes the line projector, distinct
from the name \(P\) of a subsquare.

For vertical steps between adjacent layers with diagonal
\(D\), take \(U_C={\rm phase}(x_C^* D x'_C)\) at the bottom.
On any larger \(A\) use
\[
           U_A={\rm phase}\left(\frac1n
                  \sum_{C\ {\rm bottom\ in}\ A}
                         \bar z_{CA} U_C z'_{CA}\right).           \tag{3}
\]
A bar denotes quaternion conjugation. Use the straight
vertical corner link on a zero. This **one** elementary rule
is used for the normal translations and all spectral arguments.
It does not change as blocks are constructed. All rules are
covariant at their stated corners. Vertical reversal interchanges
the two layers, inverts the links and takes the adjoint in (3).

Use the high-probability gates of VerticalChannels §§1–2 for
all specified horizontal raw inputs, at tolerance
\(\eta=m^{-\epsilon/8}\) for the thin comparison. The dyadic
lead constructions take place within the square of the larger
corner. In particular all raw averages in one fixed square
and its descendants depend only on links in that square.
By those estimates every unscaled raw average has nonconstant
norm \(O_r(\theta_0)\) at \(b/r\) for every fixed \(r\).
For any prescribed fixed order of inverse-power accuracy
use the polynomial normalizations there. The column rules
and all products of corner lifts have dimension-free Taylor
bounds. For each unit column \(y\) in (2), including a lifted
column \(x_P z_{PA}\), the polynomial expansion at a gated
base point is
\[
       y+\dot y+O_r(\theta_0^2),\quad
       \|\dot y\|_{b/r}\le C_r\theta_0,\qquad
             \Re(y^*\dot y)=0 .                                   \tag{4}
\]
The dot is the exact differential on increments of the
unscaled raw averages. It is a polynomial with no constant,
possibly of high microscopic degree. The error here uses
the full Taylor norm, with the **constant** error separately
as small as the chosen inverse power. These assertions follow
by the fixed polynomial degree in the raw inputs along any
branch of (2), the normalized squared sums across sites,
and the multinomial bound of MatchedProducts. The number of
levels on any branch is bounded by \(J+1\). Relation (4)
for the dots respects the exact product and column rules.

In normal gauge for \(k\) or \(t\), the differences of all
these columns across one step are at most \(C m^{-1/2-3\epsilon/8}\)
except with negligible probability, by OffsetBoxes (4)
as in VerticalChannels. Their individual phases in (3)
are then that close to 1. For any pair \(P\subset A\) write
\[
        U_{P|A}=\bar z_{PA}U_P z'_{PA}
\]
and let \(V_{*,A}\) be the physical vertical link at the
corner of \(A\). The lifted elementary rule is itself
reversible. ReversibleChains (2) therefore yields
\[
    |U_{P|A}^{[h]}-V_{*,A}^{[h]}|
             \le C\sqrt{h/B_0}\qquad(1\le h\le m)                  \tag{5}
\]
outside negligible exceptions. Include \(P=A\). A superscript
\([h]\) denotes a product along \(h\) elementary steps.
All these assertions are uniform on any prescribed polynomial
list of positions and intervals in either normal direction.
On a **single** \(t\)-normal slice we impose (5) only in \(k\)
and likewise with the roles exchanged. The other normal
comparison at the external ends is handled as a pair error
after the kernel inequality.

## 2. Precise induction statements

For every \(A\) of side at least \(w_j\) we will define
\(Q_{A,j}(h)\) on an interval of length \(1\le h\le d_j\)
in either vertical direction, and the matrix
\[
           E_{A,j}(h)=x_A(0)Q_{A,j}(h)x_A(h)^* .                   \tag{6}
\]
These are unit rotations and line isometries, respectively.
Use \(Q_{A,0}(1)=U_A\). At any level use the straight
corner product on a zero. A prescribed full block of length
\(d_j\) reverses by taking adjoints. For an arbitrary shorter
interval define the negative-direction version by reversing
the given positive interval. We will not impose reflection
symmetry on a partial block built from unequal pieces.

Here are the estimates for level \(j\).

* On the single-slice gate of §1 the quaternion differs from
  \(U_A^{[h]}\) by at most \(C h\log(2m)/B_0\). In particular
  the difference is \(O(\sqrt{h/B_0})\). For the full
  thermal \(L^2\) norm we have
  \[
        \|Q_{A,j}(h)-U_A^{[h]}\|_2
                          \le C\sqrt h\,\log(2m)/B_j.             \tag{7}
  \]
  For consecutive full blocks with at most one shorter
  piece at each end, the product over a total length
  \(l<L\) satisfies the same \(L^2\) bound with \(l\)
  in place of \(h\). This follows from (7) by the slab
  comparison ReversibleChains (3), since both full-block
  prescriptions are reversible. Pay the two end errors
  by the triangle inequality. On the gate for \(l\le m\)
  the pointwise bound also extends, by telescoping with
  unit factors.
* The matrix in (6) has an approximating polynomial with
  expansion MatchedProducts (1), at all fixed Taylor
  rescalings, and the prescribed endpoint terms
  \(p_{x_A}=(I-P_A)\dot x_A\) at their respective layers.
  These depend only on horizontal variables at the end.
  The remainder has squared norm at most \(C_r G\) with
  \[
      1/(m B_j)\le G\le C d_j/(m B_j),\qquad
                      \mathbb E[1_{\rm gate}G]\le C/(m B_j).        \tag{8}
  \]
  It suffices that the upper bound hold on the gate.
  The coefficients use links only in the square and the
  interval. The approximation of the constant term on
  the gate can be taken to any prescribed inverse power
  of \(m\). This last convention allows the input accuracy
  to be higher by a fixed power at each invocation.

For \(j=0\) the first assertions are identities. At a bottom
square use \({\rm un}(P_C D P_C')\) as in VerticalChannels.
At either end of its linear differential the perpendicular
part is exactly the corresponding endpoint term of (1) of
MatchedProducts. The remaining sandwiched differential
costs \(C_r/\sqrt{m B_0}\) by VerticalChannels §3:
projection variation gains \(\theta_0\) from the adjacent
match, and a diagonal derivative costs \(C_r/\sqrt{mb}\).
All terms with at least two raw increments cost
\(C_r\theta_0^2\). This proves (8) with \(G=1/(m B_0)\).
For a larger \(A\) at \(j=0\) use (3) with these bottom
matrix factors between the lifted columns. The aggregation
calculation in §5 below with one constituent per subsquare
and \(d=1\) proves the same claim. Its only concentration
input then is (5) at \(h=1\), so this base case does not
use any higher-level comparisons.

## 3. First improve the displacement on the preceding squares

Fix \(1\le j\le J\) and assume §2 at \(j-1\). For \(A\)
of side at least \(w_j\) let \(P\subset A\) be one of its
\(w_{j-1}\)-squares. We need
\[
             \|U_{P|A}^{[h]}-U_A^{[h]}\|_2
                       \le C/\sqrt{B_j}\qquad (1\le h\le d_j).    \tag{9}
\]
Use the elementary translation
\(\tau_\nu f=U_{P|A,\nu} f'\bar U_{A,\nu}\) at the common
corner for \(\nu=k,t\). Let \(D(h)\) be the larger of
\(\|1-\tau_\nu^h 1\|_2\), with \(D(0)=0\).
Start with the average of \(\tau_k^a 1\) over \(0\le a<r\).
In both vertical strings replace the elementary products
by level \(j-1\) full blocks and one possible final partial
block. At the \(P\) ends retain the two lifts. Call this
new average \(\Phi_r\). At \(r\le d_j\), by (7) for products
at the preceding level the change costs in norm at most
\[
          C\sqrt r\,\log(2m)/B_{j-1}\le C/\sqrt{B_{j-1}}          \tag{10}
\]
for large \(m\), since \(r\le m\) and \(B_{j-1}/m\) grows
by a fixed power.

For \(\Phi_r\) the one-step cost satisfies
\[
     \mathbb E|\Phi_r-\tau_t\Phi_r|^2
       \le C\left[\frac{1}{r B_{j-1}}+
                  \frac{1+r/d_{j-1}}{m B_{j-1}}\right].           \tag{11}
\]
We verify the use of the product lemma here. The matrix
representing the \(a\)-term is the product of the intrinsic
\(P\)-blocks upwards, the horizontal joining matrix
\[
                         x_P(a) z_{PA}(a)x_A(a)^* ,
\]
and the intrinsic \(A\)-blocks back down by adjoints. Its
two outside columns are \(x_P(0) z_{PA}(0), x_A(0)\).
At \(a=0\) just the horizontal join is used. This is in a
single tangent slice for translation in \(t\). By (4) the
joining matrix has the horizontal estimate of MatchedProducts.
Column phases at an end do not change its projector.

Use the variable-polynomial comparison of BandedFlux §§2,5,
projecting on the two outside lines of the other slice.
At the external \(t\)-comparisons, the physical overlaps
give the required phases up to \(O(\theta_0^2)\). Indeed
each bottom column overlap weights the corresponding
unit phase by a modulus \(1-O(\theta_0^2)\) in normal gauge,
and the unweighted means have norm at least \(1-C\theta_0^2\).
A lift at \(P\) simply conjugates the two endpoint actions
by the stated \(z\)'s. Thus by ThinCells (11) the one-step
squared error is bounded by a constant times the integrated
squared nonconstant norm plus \(O(\theta_0^4)\) and negligible
errors. The latter include the correction of polynomial
values and the exceptional normal comparisons. The same
gate on both slices is used before estimating any pair
exceptions.

For the integrated norm apply MatchedProducts (6) with
\(B_{j-1}\). The horizontal labels are the exact \(a\)'s,
so their squared probability sum is \(1/r\).
The vertical labels can be closed intervals
\([u d_{j-1},(u+1)d_{j-1}]\) in the two squares separately.
There are at most \(C(1+r/d_{j-1})\) labels with probability
at most one. A variable can occur in at most two consecutive
block intervals on each of the two strings, plus the join.
A horizontal label includes its whole height in the larger
square, covering both endpoint terms incident to that join.
It thus includes only one possible horizontal label at a
given coordinate. These choices give both bounded incidence
conditions even for the partial block. By (8) the summed
\(G\)'s are bounded on the gate, since
\((1+r/d_{j-1})d_{j-1}\le2m\).
The bound without the exterior match in MatchedProducts
controls the negligible normal exceptions. This proves (11),
also after swapping \(k,t\).

Use the self-adjoint elementary kernel as in VerticalChannels
§4. Multiplying the right side of (11) by \(2h\) bounds
the squared variation over \(h\) steps. For \(r=\max(1,
\lfloor h/K\rfloor)\), \(K\ge2\) fixed, this is at most
\(C_K/B_{j-1}\) since \(h\le d_j\le m\) and
\(h^2\le m d_{j-1}\). Pay (10) and the change to the original
average twice to get
\[
              D(h)\le 2\max_{a<r}D(a)+C_K/\sqrt{B_{j-1}} .
\]
For any \(\lambda>0\), choosing \(K\) large gives
\(D(h)\le C_\lambda h^\lambda/\sqrt{B_{j-1}}\) by induction.
Take \(\lambda<\epsilon/(8J+8)\) to get (9). The normal
connections in this whole argument use (3).

## 4. Construction and long-product comparison

On an interval of length \(h\le d_j\), split from its start
into full intervals of length \(d_{j-1}\) plus one possible
final partial interval. For each of the \(n\) subsquares
\(P\) of side \(w_{j-1}\) let \(T_P\) be the ordered product
of the preceding level's matrix factors on these intervals.
There are at most \(N_j\) intervals and \(n\ge N_j\).
Write \(y_P=x_P z_{PA}\). Set
\[
         a_P=y_P(0)^* T_P y_P(h),\quad
         M=\frac1n\sum_P a_P,\qquad Q_{A,j}(h)={\rm phase}(M).      \tag{12}
\]
These are unit terms \(a_P\) since the lines match. Full
blocks reverse by induction and the equal split. For
shorter intervals the possible unequal split need not
reverse under a geometric reflection, which is why full
blocks were singled out in §2.

By the preceding product estimates and (5), on the gate
all \(a_P\)'s are within \(C\sqrt{h/B_0}\) of the straight
corner transport \(V_{*,A}^{[h]}\). In particular
\(|M|=1-O(h/B_0)\) and is at least \(1/2\). By (7) for
the preceding products and (9), each \(a_P\) differs
from \(U_A^{[h]}\) by at most \(C/\sqrt{B_j}\) in \(L^2\).
Therefore
\[
     R_A^2=\frac1n\sum_P |a_P-Q_{A,j}(h)|^2
       \le C h/B_0\quad\text{on the gate},\qquad
                  \mathbb E R_A^2\le C/B_j .                     \tag{13}
\]
Use least squared distance to unit quaternions.

We also need the smaller accumulated error (7). First
temporarily replace the \(a_P\)'s by \(U_{P|A}^{[h]}\)
and call the phase of this mean \(D_h\). The replacement
costs \(C\sqrt h\log(2m)/B_{j-1}\) in \(L^2\) and
\(C h\log(2m)/B_0\) on the gate, by the preceding product
estimates, the triangle inequality and phase regularity.
The complement contributes negligibly. As with (12) use
a straight fallback for \(D_h\).

For every join of lengths \(u,v\) with \(u+v\le d_j\),
\[
    \|D_{u+v}-D_uD'_v\|_2
            \le C\sqrt{u+v}/B_j,\qquad
    |D_{u+v}-D_uD'_v|\le C(u+v)/B_0\quad\text{on the gate}.        \tag{14}
\]
Use the mean-of-products covariance identity from
VerticalChannels §5. Each first fluctuation is bounded by
\(C\sqrt{u/B_0}\) on the gate by (5), and the second has RMS
with \(L^2\) bound \(C/\sqrt{B_j}\) by (9). For the pointwise
claim use (5) for both. The primed factor starts at the
intermediate height. For the one-step difference \(D_1-U_A\)
one must account for taking means twice: (3) averages all
bottom terms directly whereas \(D_1\) normalizes within each
\(P\) first. Changing each inner mean to its phase costs
at most \(C/B_0\) on the gate by (5), hence in \(L^2\) as
well. Here \(U_P\) uses all bottom terms in \(P\), so all
groups have the same cardinality. Two successive polar
means need not agree exactly.

For a power-of-two length \(h\), join successively at equal
dyadic lengths. In thermal \(L^2\), compare the two prescriptions
on all the \(h/(2d)\) intervals at a single join \(d+d\)
by ReversibleChains (3). Each prescription on a \(2d\)
interval is reversible, as the \(D\)'s refer to elementary
products. This costs at most \(C\sqrt h/B_j\) for that
scale by (14). The one-step comparison is also reversible,
so repeating it costs \(C\sqrt h/B_0\). Pointwise on the gate
use plain telescoping at cost \(C h/B_0\) per scale.
For arbitrary \(h\), first split into the consecutive powers
of two of its binary expansion. The extra joins cost at
most \(C\sqrt h\log(2m)/B_j\) in norm and \(C h\log(2m)/B_0\)
on the gate by (14). The power-of-two costs sum within
these same bounds by geometric summation of square roots
and additivity of lengths. Restoring the \(a_P\)'s proves
(7) and the gate estimate. Reversibility of the actual
full blocks (12) now extends (7) to strings of them as
stated in §2.

## 5. Aggregation of the Taylor estimates

Assume the bounds of §2 for the constituent factors in \(T_P\).
In the base case of (3) take one bottom constituent in each
\(P=C\), \(j=0,\ h=1\), using \(B_0\) throughout and one
piece in place of \(N_j\). In this case the analogue of (13)
follows from the one-step estimate (5). Below write \(B_{\rm in}\)
for \(B_{j-1}\) or this base-case \(B_0\). The input
\(G\)-weights have sum \(S_P\) within \(P\). On the common gate
\[
            S_P\le C d_j/(m B_{\rm in}),\qquad
    \mathbb E[1_{\rm gate} S_P]\le C N_j/(m B_{\rm in})           \tag{15}
\]
with \(N_0=1\) here. This follows by adding (8) since
\(N_j d_{j-1}=d_j\). No relationship between the random
weights of different constituents is required.

Use MatchedProducts (3) on \(T_P\). The elementary endpoint
column may be lifted for evaluating this expansion. Indeed
\((I-P_P)\dot y_P=(I-P_P)\dot x_P z_{PA}\), since the
variation of the right lift lies along the same line. Thus
the two perpendicular matrix terms of the product remain
unchanged. In particular they can be written using only
the intrinsic data in \(P\). The expansion of the polynomial
product consists of its constant, the two free-end terms
and a nonconstant remainder \(R_P'\) satisfying
\[
                          \|R_P'\|_{b/r}^2\le C_r S_P .            \tag{16}
\]
This remainder involves **only** microscopic variables in
\(P\) on the stated interval. This is true also of its
endpoint heights. Its coefficients may be evaluated at
correlated base points across the squares.

Insert the polynomials for the lifted columns into (12),
writing \(\omega_P=y_P^*\dot y_P\), an imaginary quaternion
polynomial with nonconstant norm \(O_r(\theta_0)\).
The scalar \(a_P\) has expansion
\[
  a_P -\omega_P(0) a_P + a_P\omega_P(h)
                  +y_P(0)^* R_P' y_P(h) + \mathcal E_P .        \tag{17}
\]
Here \(\|\mathcal E_P\|_{b/r}\le
C_r(\theta_0^2+\theta_0\sqrt{S_P})\).
The latter is at most \(C_r/B_j\) by (15) and \(d_j\le m\).
To check (17), the two free-end terms vanish when sandwiched
by the fixed \(y_P\)'s. The two column differentials against
the constant product give exactly the angular terms up to
the arbitrarily small constant error. Terms with a column
differential and a free-end variation cost
\(O_r(\theta_0^2)\). Use (16) at bounded rescaling for the
product with a varied column, giving the additional
\(O_r(\theta_0\sqrt{S_P})\). All higher column terms use
(4). Thus the claim with the more general bound follows
even without comparing \(S_P\) to \(\theta_0^2\).
In the displayed sandwiched remainder the columns are frozen
as constants.

Average (17) over \(P\). The sandwiched remainders are
orthogonal in the nonconstant Taylor norm, since they use
disjoint variables. Their squared cost is at most
\(C_r n^{-2}\sum_P S_P\). The angular terms have mean
\[
                   -\omega_A(0) M+M\omega_A(h)
                       + O_r(\theta_0 R_A),                      \tag{18}
\]
where \(\omega_A=x_A^*\dot x_A=n^{-1}\sum_P\omega_P\).
Indeed use (2) and subtract the scalar mean \(M\) from
each \(a_P\) in the error. The Euclidean RMS about \(M\)
does not exceed \(R_A\). This step uses triangle and
Cauchy–Schwarz even for increments containing a path used
by several endpoint lifts. It does not apply orthogonality
to them.

Take the polynomial normalization of this quaternion mean.
Above modulus \(1/2\) the true derivative takes the two
main angular terms of (18) to
\(-\omega_A(0) Q_{A,j}+Q_{A,j}\omega_A(h)\).
The truncated formula can approximate the value and this
derivative to any prescribed inverse power: on the gate
\(1-|M|^2\le C m/B_0\), a negative power of \(m\).
Use the same inverse-square-root series as VerticalChannels
(7). The full nonconstant mean increment has norm
\(O_r(1/\sqrt{B_j})\) by (15)–(18). Expanding the fixed-degree
polynomial in this increment, terms of degree at least two
cost \(C_r/B_j\), by the rescaled multinomial bound. Use
the same product rule with the two outside columns in (6).
The leading angular terms leave exactly the two perpendicular
terms of MatchedProducts (1). All other nonconstant terms
have squared norm at most \(C_r G\) with
\[
     G=\frac1{m B_j}+\frac{R_A^2}{B_0}+
                                      \frac1{n^2}\sum_P S_P .     \tag{19}
\]
Here \(B_j^{-2}\le1/(m B_j)\). All constant errors used in
the argument can be made smaller than any specified inverse
power at this level. For example choose the previous constant
accuracy higher by ten powers than needed, and truncate all
new scalar formulas to that higher accuracy. Only polynomially
many factors enter a single product, all other combinations
are averages, isometric sums or bounded operations, and
\(J\) is fixed. The new polynomial still uses only its
own square and interval.

By (13), (15), \(n\ge N_j\) and \(B_{\rm in}\ge B_j\),
(19) has both bounds (8). The cardinality inequality is
essential for the mean cost of the last term:
\(n^{-2}n N_j/(m B_{\rm in})\le1/(m B_j)\).
This closes the induction.

## 6. The long fan and the two axes of extrapolation

Write \(B=B_J,\ d=d_J\). Use the grid of §1 and the same
horizontal normalized transports of length \(4m\) as
BandedFlux. At the large square use its own elementary
rule (3) in \(k,t\). Consider the fan paths in BandedFlux
§6 with \(N\le m,\ 1\le h\le N\sqrt{m d}\).
Block each turn by cutting it at the multiples of \(d\)
in the corresponding height interval and using (6) at level
\(J\). For downward turns take the ordered adjoints. Thus
each turn has at most two partial pieces, the rest full.
Keep the original endpoint translations. With \(r\le h\)
the uniform random height range, the sum of squared usage
probabilities for axial edges is at most
\(C(1+\log N)N/r\) and for vertical bands at most
\(C(1+\log N)(1+r/(dN))\). Use (7) of BandedFlux with
\(d\) replacing \(s\), enlarging the constant if the two
band boundaries are counted on both sides.

The product estimate MatchedProducts (6) now proves directly
the blocked one-step bound
\[
             C\left(\frac{(1+\log N)N}{r B}
              +\frac{(1+\log N)(1+r/(dN))}{mB}
              + B_0^{-2}\right).                                \tag{20}
\]
Here are the hypotheses for this use. The vertical labels
are column and closed band, containing all inputs in one
square over that band. The horizontal labels are the original
axial edge and exact height, with both endpoint squares
and the strip between them. Thus each link can occur in
boundedly many labels and in boundedly many factors of one
word. Each path uses each column for at most one monotone
turn. The horizontal factors have norm-one values with
nonconstant polynomial cost \(O_r(\theta_0)\) by (4) and
the raw lead bounds; the vertical factors satisfy (8).
The sum of their worst squared weights is bounded by
\[
         C\left(\frac{m}{B}
              +\left(m+\frac{m\sqrt{m d}}d\right)
                         \frac{d}{mB}\right)\le C'
\]
since \(d\le m\). The endpoints in (20) are handled as
in (11), using the two common columns and (3), and the
same gate on either slice. This accounts for \(B_0^{-2}\).
All tests take place in a polynomial region since
\(h\le m^2\). The exchanged orientation holds as well.

The \(h\)-step bound is at most \(2h\) times (20) by the
self-adjoint elementary kernel. Take \(r=\lfloor h/K\rfloor\)
for \(h\ge2K\), \(K\ge16\). Then
\(h/r\le2K,\ h/m\le N,\ hr/(mdN)\le N\), and \(h/B_0\le N\).
Thus the variation in norm is at most
\(C_K\sqrt{N(1+\log N)/B}\).
Replacing the blocked fan by its original version costs
at most
\[
      C\sqrt{r(1+\log N)}\,\log(2m)/B
                 \le C'\sqrt{N(1+\log N)/B}                     \tag{21}
\]
by (7) for products, since the total turn length is
at most \(2r\), there are \(O(1+\log N)\) turns, and
\(r/N\le m\) while \(B/m\) grows by a power.
The joins in the original version are exact.
For \(h<2K\) use the one-step estimate on the straight
axial path alone with cost \(C N/B\) and iterate as above.

The height induction of BandedFlux §6 applies with
\(\sqrt{m d}\) in place of \(m^{3/4}\). In detail, when
a dyadic turn is moved past a prefix of length \(p\), its
nonzero height is smaller than \(h\) and at most
\(8 p r/N\le p\sqrt{m d}\). Both end sweeps, followed by
the translation at the sampled height less than \(r\),
cost at most \(C'_\lambda C_\lambda r^\lambda
\sqrt{N(1+\log N)/B}\) under the induction hypothesis.
The constant \(C'_\lambda\) is independent of \(K\) by the
geometric sum in prefix scales. Choose \(K\) so that
\(2C'_\lambda K^{-\lambda}\le1/2\), and use (20)–(21)
between the two comparisons. Thus the original rectangle
has chord distance in \(L^2\) at most
\[
         C_\lambda h^\lambda\sqrt{N(1+\log N)/B}.
\]
Take \(N=m,\ R=4m^2,\ H=2\lfloor m\sqrt{m d}/2\rfloor\),
\(h=H\) and \(\lambda=\epsilon/32\). This distance tends
to zero since \(H\le m^2\) and \(B\ge m^{1+\epsilon/4}\).

At the two ends the elementary \(t\)-connections have
reflected supports in \([-m,0]\) and \([R,R+m]\), and
a center cut multiplies each crossing (3) by \(-1\).
Therefore BandedFlux §7 applies: close \(t\) by Hölder
at the even height \(H\) to get the winding pair correlation
at least \(2^{-L/H}/4\), then extrapolate in \(i\) between
the reflected slabs. The buffered midpoint bound gives
\(q_L\ge2^{-4}\exp(-C L^2/(RH))\). Now
\[
              RH\asymp m^{4-2^{-J-1}},
\]
which proves (1). The sector consequence follows from
AnisotropicFlux §6 by choosing \(p<4-\nu\) with
\(\pi/(2p)\) inside the prescribed angle, reducing \(\nu\)
as necessary.

## 7. Checks and limits

Use `check_nested_blocks.py` and the scripts in
VerticalChannels and BandedFlux. The nested tests include
78 exact scale relations, 2,208 covariance checks,
784 reversals of full blocks and 2,026 active-set tests.
One partial-block reversal discrepancy is about .42, and
successive polar averaging can disagree with the direct mean.
The two tests address respectively the restriction on the
reversible comparison and the separate one-step charge
in §4. The synthetic matrices do not model Wilson probabilities.
The gate, thermal and counting arguments are on paper.
Constants can grow with \(J,\epsilon^{-1}\). Taking infinitely
many levels at a fixed \(b\) is not justified.
