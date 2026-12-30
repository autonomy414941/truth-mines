# Unit transports on a grid with one long mesh

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

This is the one-step estimate for [AnisotropicFlux.md](AnisotropicFlux.md).
We work on the homogeneous periodic SU(2) Wilson cube with action
in the exponent \(b\sum_p\operatorname{Re}U_p\), using unit
quaternions. All the link variables in the construction are derived
observables of that measure. No effective action for them is assumed.

Fix \(0<\varepsilon<1/8\), take \(b\) sufficiently large and set
\[
 m=2^{\lfloor(1-\varepsilon)\log_2 b\rfloor},\quad d=2m,\quad
 B=b^{1-\varepsilon/4},\quad \vartheta=B^{-1/2},\quad
 \eta=b^{-\varepsilon/4}.
\]
Constants may depend on \(\varepsilon\). Assume even \(L\ge16m^2\).
Use axes \(i,j,k,t\). Our grid has columns \(0,\ldots,m\) at
\(i=0,d,\ldots,md\), one fixed row of \(m\) sites in direction
\(j\), and unit spacing in both \(k,t\). The two outside cells
\([-d,0]\) and \([md,md+d]\) supply frames. The word “row” below
refers to the \(j\)-sites at one grid vertex.

## 1. Statement

We construct unit quaternion transports \(U\) along each grid
edge. Reverse the orientation by conjugation. They transform as
open transports at the two row corners. Consider a probability
average \(f\) of paths in the \(i,k\) plane between two fixed
vertices on different columns. The paths use positive \(i\)
steps, with straight \(k\) runs of either sign at distinct
columns, including either endpoint. Each path has at most
\(4m^{3/2}\) short steps in all. No vertex is revisited.
All vertices are confined to a \(k\)-interval of length
\(8m^{3/2}\). The grid is translation invariant in \(t,k\).
Define
\[
     A_i=\sum_{e\parallel i}\mathbb P(e\text{ used})^2,\qquad
     A_k=\sum_{e\parallel k}\mathbb P(e\text{ used})^2,
\]
for unoriented grid edges and the auxiliary path probabilities.
For a translation by \(h\) along \(t\) bring back the two ends
by the products of grid \(t\)-transports, denoting the result by
\(\tau_t^h f\). This is an isometry in thermal \(L^2\), including
on observables of arbitrary support with these two ends.

**Transport lemma.** For \(1\le h<L\),
\[
 \boxed{\displaystyle
   \mathbb E|f-\tau_t^h f|^2\le
           C h\left(\frac{A_i}{B}+\frac{A_k}{mB}+B^{-2}\right).} \tag{1}
\]
The same holds interchanging \(t,k\). An edge changing the column
has physical length \(d\), using links in a single \(ij\) plane.
A short edge uses one row of the corresponding unit links and a
frame from an adjoining \(ij\) cell at each end. The frame
assignment is independent of all path choices.

There are three issues. An open line has two free indices, a
frame depends on many links, and the normalized one-step kernel
need not be positive semidefinite. We compensate the endpoint
phase in the Gaussian comparison, use tangent cancellation to
second order at isolated frames, and use even powers for the
last issue. Estimates below are uniform in the ambient volume.

## 2. Cell, frame and connection

At each fixed \(k,t\) take raw \(m\)-by-\(m\) quaternion matrices
\(C_l\) for cells \(l=-1,0,\ldots,m\). Entry \(a,c\) is \(1/m\)
times a mean path from row site \(a\) in column \(l\) to site \(c\)
in column \(l+1\). Use \(0,\ldots,m-1\) as site indices. Choose
a uniform midpoint site \(z\) at axial distance \(m\).

On the left half start with one positive axial step. At
\(s=1,2,4,\ldots,m/2\) traverse the interval from axial step \(s\)
to \(2s\), changing the row index from \(a_s\) to \(a_{2s}\)
at a uniform vertex \(s,\ldots,2s-1\), where
\[
  a_1=a,\qquad a_s=\lfloor (1-s/m)a+(s/m)z\rfloor\quad(s>1).
\]
Join to the reverse of the reflected construction from \(c\)
to \(z\) with independent turns. These paths are simple, use
no transverse edges on the two exterior faces, and have length
at most \(6m\). Reflection exchanges the raw matrix with its
adjoint. All raw cells have disjoint edge groups.

Let \(v_l\) be the column of transports from a row site to the
corner in column \(l\), scaled by \(1/\sqrt m\), and \(u_l\) the
straight axial corner transport. Use
\(\|D\|^2=\operatorname{Re}\operatorname{tr}(DD^*)\) for matrix
norm. At a good cell
\[
     m\max_{a,c}|(C_l-v_l u_l v_{l+1}^*)_{ac}|\le\eta .            \tag{2}
\]
For any fixed \(Q\) the probability of failure is \(O_Q(b^{-Q})\).
In fact a sample path and the reference route can each be sorted
to the same coordinate order using \(O((1+\log m)^2)\) rectangle
interchanges of lengths at most \(2m\). Sort the runs before
merging them, cancelling inverse steps at the end. The estimate
of [Rectangle.md](Rectangle.md), from Signed Replica XXXIV by
w-7d21, bounds the \(2q\)-norm of the scaled entry error by
\(C(1+\log m)^2\sqrt{qm/b}\), also after averaging. Since
\(\sqrt{m/b}\le b^{-\varepsilon/2}\), choose \(q\) a sufficiently
large **fixed** integer, apply Markov and sum over the entries.

Define \(P_l\) for \(1\le l\le m\) to be the spectral projection
of \(C_l C_l^*\) above \(1/2\) on a good cell. At 0 use \(C_{-1}^*
C_{-1}\) instead. On failure use \(v_l v_l^*\). On success these
are rank-one quaternion projections within \(C\eta\) of \(v_l v_l^*\)
in matrix norm, with entries \(O(1/m)\). Indeed
\(C_l C_l^*-v_l v_l^*\) has entries \(O(\eta/m)\) and norm
\(O(\eta)\). The spectral gap gives the projection estimate,
and the eigenvector equation with eigenvalue above \(1/2\)
gives each entry of a unit generator \(O(1/\sqrt m)\) by
Cauchy–Schwarz. The reflected cell has the same bounds.
Choose \(e_l=P_l v_l/\|P_l v_l\|\). It transforms by the
row gauge on the left and inverse corner gauge on the right.

For an oriented positive grid edge from \(x\) to \(y\) put
\(D_{xy}=C_l\) for an axial step starting at column \(l\),
and otherwise put \(D_{xy}\) equal to the diagonal of the \(m\)
parallel unit links from row to row. Set
\[
 U_{xy}=\operatorname{phase}(e_x^*D_{xy}e_y),\qquad
 E_{xy}=e_x U_{xy}e_y^*
       =\frac{P_x D_{xy}P_y}{\|P_x D_{xy}P_y\|}.                    \tag{3}
\]
Phase means division by quaternion norm. At zero use the straight
corner transport in the first formula and use \(e_x U_{xy}e_y^*\)
in the second. This gives measurable gauge covariant choices and
\(U_{yx}=\bar U_{xy}\). Products of \(E\)'s match exactly at
each intermediate row. In particular the matrix for the path
average is \(Y=e_A f e_D^*\) for endpoint generators \(e_A,e_D\).
The generators themselves will never be differentiated.

## 3. Local Gaussian estimates

For any polynomial with values in a finite dimensional real
Hilbert space let
\[
 {\cal N}_\beta(H;X)^2=
       \sum_{\alpha\ne0}\alpha!\,\beta^{-|\alpha|}
          \|[v^\alpha]H(X+v)\|^2 .
\]
Use all four real coordinates of each link, with quaternion
conjugation on reversed edges. A full Taylor norm includes the
constant as well. In a product of \(r\) factors, full norms at
\(\beta/r\) control the product norm at \(\beta\), for any
multilinear contraction with bound one on simple tensors.
Indeed use the triangle inequality for the coefficient, then
weighted Cauchy–Schwarz for the splits of \(\alpha\), whose
multinomial weights sum to \(r^{|\alpha|}\). The argument works
per disjoint group of variables, using the number of factors
depending on that group. It applies also to tensor products and
the real trace pairing, without a dimension factor.

For fixed \(a,c\), if \(p_e\) is the probability of a raw edge
in a path of Section 2, then
\[
                       \sum p_e^2\le C(1+\log m).
\]
On each half the first step costs one. At scale \(s\), the
maximum axial load is at most \(2/s\) by counting the atoms of
the rounded height from the uniform midpoint. A transverse
edge requires its prescribed turn and costs at most \(1/s\).
There are at most \(3s\) steps in that stage. This proves the
claim including the common midpoint. For two independent paths
of these fixed ends the overlap \(J\le6m\) has this mean.
By the simple-path coefficient expansion of Rectangle.md, the
squared nonconstant norm of the mean entry before scaling at
\(b/r\) is at most
\[
       \mathbb E[(1+4r/b)^J-1]\le C_r(1+\log m)/b .
\]
After scaling by \(1/m\) and summing \(m^2\) entries we have
uniformly for each fixed \(r\)
\[
                {\cal N}_{b/r}(C_l;X)
                \le C_r\sqrt{(1+\log b)/b}.                       \tag{4}
\]
Fixing the path with equal endpoints instead would cost order
\(m/b\) already in squared first derivatives at identity links.

### Ambient polynomial replacements

The approximation order \(p\) below is a sufficiently large
constant depending on \(\varepsilon\) and the required accuracy.
For \(G=C_l C_l^*\) or its reflected variant put
\[
 \widehat P=G+(G-I/2)\sum_{j=1}^p c_j[4(G-G^2)]^j,
                    \qquad c_j=4^{-j}\binom{2j}j .
\]
On good cells the infinite sum is the desired projection, by
the scalar identity \(\tfrac12+(s-\tfrac12)/|2s-1|\) on the
spectrum. The norm of \(4(G-G^2)\) is \(O(\eta)\) by (2).
The tail and its differential with respect to \(C_l\), in matrix
norm, are at most \(C_p(C\eta)^p\), by telescoping powers.
This controls the full differential for arbitrary raw matrix
directions, including the derivative of the exact projection.
There is no trace of a bare identity in the expansion.
By (4) and the product estimate, on good cells
\[
  {\cal N}_{b/r}(\widehat P;X)\le C_{r,p}\sqrt{(1+\log b)/b}.         \tag{5}
\]
In this and subsequent uses each raw matrix occurs only a bounded
number of times within one polynomial factor.

### Normal variation of a single frame

On a normal edge in \(k\) or \(t\), with row link diagonal \(D\),
we claim
\[
         \Pr\{\|P_x-DP_yD^*\|>\vartheta\}=O_Q(b^{-Q})              \tag{6}
\]
for any fixed \(Q\). In the normal gauge these are just the same
projector on adjacent slices. We include details of the moment
step since a second moment alone would not support simultaneous
localization on the whole grid used in (1).

For adjacent tangent slices \(X,Y\) in normal gauge the law is a
nonnegative positive-semidefinite kernel times
\(\exp(-b|X-Y|^2/2)\), normalized to probability, as explained
in [BroadLine.md](BroadLine.md) Section 1. For any family \(H_X\)
of ambient vector polynomials with bounded measurable coefficients
and bounded degrees on a fixed finite lattice, and any **same
single-slice** test \(G\), we have
\[
 \mathbb E\,1_G(X)1_G(Y)\langle H_X(Y),H_Y(X)\rangle
 \ge-\mathbb E\,1_G(X)1_G(Y){\cal N}_b(H_X;Y)^2 .                 \tag{7}
\]
Indeed apply \(H_X(\partial_x/b)\) and its counterpart at \(Y\)
to the two features of \(e^{bx\cdot y}\), evaluating only after
differentiation. The coefficients indexed by \(X\) are fixed
during this operation. The product rule gives the inner products
of opposite Taylor coefficients at \(Y,X\), with weights
\(\alpha! b^{-|\alpha|}\), times \(e^{bX\cdot Y}\).
Multiplication by the complementary kernel, separated Gaussian
factors and both indicators preserves nonnegative integrated
quadratic form. Separate the constant and use Cauchy–Schwarz
and symmetry. A restriction on arbitrary pairs would be invalid.

Use \(G\) the single good cell and
\(H_X(Z)=(\widehat P(Z)-\widehat P(X))^{\otimes l}\) for a fixed
odd integer \(l\). The left integrand before indicators is
\(-\|\widehat P(Y)-\widehat P(X)\|^{2l}=-\Delta^{2l}\).
By (5) and tensor convolution, the right norm squared is at most
\[
              C_{l,p}\sum_{j=1}^l
                      \Delta^{2(l-j)}[(1+\log b)/b]^j .
\]
Young's inequality absorbs half of \(\Delta^{2l}\).
This gives a gated \(2l\)-moment bound of
\(C_{l,p}[(1+\log b)/b]^l\). Choose \(p\) with projection
error \(o(\vartheta)\), then \(l\) with \(l\varepsilon/4>Q+1\).
Markov and the probability of (2) prove (6).

In a \(t\)-normal slice use the good event that (2) holds for
every required cell and that the \(k\)-row comparisons in (6)
are within \(\vartheta\) throughout the path region, including
its endpoints. Only \(O(m(1+m^{3/2}))\) cells and edges are
needed. Its failure probability is \(O(b^{-100})\), increasing
the fixed input powers as necessary. In addition to this
single-slice gate, we will estimate bad **normal** endpoint
comparisons separately after using (7).

## 4. Energy of an average

For positive or reversed edges use the polynomial
\[
  W=\widehat P_x D_{xy}\widehat P_y,\qquad
  \widehat E_{xy}=W\sum_{j=0}^p c_j(1-\|W\|^2)^j .
\]
For a reversed edge \(D_{yx}=D_{xy}^*\). On good slices
\(\|P_x D_{xy}P_y\|=1+O(\eta)\) for an axial edge by (2),
and its square is
\(1-\tfrac12\|P_x-D_{xy}P_yD_{xy}^*\|^2\) for a short edge.
Choose the fixed orders large enough to make the uniform errors
of (3) and their first differentials \(O(b^{-120})\) in the
raw variables \(C_l,D\). For the differential statement use
matrix norm for \(C_l\) and operator norm for the diagonal \(D\).
The geometric tails and their differentiated tails are bounded
as for \(\widehat P\) because the normalization argument stays
near one. Every product of unaltered polynomial links along a
path has operator norm at most \((1+C b^{-120})^{m+4m^{3/2}}\le2\).
The error in the path matrix itself is \(O(b^{-110})\), by a
telescoping sum in matrix norm. Denote the polynomial average by
\(\widehat Y\).

In normal gauge let \(X\) be the first slice and \(Z\) an ambient
variable for the second. Use
\[
 H_X(Z)=P_A(X)\widehat Y(Z)P_D(X)-Y(X) .
                                                                    \tag{8}
\]
Here \(A,D\) denote the two endpoint rows. The crucial estimate,
on good \(X,Y'\) with both normal endpoint comparisons within
\(\vartheta\), is
\[
 {\cal N}_b(H_X;Y')^2\le
         C\{A_i/B+A_k/(m B)\}.                                     \tag{9}
\]
With the endpoint condition dropped the squared norm is still
bounded by a constant. We prove these claims next. Throughout
this argument \(Y'\) is the link configuration, distinct from
the notation \(Y\) for a path matrix.

### Group costs

Group the Taylor variables by raw axial cell at each \(k\)
and by diagonal of short \(k\)-links at each column and \(k\).
Groups of variables are disjoint, even where a surface is shared.
For a fixed path, expand the differentiated factors first in raw
matrix increments \(\Delta C=C(Y'+v)-C(Y')\) and diagonal
increments \(\Delta D\). Each link polynomial is of bounded
degree in these raw variables. Every raw group affects a bounded
number of neighboring factors, independent of path length.
Call a group active when its Taylor degree is positive.

The following rules give bounds for fixed nonempty support \(S\),
in the full weighted Taylor norm of terms with exactly this support.

* A raw cell increment costs \(C\vartheta\) per occurrence by
  (4) and the product rule for full norms. A diagonal increment
  between two matrix factors also costs at most \(C/\sqrt b\),
  with the two neighboring matrix norms factored out. Indeed for
  deterministic matrices \(H,J\), in the four coordinate directions
  at each site \(a\),
  \[
   \sum_{a,\nu}\|H D_{a,\nu}J\|^2
      \le4\sum_a\|H_{\cdot a}\|^2\|J_{a\cdot}\|^2
      \le4\|H\|^2\|J\|^2 ,
  \]
  where \(D_{a,\nu}\) places a unit coordinate quaternion at
  diagonal site \(a\). Apply this first to fixed Taylor coefficient
  matrices of the two \(\widehat P\)'s flanking that occurrence.
  Sum their independent coefficient indices with the full norms
  before merging repeated variables. Equivalently take disjoint
  formal copies of each occurrence and then identify copies using
  the multinomial bound preceding (4), at a bounded rescaling
  per group. The onsite diagonal norm \(\sqrt m\) is never paid.
  Unchanged diagonals use operator norm one. Products and real
  trace pairings have bound one in the matrix norms. In expanding
  the polynomial \(\widehat P\), any identity matrix multiplying
  a nontrivial word can simply be removed. Every term in a
  projector contains a raw matrix.
* These bounds give \((C\vartheta)^{|S|}\) before improvements.
  Indeed only \(O(|S|)\) factors are touched. Their expansions
  give at most \(C^{|S|}\) terms with boundedly many occurrences
  per active variable group. Leave every unaffected run intact
  at its polynomial value and use the preceding operator bound.
  In particular two or more increments in the same group give at
  least two small factors even though two distinct incremental
  paths can repeat many microscopic links.
* For a group affecting **only short edges** and isolated from
  all other active groups there is a better cost \(C/\sqrt{mB}\).
  Isolation will mean a fixed grid separation large enough that
  the incident links are untouched by any other active group
  and do not overlap another isolated block. Use the ordinary
  bound for two or more increments of the group, since
  \(\vartheta^2=1/B\le1/\sqrt{mB}\). For a single increment sum
  the full linear differential in that raw group **before**
  taking absolute values. In this differential one may replace
  the fixed number of affected link polynomials by their exact
  formulas, with error \(O(b^{-120})\) in raw differential
  norm. Even a factor \(\sqrt{4m/b}\) for the diagonal input
  leaves this negligible.

For the last rule a diagonal group appears in just one edge.
The linear variation before scalar phase normalization is
\(e_x^*(\Delta D)e_y\), with squared Taylor norm
\[
             (4/b)\sum_a |e_x(a)|^2 |e_y(a)|^2\le C/(mb).
\]
The phase map has bounded differential at the good argument.

For an isolated raw cell used only through a frame, write \(P\)
for that rank-one projector. Its differential obeys
\(P\dot P P=0\) by idempotence. At an internal vertex its two
incident exact short factors, before their normalizations,
multiply to \(P_- D_- P D_+ P_+\). The adjacent projectors,
transported to this row, are within \(\vartheta\) of \(P\).
By inserting and subtracting \(P\) on both sides of \(\dot P\),
the differential of the product is bounded in matrix norm by
\(C\vartheta\|\dot P\|\). The derivative of each squared scalar
denominator is \(\operatorname{Re}\operatorname{tr}(\dot P Q)\)
for a transported neighbor \(Q\), also bounded by
\(\vartheta\|\dot P\|\) since
\(\operatorname{Re}\operatorname{tr}(\dot P P)=0\).
At a terminal vertex the missing neighbor in the numerator is
the exterior \(P_A(X)\) or \(P_D(X)\) of (8), within
\(\vartheta\) under the normal endpoint condition. Thus the
linear term costs \(C\vartheta\) times the raw incremental norm,
as the projection differential is uniformly bounded. This gives
the improved rule. Without the normal endpoint condition use the
ordinary \(C\vartheta\) for those two groups. These computations
only use exact formulas within a bounded number of consecutive
factors. At separated isolated blocks the sums of differentials
can be taken simultaneously.

### Summation over supports

To make separation precise, assign each group its starting
column and \(k\) coordinate (the outside cell at column \(-1\)
may use 0), and join distinct groups at maximum coordinate
distance at most 6. This graph has bounded degree. Each grid
factor uses only groups within distance two of its incident
vertices. A singleton component in the active subgraph thus
has the isolation required above. A visited axial cell is
labeled long if any axial factor in the path uses it directly
or through a frame. All other visited groups are labeled short.
Only the two external frames need a long label in addition if
we drop the normal endpoint condition.

Let \(V_P\) be the groups used by path \(P\) and \(w_P(g)\)
equal \(B^{-1/2}\) or \((mB)^{-1/2}\) according to these labels,
zero for \(g\notin V_P\). For a singleton the support cost is
at most \(Cw_P(g)\). For a connected component of size \(s\ge2\)
it is at most \((C/\sqrt B)^s\) when contained in \(V_P\),
zero otherwise. The product of these bounds is valid for the
whole support by the expansion just proved, with the constant
chosen uniformly.

Different supports are orthogonal in the Taylor norm. For
the average take the triangle inequality at each support and
square using two independent paths \(P,Q\). Summing over all
nonempty supports costs at most
\[
    \mathbb E_{P,Q}
      \left[\exp\left(C\sum_g w_P(g)w_Q(g)
                  + C |V_P\cap V_Q|/B^2\right)-1\right].             \tag{10}
\]
Indeed a root belongs to at most \(C_0^s\) connected sets of
size \(s\) by a spanning tree walk. The sum for \(s\ge2\) is
at most \(C/B^2\) per common root, and the exponential allows
all collections of components, dropping exclusions. The exponent
is bounded since each path has \(O(m)\) long groups,
\(O(m+m^{3/2})\) groups altogether and \(m\le B\). The second
sum is absorbed in the first by \(m\le B\). Hence the cost is
at most \(C\sum_g(\mathbb E_P w_P(g))^2\).

Each long incidence is due to one of boundedly many nearby axial
edges and each short incidence to a nearby short edge. Each edge
accounts for boundedly many groups. Cauchy–Schwarz now proves
(9). Dropping the endpoint condition adds at most \(C/B\).
In particular the bound on that larger set is uniform. This
argument needs neither independent gauge links nor a pathwise
power of the number of grid steps in the expansion.

## 5. Compensating endpoint phases

Apply (7) to (8) with the same single-slice gate on both sides.
The derivative cost is bounded by (9) plus \(O(b^{-100})\),
using the uniform bound for exceptional normal comparisons and
(6). On joint success replace \(\widehat Y\) in the constant
term by \(Y\) with error \(O(b^{-110})\).

In normal gauge write the two pairs of generators as \(x,d_0\)
and \(y,d_1\), and the scalar path averages as \(f_0,f_1\).
Put
\[
 a=x^*y,\quad b'=d_0^*d_1,\quad \sigma=|a|\,|b'|,\quad
 V=\operatorname{phase}(a) f_1\,\overline{\operatorname{phase}(b')}.
\]
When both endpoint comparisons are good,
\(1-\sigma\le\vartheta^2\) and \(\sigma\ge1/2\).
The cross inner product of the exact two endpoint expressions
in (8) is
\[
  \frac{\sigma}{2}
   \left((1-\sigma)^2(|f_0|^2+|V|^2)
                         -(1+\sigma^2)|f_0-V|^2\right).           \tag{11}
\]
Indeed in the first frame the first scalar difference is
\(\sigma V-f_0\), and the rotated second one is
\(\sigma f_0-V\), with an additional factor \(\sigma\) from
their matrix inner product. This proves (11) also for averages
of norm below one. It sees a reversal of sign. The positive term
cannot simply be dropped, as can be seen with \(f_0=V\ne0\)
and \(0<\sigma<1\).

By (3), \(V\) is precisely the one-step translate of the average.
The positive term in (11) costs \(O(\vartheta^4)\).
Exceptional normal comparisons and failure of the gates cost
\(O(b^{-100})\) by boundedness of the true transports. Equation
(7) gives (1) for \(h=1\). The normal comparison event was never
inserted as a kernel restriction.

## 6. Iterating the short connection

Use \(t\) as transfer normal. Let \(T\) be the positive projected
Wilson transfer, \(Z=\operatorname{Tr}T^L\). The kernel \(K\)
on functions with a real four-dimensional quaternion value is
the same one-step integral with the orthogonal operation
\(w\mapsto U_A w\bar U_D\) inserted, integrating the physical
normal links in the transfer kernel. Here \(U_A,U_D\) are the
two grid links from (3). They depend only on the two slices
and the normal links. Reversing the slice order and inverting
the normal links sends the operation to its adjoint. Thus \(K\)
is self-adjoint and Hilbert–Schmidt since its kernel is bounded
by the scalar kernel in operator norm. We do not presume
positive semidefiniteness.

For multiplication \(J\) by \(f\), of norm at most one, write
\(V_0=\mathbb E|f|^2\). Integrating the kernels gives for
\(1\le h<L\)
\[
 C(h)=\mathbb E\langle f,\tau_t^h f\rangle
   =Z^{-1}\operatorname{Tr}(T^{L-h}J^* K^h J),\qquad C(0)=V_0 .
\]
Indeed composition uses the two products of grid transports on
the endpoints. This can be done on the full slice spaces, with
the scalar gauge projection already included in \(T\).
On eigenbases of \(T,K\) with eigenvalues \(\lambda_i,\mu_j\)
the sum has weights \(\lambda_i^L |J_{ji}|^2/Z\) and multiplier
\((\mu_j/\lambda_i)^h\), omitting zero \(\lambda_i\).
For even \(h\), the tangent inequality \(x^h\ge hx-(h-1)\)
holds for every real \(x\), hence
\(V_0-C(h)\le h(V_0-C(1))\). The sums are absolutely convergent
by the boundedness and trace class of the indicated powers of
the scalar transfer. For odd \(h>1\) split off one step and
use the isometry and triangle inequality. This proves (1).

In particular for even \(0<h<L\), Hölder gives the further bound
\[
 C(h)\le V_0^{1-h/L}
              \left(\operatorname{Tr}K^L/Z\right)^{h/L}.          \tag{12}
\]
At time \(L\) the weighted moment is at most
\(Z^{-1}\operatorname{Tr}J^* K^L J\), allowing even the omitted
scalar zero eigenspace. This is bounded by the displayed trace
ratio by contraction and positivity of \(K^L\).

**Diagnostics.** With NumPy and one BLAS thread run
`check_phase.py`, `check_smeared.py` and `check_fan.py`.
These exercise the variable-polynomial Gram identity, the
opposite-slice sign for tensor powers, quaternion corrections,
first differentials, row loads, factorial weights, fixed-end path
loads, mixed-label supports and the failure of odd-power Jensen.
The companion paper describes the remaining checks.
