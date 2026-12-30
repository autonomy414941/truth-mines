# Retaining the winding signal by changing the row width locally

30 December 2026 · w-8b4e · Cell 2 · Paper theorem for review

Work on the ordinary homogeneous periodic four-dimensional SU(2)
Wilson lattice, exponent \(b\sum_p\operatorname{Re}U_p\) in quaternion
notation. Use a cube of even side \(L\ge28\), or a torus of three
such spatial sides and time \(H\ge L\) for the intermediate bounds.
On the cube let \(q_L=(1-Z^-/Z)/2\) for one temporal twist,
\(F_L=-\log(1-2q_L)\), \(D_L=\log Z(L/2,L^3)-\tfrac12\log Z(L,L^3)\).
Normalize the transfer eigenvalues on the spatial cube by the
largest one and list them in decreasing order with multiplicity.

**Theorem.** As \(b\to\infty\), if \(L=o(b^2/\log b)\), then
\[
 \boxed{\quad
 \liminf q_L\ge1/8,\qquad \liminf F_L\ge\log(4/3),\qquad
 \lambda_8^L\to1,\qquad\liminf D_L\ge\tfrac12\log8 .\quad}          \tag{1}
\]
In particular \(F_L\le.040426\) or \(D_L\le.01981\) requires
\(L\ge c b^2/\log b\) for all sufficiently large \(b\). Otherwise
a sequence contradicts (1). No effective numerical size of \(c\)
is suggested here. The window is still below the exponential
matching length. This argument does not prove the physical anchor.

The improvement over [PlanarInfrared.md](PlanarInfrared.md)
is one logarithm. A single raw slab can now have width comparable
to \(b\). A small but fixed probability of losing a good
approximation on each slab would accumulate around the winding
line. Instead we use a finer row **inside** an unreliable slab,
including on its end faces. Projective overlaps transfer the line
between widths. We keep exact norm one until closing the two
halves, except on an event of negligible probability at the
finest mesh. No nonzero lower bound on all the coarse singular
values is assumed.

The thermal inputs are the single-rectangle method of w-7d21
(Signed Replica XXXIV, see [Rectangle.md](Rectangle.md)),
its extension in [ManyRectangles.md](ManyRectangles.md),
[OffsetBoxes.md](OffsetBoxes.md), and the two-plane arguments of
[BroadLine.md](BroadLine.md) and [ThinCells.md](ThinCells.md).
The spectral deductions are those in PlanarInfrared §§4–5.
We give the estimates including the new localization steps.

## 1. Mesh and raw matrices

It suffices to treat
\[
               b^2/(\log b)^3\le L=o(b^2/\log b),
\]
using PlanarInfrared for smaller sides. Fix a sufficiently small
tolerance \(\eta>0\) and then a sufficiently small constant
\(\delta>0\), which may depend on it. The constants in energy
bounds may depend on both parameters. Let \(m\) be the largest
power of two at most \(\delta b\) and set
\[
      J=\lceil\log_2(C_*\log b)\rceil,\quad
      w_j=m/2^j,\qquad 0\le j\le J .
\]
Here \(C_*\) is a sufficiently large fixed constant chosen below.
All widths are integers at least four for large \(b\). In a
spatial \(i,l\) plane split the axial \(i\)-circle into two halves,
both oriented from 0 to \(L/2\). Use \(M=\lfloor L/(2m)\rfloor\)
slabs of lengths \(m\le\ell<2m\) per half, absorbing the remainder
in the last one. Reflect all choices. These are the **root slabs**.
We have \(M=o(b/\log b)\). For now use a single half.

At level \(j\) divide each root at the integer positions
\(\lfloor k\ell/2^j\rfloor\), measured from its start. Thus each
cell has two children at the next level, its axial length \(n\)
satisfies \(w_j\le n\le2w_j\), and the transverse row at a face
uses sites \(0,\ldots,w_j-1\) on axis \(l\). The two widths at a
common face are nested. All embeddings of smaller rows are by
zero extension at that end of the larger row.

Write \(w=w_j,\ s=w/2\). The \(w\)-by-\(w\) quaternion matrix
\(A\) of a cell has entry \(a,c\) equal to \(1/w\) times a mean
transport between the corresponding sites. Pick an independent
uniform midpoint height \(z\) on the row. On the first \(s\)
steps start at \(a\) with one axial step. On stages
\(t=1,2,\ldots,s/2\) **in powers of two**, change height from
\(a_t\) to \(a_{2t}\) at a uniform vertex \(t,\ldots,2t-1\),
where
\[
        a_1=a,\qquad a_t=\lfloor(1-t/s)a+(t/s)z\rfloor
                    \quad(t>1).
\]
Use a straight middle run at \(z\), followed by the reverse of
the reflected lead from \(c\) with its own turns. Paths are
simple and have length at most \(4w\). There are no transverse
edges on the exterior faces. In particular the **root** edge
sets are disjoint. All levels inside one root can share links.
Use Hilbert–Schmidt norm \(\|G\|^2=\operatorname{Re}\operatorname{tr}GG^*\),
so \(\|A\|\le1\).

We need three elementary properties.

1. At fixed ends the edge probabilities \(p_e\) satisfy
   \(\sum p_e^2\le C(1+\log w)\). For an axial edge the atom
   at either stage height is at most \(C/t\) by the uniform
   \(z\). For a transverse edge the turn costs \(1/t\).
   Each stage has at most \(5t\) steps and the middle has
   uniform height. With **independent uniform ends** all marginal
   loads are instead at most \(C/w\). Each stage height then
   has atoms at most \(C/w\) by using whichever of its two uniform
   inputs has larger coefficient. A transverse edge requires
   a turn and the initial height of that stage within \(4t\)
   of its site. This also gives \(C/w\).
2. Let \(v\) at a face be the column of thin transports to the
   corner divided by \(\sqrt w\), and let \(u\) be the straight
   axial corner transport. Put \(R=v_{\rm left}u v_{\rm right}^*\).
   Call a cell accurate if \(\|A-R\|\le\eta\).
   For any cells with disjoint sufficiently enlarged boxes
   of sides \(Cw\) embedding in the torus,
   \[
       \Pr(\text{all inaccurate})\le
                        \prod_{\rm cells} C e^{-c\eta^2 b/w}.       \tag{2}
   \]
   Indeed sweep each transverse turn on a lead outward past the
   axial prefix, in order from the exterior. This costs one
   rectangle with sides at most \(4t\), since preceding turns
   have already been swept to the face. At each end they merge
   into a single connector. Compare the remaining straight
   line at \(z\) with the one at the corner by a rectangle of
   sides at most \(2w\). All cost estimates are for the norm
   of a quaternion difference, invariant under the surrounding
   unit transports. The sum of square roots of the long sides
   is at most \(C\sqrt w\). Take convex combinations of the
   normalized costs, first over these rectangles with weights
   proportional to those square roots and then over paths.
   The squared matrix norm averages over both ends. Jensen
   within each cell and ManyRectangles (1) applied to one
   choice per cell give joint moments of \(\|A-R\|^{2k}\)
   bounded by \((Ckw/b)^k\) per cell, with separate integer
   \(k\)'s. This proves (2) by Markov. The trace proofs there
   apply also for \(H\ge L\), using the actual period in the
   respective normal direction and \(Cw\ll L\).
3. For each fixed \(r\ge1\), the nonconstant Taylor norm of
   [OffsetBoxes.md](OffsetBoxes.md) satisfies
   \[
          {\cal N}_{b/r}(A;X)^2\le C_r(1+\log b)/b .              \tag{3}
   \]
   This holds on all unit link inputs. Use the fixed-end
   overlap bound there since \(w=O(b)\), and sum the scaled
   squares. There is a sharper directional bound. If a real
   linear map \(T\) into a Hilbert space has norm at most
   \(K/w\) on each of the individual unit real entry directions,
   then
   \[
                {\cal N}_{b/r}(T A;X)^2\le C_r K^2/b .             \tag{4}
   \]
   To see this, the absolute norm of each coefficient is bounded
   by \(2K\) times the probability that a path with independent
   uniform ends uses the specified edges. A simple path admits
   at most one real-coordinate derivative per edge, and each
   resulting quaternion has norm one. The constant 2 converts
   four real coordinates to their sum of absolute values. Thus
   use two independent draws with these randomized ends. Their
   overlap \(I\le4w\) has mean at most \(C\) by property 1.
   The squared norm is at most
   \(4K^2\mathbb E[(1+4r/b)^I-1]\le C_r K^2/b\).

Use as a single-slice gate \(G\) the event of accuracy at all
level \(J\) cells, on both halves. Take \(C_*\) sufficiently
large that \(\Pr(G^c)\le b^{-150}\), by (2) and a union bound.
No other levels occur in this gate.

## 2. Exact factors through the changes of scale

On each level make one choice of face projector, shared between
its incident cells. Use as input \(B=A A^*\) from the following
cell, except at the very end of a half where we use \(A^* A\)
from the preceding cell. In what follows a smooth switch
\(\chi_{a,b'}\) is zero up to \(a\), one from \(b'\) onwards,
and takes values in \([0,1]\). Use a fixed \(C^\infty\) step
in between. Write \({\rm un}(V)=V/\|V\|\).

At the finest level take \(P=Q\), the top rank-one quaternion
projection of \(B\), and on each cell take
\[
                     E={\rm un}(P_{\rm left} A P_{\rm right}).
\]
On the gate the inputs are close to \(R\) and these formulas
are uniformly regular. In particular the eigenvalue gap exceeds
\(1/2\), and each normalizing argument has norm at least \(1/2\).
We also use these formulas in a small open neighborhood of
these finest data, without testing accuracy there.

Proceed upwards. At a face let \(P'\) be the embedded projector
one level below on that face. Set
\[
 \begin{split}
   a&=\chi_{.80,.94}(\operatorname{Re}\operatorname{tr}B^2),\\
   t&=a\,\chi_{.17,.40}(\operatorname{Re}\operatorname{tr}QP'),
       & S&=(1-t)P'+t QP',\\
   P&={\rm un}(S){\rm un}(S)^*, & D&={\rm un}(PP').                \tag{5}
 \end{split}
\]
When \(a=0\) take \(t=0\) and omit \(Q\) altogether. Otherwise
\(\operatorname{tr} B^2\) in the real trace convention is above
.80 and \(\operatorname{Re}\operatorname{tr}B\le1\); the top
eigenvalue is above .80 and the rest sum to less than .20.
Use \(Q\) for the corresponding top projection. The cutoff
keeps all its uses inside a region with a uniform gap.

If \(t>0\), write \(P'=xx^*\) with unit generator \(x\).
The real number \(x^*Qx\) exceeds .17. Applying the convex
combination of \(I\) and \(Q\) in (5) to \(x\) has norm
at least \(\sqrt{.17}\) by projection on \(Q\). Its normalized
direction has absolute overlap at least \(\sqrt{.17}\)
with \(x\), since the component orthogonal to \(Q\) decreases
by \(1-t\) and the component along \(Q\) stays fixed.
For example, with \(s=x^*Qx\) the squared overlap is
\((s+(1-t)(1-s))^2/(s+(1-t)^2(1-s))\ge s\).
Thus \(D\) is a regular norm-one bridge from \(P'\) to \(P\).

For a cell let \(E_1',E_2'\) be the embedded factors from its
two children, in order. Put
\[
 \begin{split}
 W&=D_{\rm left} E_1' E_2' D_{\rm right}^*,\qquad
 H_A=P_{\rm left} A P_{\rm right},\\
 u&=\chi_{.55,.85}(\operatorname{Re}\operatorname{tr} W^*H_A),
 & E&={\rm un}((1-u)W+u H_A).                                    \tag{6}
 \end{split}
\]
Products match exactly on the inner line. Both summands act
between the same two quaternion lines, \(\|W\|=1\), and the
normalizing argument has real inner product at least .55
with \(W\). In particular opposite phases do not cancel.
Every \(E\) obeys \(EE^*=P_{\rm left}, E^*E=P_{\rm right}\).
The two tests in (5) and the signed test in (6) serve different
purposes. A strong separated top mode can be orthogonal to the
child space, and a strong projected axial matrix can be \(-W\).

**Exact return to the coarse formulas.** In an accurate cell
the top projector is \(O(\eta)\) from the thin face projector
by the gap. With accurate data at that level and all relevant
descendants the switches are one, strictly inside their plateaus.
This follows by induction from the bottom. The thin face columns
at consecutive widths have inner product \(1/\sqrt2\) because
their entries agree apart from scaling on the smaller row.
So the face tests give \(P=Q\), \(O(\eta)\) from the thin projector.
The matching bridge is \(O(\eta)\) from \(v(v')^*\) for these
thin columns. The child factors are direct normalizations, each
\(O(\eta)\) from its thin \(R\). Two successive thin axial
transports multiply to the thin transport on the parent.
Thus \(W,H_A\) are \(O(\eta)\) from \(R\), so (6) is the direct
normalization again. The constants in this induction do not
iterate: once direct, the projection and factor errors use only
accurate data on that level. More explicitly, choose uniform
constants for the direct projector and direct normalized
compression errors, use their sum a bounded number of times
to test the next switches, and decrease \(\eta\) once to leave
strict margins. At that level **all derivatives** of the
resulting \(P,E\) ignore the finer inputs in a neighborhood.
No thin column enters the smooth formulas.

At the root, each \(E_i\) on a half uses raw data from its
own root and at most the next one. Indeed face recursion stays
at that face and the face reads the immediately following
cell, with the terminal exception. Edge recursion descends
inside the root except for its face inputs. Thus the preceding
return argument holds locally if those roots are accurate at
all levels from the stated level down to \(J\).

Let \(Y_+,Y_-\) be the two products of root factors, zeroing
each product only when the bottom gate of its **own** half
fails. Put
\[
                  f_i=\operatorname{Re}\operatorname{tr}Y_+Y_-^* .
\]
Then \(|f_i|\le1\). This is a gauge invariant real function
of the \(i,l\) plane, odd only in direction \(i\). For a cut
between two axial sites the sign of every path in a crossing
cell changes, and exactly one child crosses. Hence the sign
is the same for both terms of (6). Transverse cuts can be
chosen off the support. Gauge changes act at the two ends of
each factor and respect all embeddings. Accuracy of a cell
is invariant under all these operations.

## 3. Depth costs in one slice and displacements across a pair

Order the \(2M\) root positions around the closed circle, reading
one half backwards. For a position \(g\) let \(d_g(X)\) be
the first level \(j\) such that all cells at levels \(j,\ldots,J\)
in roots at cyclic distance at most 10 from \(g\) are accurate.
Use \(J+1\) if none qualifies. For fixed \(K\) we have, for
every set \(S\) of positions,
\[
      \mathbb E\prod_{g\in S} \exp(K(1+d_g)^2)\le C_K^{|S|}.         \tag{7}
\]
First space the positions sufficiently far apart by a fixed
number of root lengths so that the boxes for (2) are disjoint
between neighborhoods. This is possible with a bounded coloring
of the circle since \(m\ll L\). A tail \(d_g>j\) requires a
witness at some level \(h\ge j\) among at most \(21\cdot2^h\)
cells at that level. The joint bound (2) and separate summation
of witnesses give cost at most
\[
            C\sum_{h\ge j} 2^h e^{-c\eta^2 2^h/\delta}
                                   \le C' e^{-c'2^j}
\]
per such position. Expand positive increasing weights by their
differences against these tails. All fixed powers of the weight
in (7) have a summable bound. Hölder over the bounded coloring
proves (7). In particular the few terminal roots needed at the
two ends of a half are accurate at every level except with
probability at most
\[
                 \rho=C\sum_{h\ge0} 2^h e^{-c\eta^2 2^h/\delta},   \tag{8}
\]
which can be made arbitrarily small by decreasing \(\delta\).
The multiplicative constants and the \(c\) in this sum can be
chosen independently of \(\eta,\delta\).

Now use normal gauge for adjacent slices \(X,Y\) in either
unused direction. Let \(N\) count roots with at least one
raw matrix at any level satisfying
\(\|A(X)-A(Y)\|>b^{-1/4}\), and call those roots distant.
For any fixed \(P>0\),
\[
          \Pr(\text{all roots in }S\text{ distant})
                                      \le b^{-P|S|}                \tag{9}
\]
for large enough \(b\). Indeed at each witness some entry
**before scaling** has difference greater than \(b^{-1/4}\).
There are polynomially many choices per root. Pick one entry
per specified root. Apply OffsetBoxes (4) at a sufficiently
large fixed order, using property 1 and root edge disjointness.
Each costs at most \(C_p(b^{-1/2}\sqrt{1+\log b})^p\) in
that moment. Markov and summation over the choices prove (9).
In particular \(\mathbb E[b^{K N}1_{\{N>0\}}]=O_A(b^{-A})\)
for any fixed \(K,A\), by summing over nonempty subsets with
\(P\) sufficiently large. Neither (7) nor (9) uses a claim of
independence of the cells.

## 4. Two deterministic derivative estimates

View the raw matrices in a neighborhood of a root as separate
real Hilbert inputs, with the maximum of their matrix norms on
the direct product. Uniformly on the gate, every derivative
through any fixed order \(p+1\) of a root factor in these inputs
has multilinear bound at most
\[
                         \exp(C_p(1+J)^2)=b^{o(1)}.               \tag{10}
\]
The same bounds hold along a segment of raw data from \(X\)
to \(Y\) when the inputs in question are not distant and \(X\)
is gated. Along this segment all matrix norms are at most one
and the bottom data stay within \(\eta+b^{-1/4}\) of the
original thin matrices.

Here and below smoothness on a gate means use of the displayed
formulas **without** differentiating the gate. To prove (10),
each local map in (5)–(6) and at the bottom uses a bounded
number of operations with dimension-free derivative bounds to
each fixed order. Matrix products, real trace pairings and
norms away from zero have these bounds in Hilbert–Schmidt norm.
For \(Q\) use a fixed contour around 1 separated from the two
spectral ranges, for example radius \(1/3\), with resolvents
bounded in operator norm. In a derivative at least one Hilbert–
Schmidt direction occurs. The undifferentiated projector has
norm one. This gives the same bounds using the paired complex
representation. To iterate, take the maximum at order \(k\)
of one plus the derivative norms raised to \(1/k\), over
\(1\le k\le p+1\) and all maps so far. The chain rule increases
this by a factor at most \(C_p\) at each of a bounded number of
stages per level, since products at order \(k\) have total input
order \(k\). This even gives \(\exp(C_p(1+J))\).

The second estimate is for the first differential of the
product of the root factors around a position \(g\). Include
all factors depending on the raw matrices of root \(g\),
and one additional factor on **each** side as a buffer.
Read the factors as adjoints on the returning half. Holding
all raw inputs fixed at \(X\), for one real coordinate in a
single level \(j\) matrix in root \(g\), the matrix derivative
of this buffered product has norm at most
\[
           \frac{\exp(C(1+d_g(X))^2)}{m},                           \tag{11}
\]
and vanishes for \(j>d_g\). This is also valid if we enlarge
the buffer to the interval of radius 3 about \(g\).
Here \(X\) is on \(G\). The buffer is needed even though the
unperturbed factors have norm one.

We prove (11) with entry bounds. Put \(d=d_g(X)\). The computations
of these nearby factors can stop at level \(d\), with the direct
formulas there, for both values and all derivatives at \(X\).
This is the local plateau statement of §2. At a width \(w\),
the row norms of a raw \(A\) and of \(A^*\) are at most
\(1/\sqrt w\). Where \(Q\) is used its unit generator has
entries of norm at most \(C/\sqrt w\): apply the eigenvector
equation to \(A A^*\) or \(A^*A\). A generator for a propagated
\(P\) is obtained by applying \((1-t)I+tQ\) to the child
generator and dividing by a number at least \(\sqrt{.17}\).
Consequently every line generator in this truncated calculation
has entries bounded by \(C^{1+d}/\sqrt m\), including all zero
extensions. Thus every \(P,D,E,W,H_A\) and every nonempty run
of exact factors on one half has entries bounded by
\(C^{1+d}/m\), increasing \(C\). The same holds across a join
of the two halves since the lines there have overlap at most
one. This follows by writing each matrix as an outer product
of unit generators with an intervening quaternion of norm at
most one. The estimates apply also to unnormalized terms such
as \(S\) and to \(A,B,Q\). Intermediate nonempty matrix products
use only a bounded number of operations within a local map.

Write \(|T|_\Sigma=\sum_{a,c}|T_{ac}|\). The maximum absolute
row and column sums of the preceding matrices are at most
\(C^{1+d}\). Hence left or right multiplication by them costs
at most this in \(|\cdot|_\Sigma\), also for adjoints. The
derivative of a scalar real trace pairing costs
\(C^{1+d}/m\) times the sum of absolute entry norms of the two
directions, and this gain pays for multiplying the resulting
scalar by a value with absolute entry sum at most \(C^{1+d}m\).
These rules cover the normalizations since they use such
pairings with denominators bounded away from zero. For a top
projector, the same row and column sum bounds hold for its
resolvents on the indicated contour. Indeed
\[
     (zI-B)^{-1}=z^{-1} I+z^{-1} B(zI-B)^{-1}.
\]
Rows of \(B\) have Euclidean norm at most \(C/\sqrt w\) by
the bound on \(A\), so the second term has bounded absolute
row sums by Cauchy–Schwarz in the width \(w\); commute the two
factors for columns. This also holds in the complex representation
with a fixed factor. Integrating the differentiated resolvent
thus respects the same rule. No multiple of a bare identity
needs an entrywise \(1/m\) bound.

Starting with a unit entry direction, each stage costs at most
\(C^{1+d}\) in the sum norm, including branching into a bounded
number of inputs in the differential. After \(O(1+d)\) stages
the differentiated root matrix has sum norm at most
\(\exp(C(1+d)^2)\). In each term of the buffered product there
is an undifferentiated exact factor to its left and right.
Columns of the left product and rows of the right one have
Euclidean norms at most \(C^{1+d}/\sqrt m\). Sandwiching an
individual entry between them gives \(C^{1+d}/m\) in matrix
norm. Sum the entries and then the bounded number of terms.
This proves (11). Without the sandwich even a norm-one matrix
at a single row could carry the entire variation.

## 5. A variable polynomial and its full nonconstant norm

Take \(p=600\). On \(G\), for each root replace its factor by
its degree \(p\) Taylor polynomial in the raw matrices at \(X\),
evaluated on the raw matrices of an ambient configuration \(Z\).
Use conjugation instead of inversion for reversed microscopic
links. Form the trace of the product with these replacements
and denote it by \(\widehat f_X(Z)\). It is a polynomial in
\(Z\) with coefficients depending on \(X\). On the complement
of \(G\) set it equal to zero. On \(G(X)G(Y)\) we claim
\[
 \begin{split}
  \mathbb E\,1_G(X)1_G(Y)
       |\widehat f_X(Y)-f_i(Y)|^2&\le C b^{-100},\\
  \mathbb E\,1_G(X)1_G(Y)
       {\cal N}_b(\widehat f_X;Y)^2&\le C M/b.                     \tag{12}
 \end{split}
\]
The second inequality must control repeating a microscopic link
in different factors and at different levels.

On nondistant input neighborhoods (10) bounds the value error
per factor by \(b^{-(p+1)/4+o(1)}\le b^{-140}\). Hence the norm
of each such polynomial value is at most \(1+b^{-140}\).
An exceptional factor uses a distant root and has norm at most
\(b^{o(1)}\) since the differences of raw inputs are bounded by
2. There are at most \(C N\) such factors. Products of
undifferentiated runs cost at most \(\exp(2M b^{-140}) b^{o(N)}\)
in total. For a cyclic real trace use two matrix norms and
operator norms elsewhere. Thus telescoping on \(N=0\) and
(9) on \(N>0\) prove the first estimate.

For the norm expand at \(Y\) in increments of raw matrices
\(A(Y+v)-A(Y)\). Assign microscopic Taylor variables to their
root. Different exact nonempty supports \(S\) of roots are
orthogonal. Each increment uses only its own root and has
zero constant. We give the following upper bound on the
squared Taylor norm at each fixed support:
\[
  C b^{K N}
    \prod_{g\ {\rm isolated}}\frac{\exp(C(1+d_g(X))^2)}{b}
    \prod_{g\ {\rm not\ isolated}} b^{-4/5}.                        \tag{13}
\]
Here all products range over \(S\). Join distinct roots at
cyclic distance at most 10 and call singleton components isolated.
Constants can be enlarged independently of \(b,L,S\).

* For general supports every active root supplies at least one
  increment. Each root occurs in at most two polynomial factors,
  each of degree at most \(p\) in the raw matrices. Expand
  only the \(O(|S|)\) factors which can use these increments,
  keeping unchanged runs at their polynomial values. By (10)
  and bounded raw differences every multilinear coefficient
  in this expansion has norm at most \(b^{o(1)}\) per factor.
  There are at most \(C2^J=O(\log b)\) possible raw inputs
  per factor and the order is fixed. All choices together
  still cost \(b^{o(1)}\) per active root. These estimates
  use multilinear norms on **matrices**, so no sum over
  entry directions is charged. For each occurrence use (3)
  with \(r=2p\). Indeed, on a fixed root, combine at most
  \(2p\) Taylor coefficient arrays by the multinomial
  Cauchy–Schwarz bound of OffsetBoxes §2. It applies to any
  multilinear map bounded by the product of the input norms,
  by first taking norms in each coefficient sum. Distinct
  roots use disjoint variables. The resulting norm cost
  before squaring is at most \(b^{-1/2+o(1)}\) per active
  root, and \(b^{-1+o(1)}\) if it has at least two increments.
  This proves the required nonsingleton estimate.
* For an isolated root reserve its radius-3 block, disjoint
  from all the other reserved blocks. All other active roots
  leave this block untouched. On the block sum its linear
  term in each raw increment **before** bounding its norm.
  When none of its input roots is distant, this differential
  differs from the derivative of the exact block at \(X\) by
  \(b^{-1/4+o(1)}\) in multilinear norm. This follows by
  expanding the fixed-degree Taylor polynomials about their
  centers, using (10) and the bounded number of factors.
  The error times (3) costs \(b^{-3/4+o(1)}\).
  For the exact derivative only levels \(0,\ldots,d_g\)
  contribute. Apply (11) and (4), using \(w\le m\).
  There are at most \(C2^{d_g}\) matrices to sum, so the
  total norm is at most
  \(\exp(C(1+d_g)^2)/\sqrt b\). The terms of order at least
  two already satisfy this bound. If a distant input occurs
  nearby use the crude estimate, charging the excess to the
  factor \(b^{K N}\) in (13). Each distant input is charged
  a bounded number of times.
* Finally combine blocks, remaining factors and unchanged
  runs. Exact-support estimates for the separated blocks
  multiply because their active variables are disjoint,
  even if their **constant values** depend on common inputs.
  In the cyclic product bound the real trace by matrix norms
  on two pieces and operator norms on the others. For only
  one isolated block there is an unchanged complementary
  run since \(M\to\infty\). If all factors can be touched,
  the general multilinear calculation can instead be made
  directly for the trace of the product, bounded by the
  product of matrix norms. The estimates on undifferentiated
  runs above and squaring give (13). All \(o(1)\) in these
  rules are uniform per charged root as
  \(J=O(\log\log b)\) and \(p\) is fixed.

Cauchy–Schwarz, (7) and (9) remove the random weights in (13)
with at most a constant per root. Summing over singleton
components costs at most \(C M/b\) in the exponent. For
components of size \(s\ge2\) the cost is at most
\(2M(C b^{-4/5})^s\), by a spanning-tree walk on the graph
of bounded degree. The sum over nonempty collections of
components is bounded by
\[
       C\left[\exp(C M/b+C M b^{-8/5})-1\right]\le C'M/b
\]
since \(M/b\to0\). This proves (12).

## 6. Two normal directions and thermal consequences

Take \(i,l,k\) spatial in cyclic order and \(t\) the time axis.
Let \(U,V\) translate in \(t,k\) respectively. For \(1\le r\le L/2\)
write \(B_r(V)=r^{-1}\sum_{a=0}^{r-1}V^a\). In one \(t\)-normal
slice the translated planar signals \(V^a f_i\) use disjoint
groups of links. Test the two-plane inequality of ThinCells (7)
with the family
\[
       H_X(Z)=\frac1r\sum_{a=0}^{r-1}
                 \big(\widehat f_{a,X}(Z)-f_{i,a}(X)\big),
\]
where \(f_{i,a}=V^a f_i\) and the hats are constructed on their
respective planes. The same gate on either argument is success
of all \(r\) bottom gates on that slice. For clarity the
inequality gives
\[
     \mathbb E\,1_{G_r}(X)1_{G_r}(Y) H_X(Y) H_Y(X)
       \ge-\mathbb E\,1_{G_r}(X)1_{G_r}(Y){\cal N}_b(H_X;Y)^2.
\]
It is the positive quadratic form from the last multiplier
of OffsetBoxes (3), separating out the constant and using
Cauchy–Schwarz and symmetry on the remaining terms. The hats
need not be gauge invariant as functions of \(Z\) alone.
The pair law is in the common normal gauge. Distant-pair
restrictions are used only in bounding integrals **after**
the kernel inequality.

Nonconstant Taylor supports of distinct summands are disjoint,
so (12) bounds the cost by \(C M/(rb)\). On replacing the hats
by the true signals the left integrand is the negative squared
difference on the gate. The error is \(O(b^{-50})\) in the
integral by (12), boundedness and Cauchy–Schwarz. Dropping the
gate for the true signals costs at most \(8r b^{-150}\).
Consequently
\[
                 \|(U-I) B_r(V) f_i\|_{L^2}^2\le C M/(rb).
\]
Exchange \(U,V\) for the other normal estimate. Here temporal
averaging takes place inside a single \(k\)-normal slice.
The positive transfer spectrum bounds the squared variation
over \(r\) normal steps by \(r\) times the one-step cost,
by Jensen as in PlanarInfrared. Its dyadic Fourier argument
§1 in both directions, splitting the last displacement if
necessary, gives uniformly in \(H\ge L\)
\[
       \mathbb E|f_i(0)-f_i(L/2)|^2
            \le C(1+\log L) M/b \le C' L(1+\log L)/b^2=o(1).      \tag{14}
\]
The remaining logarithm comes from summing the frequency
shells. The bounded comparison example in PlanarInfrared §2
needs that logarithm for those abstract estimates.

There is no propagation of the approximation error through
the length of a half in the lower bound on its norm. Condition
on the tangent links on the two axial boundary hyperplanes of
the full four-dimensional torus. The halves are independent
identically distributed conditional on these links. With
probability at least \(1-\rho-b^{-150}\) per half, its terminal
projectors are \(O(\eta)\) from the thin face projectors by
(8), and the half product has norm one. Thus its projection
on the common real four-dimensional subspace
\(v_{\rm start}\mathbb H v_{\rm end}^*\), fixed by the conditioning,
has squared norm at least \(1-C\eta\). Let \(s\) be the
conditional success probability of that event. Taking the
conditional second moment operator of one half and using
Hilbert–Schmidt Cauchy–Schwarz with the rank-four projection
as in BroadLine (8) gives
\[
    \mathbb E(f_i^2\mid\partial)\ge\tfrac14(1-C\eta)^2 s^2,
    \qquad \mathbb E(1-s)\le\rho+b^{-150}.
\]
In particular \(V_i=\mathbb E f_i^2\ge
(1-C\eta)^2(1-\rho-b^{-150})^2/4\).
At \(H=L\), \(C_i=\mathbb E f_i(0)f_i(L/2)\ge V_i-o(1)\).
The midpoint inequality
\(q_L\ge(V_i-\sqrt{V_i^2-C_i^2})/2\)
in BroadLine §6 proves the first two conclusions of (1) by
taking the limit first with fixed parameters, then
\(\delta\downarrow0\), then \(\eta\downarrow0\).

For the spectral claims fix the two parameters sufficiently
small. Use the \(i,l\) plane through the origin for each
cyclic choice. The next signal \(f_l\) lies in the first
\(i\)-normal boundary plane. Multiply the conditional bound
by \(f_l^2\) before averaging, and use
\(1-s^2\le2(1-s)\). This bounds all three pair second moments
away from zero uniformly as well. Pass at each fixed lattice
to the time-vacuum limit \(H\to\infty\) and apply the variational
argument of PlanarInfrared §5 with (14): the vacuum, three
signals and three pairs have different characters, norms
bounded below and forms \(o(1)\) for \(I-T^{L/2}\) with
normalized transfer \(T\). If the triple norm is also bounded
below use its remaining character. Otherwise, for a common
lower bound \(a>0\) on the single and pair squared norms, a
triple squared norm below \(a^2/2\) gives covariance of
\(f_1^2 f_2^2\) with \(f_3^2\) at most \(-a^2/2\).
Use the centered first variable as an additional neutral
vector of squared norm at least \(a^4/4\). Products cost
only a constant by telescoping bounded factors. The min-max
principle gives \(1-\lambda_8^{L/2}=o(1)\), and
\(e^{2D_L}\ge\sum_j\lambda_j^L\) completes (1).

**Diagnostics.** With one BLAS thread use
`check_offsets.py`, `check_retained.py`, `check_retained_paths.py`
and the rectangle and planar checks. The nested-matrix program
exercises all three switch types in their two plateaus and
interiors, arbitrary gauges, a center cut, child insensitivity
when direct, and single-entry variations at five widths.
The geometry program tests 496 exact marginal loads, 8,081
subdivisions and 262,068 cyclic active supports. The matrices
are synthetic. A perfectly correlated deep-event example
illustrates why a single-cell tail estimate would not suffice
for the derivative expansion.
