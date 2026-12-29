# Broad Wilson probes I. A self-consistent entropy bound in a prescribed tree on boxes up to the quarter power

We give a local Gaussian comparison including a boundary estimate in §3. This paper and II–IV concern mesoscopic scales of the **unmodified** periodic law. No weak RG estimate, finite-volume spectral ansatz, or assumption on a classical energy threshold enters.

## 1. Statement

Use normalized-trace SU(2) Wilson plaquette action \(s_p=1-\operatorname{Re}U_p\), i.e. unit quaternion convention, or the U(1) circle, in fixed dimension \(d=4,5\). Put \(\epsilon=b^{-1/2}\), \(S=\sum_p s_p/\epsilon^2\), and \(F_p=\epsilon^{-1}\operatorname{Im} U_p\) on the positive elementary squares based at their lower corners. Write \(g=3,1\) for the color dimension. Take the untwisted rectangular torus with all periods at least \(4h\), where, with a sufficiently small fixed \(c>0\),
\[
                    h=\left\lfloor c (b/\log b)^{1/4}\right\rfloor .
\]
The estimates below are uniform as \(b\to\infty\). They hold also for smaller integer h tending to infinity with the same b.

On a given coordinate box of side at most \(h/8\), use any prescribed tree of path lengths at most \(C_d h\) inside that box. Fix its links to 1, keeping the free global color frame. There exists **one joint coupling** in that frame with g independent infinite-lattice Gaussian 2-forms Y of covariance \(\Pi\), the orthogonal projection onto the closure of ordinary curls, such that on each internal face
\[
            \|F_p-Y_p\|_2 \le C\sqrt{\log b/h}.                                \tag{1}
\]
The norm is in probability including the color norm. This is an estimate for each face with the same coupling, not an estimate on the maximum. Also for standard ordered coordinate trees from a corner, on boxes of side up to \(2h\),
\[
   \max_l\|\epsilon^{-1}(U_l-1)\|_2 \le C\sqrt{h\log b}.                        \tag{2}
\]
In particular (1) is \(O(b^{-1/8}(\log b)^{5/8})\) with the largest displayed h. It does not on its own give convergence of normalized sums of \(R^4\) faces at \(R\) near \(b^{1/6}\). The next argument uses the Wilson equations to do that.

## 2. Uniform input and strip identity

Here are details to avoid any parity, box-boundary or good-event assumptions. Write \(W_p=\epsilon^{-1}|U_p-1|\) so \(W_p^2=2bs_p\). We have
\[
   \mathbb E\exp(W_p^2/4)\le z(b/2)/z(b)\le C,\qquad z(t)=\int e^{-t s}\,dU .
\]
Indeed the normalized Wilson kernel at \(b/2\) has convolution eigenvalues dominated in absolute value by those at b. These are \(I_{j+1}/I_1\) in SU(2) at highest weight j and \(I_{|j|}/I_0\) on the circle by direct character integration. Each successive ratio \(I_{\nu+1}/I_\nu\) is increasing for \(\nu\ge0\), since it is the mean under the density proportional to \(e^{t x}(1-x^2)^{\nu-1/2}\) on \((-1,1)\) and the derivative is the variance. The z ratio bound follows from radial integration near 1 and Gaussian comparison.

To see the partition comparison for this **one face**, take time along one of its axes, period t. The normalized partition on gauge-invariant spatial \(L^2\) is the trace of a product of t factors \(D C_i\), with D spatial multiplication and \(C_i\) the product of temporal plaquette convolutions over spatial links. Indeed the temporal links implement the average over slice gauge rotations. These convolutions are trace class by summability of the character coefficients with squared dimensions. They commute with that average. With C the ordinary product, \(C_i=C^{1/2}B_iC^{1/2}\) with \(B_i\) contractions by the preceding eigenvalue comparison, including the changed interval. Cyclicity and Schatten Hölder bound the absolute trace by \(\|C^{1/2}D C^{1/2}\|_t^t\), the unchanged partition. Undo the z normalization. This proof needs no chessboard parity.

In the coordinate tree from the lower corner ordered \(1,\ldots,d\), all j-links with coordinates \(>j\) at their lower values are 1. To recover the i-link based at x, reduce the coordinates j from d down to \(i+1\) one step at a time. For a decrement to y the two j-links in \(U_{ij}(y)\) are 1, so \(U_i(y+e_j)=U_{ij}(y)^{-1}U_i(y)\). This writes each link **exactly** as an ordered product through at most d strips of at most \(2h\) distinct faces each. Along each strip successive face base points are joined by tree links. In the linearization this gives the same signed sum of curls.

Let M be the largest \(L^2\) norm of \(A_l=\epsilon^{-1}\log U_l\) over these links on all such translated boxes of sides at most \(2h\) in the given torus, allowing axis permutations. The principal logarithm is of length at most \((\pi/2)|U_l-1|\). Thus \(M\le C h\) to start. Both \(W_p\) and \(|A_l|/h\) have uniform Gaussian tails, the latter by the strip formula, Cauchy and Jensen, without independence. In products of bounded degree below one may truncate these two variables at \(T=K\sqrt{\log b}\) at cost \(O(b^{-10})\) per local expectation for K sufficiently large. This only estimates errors, without changing the law.

## 3. Entropy with the actual second moment

Partition each axis into intervals with h to \(2h\) sites. Fix the coordinate trees in these open boxes. For invariant quantities this is an exact Haar change, with cross links still Haar integration variables. Write D for the linear curl in one box with its tree fixed, \(H=D^*D\) for one color. H has no kernel by the strip identity, has bounded norm by locality, and \((H^{-1})_{ll}\le 2dh\) by the linear strip identity and the orthogonal projection \(DH^{-1}D^*\). The same diagonal bound holds for the inverse of a principal block by the variational characterization.

Use the product Q of Gaussian potentials with precision H in each box and color, on the whole linear spaces, and independent Haar on the cross links. With V torus site count, N the number of free internal edges per box and \(c_g\) the Haar density at the origin of exponential coordinates, let
\[
 Z_G=\prod_{\rm boxes}(c_g\epsilon^g)^N(2\pi)^{gN/2}(\det H)^{-g/2}.
\]
For the full Wilson law P in these coordinates and original partition Z,
\[
 \operatorname{Ent}(P|Q)=\log(Z_G/Z)
  +\mathbb E_P\left[\tfrac12\|DA\|^2-S+\sum_l\log J(\epsilon A_l)\right].
\]
Here DA includes all boxes, \(J\le1\) is the normalized Haar density, and P has zero density outside the charts. On internal faces
\[
  |\epsilon^{-1}(U_p-1)-(DA)_p|\le C\epsilon\sum_{l\in p}|A_l|^2                \tag{3}
\]
in the ambient Euclidean space by Taylor's theorem. Drop the cross action in the upper bound. The difference of squares in the bracket is bounded above in expectation per site by
\[
 C\left[(\epsilon T+\epsilon^2h^2 T^2)M^2+b^{-10}\right].                     \tag{4}
\]
Indeed the cross term in (3) has a factor \(W_p\), and in the quartic error use \(|A_l|^2\le h^2 T^2\) on one of the two factors with the stated tail allowance.

For clarity here is the corrected partition lower bound. Pay for all cross links within chord \(\epsilon\) of 1 and restrict the free internal links in each box boundary to
\[
                       |A_l|\le h^{-1/2}.                                     \tag{5}
\]
There are \(O(V/h)\) such paid links in all. Every crossing face now has bounded cost, since all its internal edges lie in boundaries. Write \(A=I+B\) with B supported on paid internal links. Per box of \(V_0\) sites, \(\|DB\|^2\le C V_0/h^2\). This corrects the previous use of a unit ball with Young parameter \(1/h\), where the resulting \(O(h)\|DB\|^2\) term would have cost \(O(V_0)\). The extra cost of (5) is only \(O((V_0/h)\log h)\) in the log partition.

Use the principal Gaussian of precision \(H_{II}\) for I, restricted to \(\max_l |I_l|\le C_1\sqrt{h\log b}\). The retained fraction per box is at least \(1/2\) by the diagonal bound and union bound, also after increasing the precision by a scalar factor at least one. Use Young parameters \(1/h\) for DB and \(\epsilon h\log b\) for (3), whose pointwise error is \(O(\epsilon h\log b)\) on this set. Thus
\[
 b\sum_{\rm internal}s_p\le\tfrac12(1+C\ell)\|DI\|^2+C\ell V_0,\qquad
                  \ell=h^{-1}+\epsilon h\log b .
\]
Integrate with this enlarged precision. Haar logs cost \(O(V_0\epsilon^2 h\log b)\). The determinant comparison costs at most \(C\ell V_0+C(V_0/h)\log h\) by
\(\det H/\det H_{II}=\det((H^{-1})_{BB})^{-1}\ge(2dh)^{-\#B}\).
Internal powers of \(\epsilon\) are already counted. Each paid cross link costs \(O(\log b)\). Consequently \(\log(Z_G/Z)\le C V\log b/h\), and
\[
 V^{-1}\operatorname{Ent}(P|Q)\le
 C\left[\log b/h+(\epsilon T+\epsilon^2h^2T^2)M^2\right]=:E^2.                 \tag{6}
\]
All constants above can be taken independent of \(c\le1\).

## 4. Comparison in a prescribed gauge

Map A to DA. The resulting Q is a standard Gaussian on the direct sum of the open curl spaces. Data processing and the Gaussian quadratic transport inequality of Talagrand give a coupling with squared error summed over internal faces at most \(2VE^2\), retaining P by disintegration. Lift the torus boxes to disjoint boxes in one fundamental rectangle of the infinite lattice. The infinite covariance restricted to their internal faces lies below the direct sum of open projectors since restrictions of curls are curls and the full covariance has norm one. The trace difference is \(O(V/h)\), by the open ranks (internal edges minus vertices plus one) and infinite diagonal \(2/d\) per face and color from the rank \(d-1\) Fourier symbol. Add an independent Gaussian of the covariance difference to the restricted field, then glue over the open marginal. By (3)–(4) this couples F to Y with total squared error \(O(V E^2)\).

Choose an independent origin uniformly in the set of sites at least \(h/4\) from their box boundaries, of positive density bounded below. Translate the fields and frames there. For each offset in the desired patch, averaging over origins bounds the squared error by \(C E^2\), simultaneously with one coupling. Translation invariance retains the original ungauged torus law (one can restore the tree gauges before translation). In the comparison frame each link in the patch has scaled log norm in \(L^2\) at most M.

Now pass to the prescribed tree with root rotation initially identity **in this comparison frame**. Each path rotation differs from 1 by \(O_{L^2}(\epsilon h M)\) by the triangle inequality. The change in F costs at most \(C\epsilon h M T+O(b^{-5})\) in \(L^2\) by the uniform face tail, already in E. There may be a common global rotation relative to the original gauge at the root. Apply a fresh independent Haar rotation to both the transported faces and Y. This restores the prescribed rooted-tree law since its global color frame is invariant, and preserves the Gaussian marginal. No independence between the initial frame and Y was assumed. We have proved (1) with right side \(C E\).

## 5. Closing on the same scale

In the exact strip product for any link contributing to M, replace the product minus 1 by the sum of the factors minus 1. Divided by \(\epsilon\) the \(L^2\) error is \(O(\epsilon h^2)\) by telescoping, using unitarity and the fourth chord moments of individual faces. Replacing the chords by their imaginary parts costs \(O(\epsilon h)\). Split each strip into boundedly many subsegments of length at most \(h/16\). For one such piece of n faces take the prescribed comparison tree rooted at its first base point and following the strip between the base points. The original strip frame differs there by just **one common rotation**, so the \(L^2\) norm of the sum is the same. The comparison bounds this norm by \(C(\sqrt n+n E)\) since \(\|\Pi\|\le1\). No simultaneous comparison across the pieces is needed. Returning to the log via the chord,
\[
 M^2\le C(h+h^2 E^2+\epsilon^2 h^4)
     \le C h\log b+C(\epsilon h^2 T+\epsilon^2 h^4 T^2)M^2.
\]
Choose c so small that the final coefficient is at most \(1/2\). This proves (2), then (6) gives (1). The strip argument is the reason the larger moment in the entropy calculation can be estimated from its own comparison.

The script checks powers and the exact oriented tree recurrence on two finite grids. It does not compute the unknown constants or provide a finite-b entry point.
