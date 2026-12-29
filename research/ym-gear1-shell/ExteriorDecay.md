# The square-root test XX. Fourth-order exterior decay from stationarity at all sufficiently distant links

This is a global restriction on continuations of local patches. It needs no assumed value of the action gap, no small peak in the core, no charge condition, and no summability of the square roots as input. See XIV for interior estimates. The gain from the critical power two to four uses the first-order equations twice, including cancellation of the total source. The details below also prepare a test for solutions whose leading term vanishes.

## 1. Result

On \(\mathbb Z^4\) let U be an SU(2) connection of finite Wilson action, stationary on all links outside a finite set. Set \(r(x)=1+|x|_2\). In a gauge defined on the entire lattice,
\[
           |1-U_i(x)|=O(r^{-3}),\qquad |1-P_{ij}(x)|=O(r^{-4}).               \tag{1}
\]
Here \(P_{ij}\) is the plaquette based at x traversed first in i and then j. The curvature bound is gauge invariant. Constants can depend on the connection. For cube amplitudes \(u_C^2=\tfrac14\sum_{p\subset C}|\operatorname{Im}P_p|^2\) this gives \(u_C=O(r^{-4})\) and \(\sum_C u_C^\alpha<\infty\) for every \(\alpha>1\). We give the leading angular term and square-root flux separately.

Write f for the positive-face 2-form with entries \(\operatorname{Im}P_{ij}(x)\). Use the ordinary forward exterior difference d, adjoint \(\delta\), \(L=d\delta+\delta d\), \(G=L^{-1}\) the decaying Green kernel. A unit difference of order j of G is \(O_j(r^{-2-j})\). Indeed partition the Fourier multiplier near zero into dyadic annuli of radius t. The symbol \(4\sum\sin^2(k_i/2)\) has quadratic leading part, so after rescaling and integration by parts the shell estimate is \(C_{j,N}t^{2+j}(1+t|x|)^{-N}\), plus the rapidly decaying smooth complement. This proves the estimate by summation.

## 2. Small local equations at infinity

Put \(m(x)=\max_{i<j}|1-P_{ij}(x)|\in\ell^2\). In particular \(m=o(1)\), so outside a finite set it is comparable to \(|f(x)|\). In any local gauge let \(A(x)=\max_i|1-U_i(x)|\), and write stars for the supremum over shifts of max norm at most two. On the exterior we have
\[
        |d f|+|\delta f| \le C(A^*+m^*)m^* .                                  \tag{2}
\]
In fact the incoming terms in the divergence differ from the Wilson equations by single adjoint transports, at cost \(C A^* m^*\). In each ordered triple i,j,k let \(q_i=P_{jk}(x)\) cyclically and \(q_i'\) the corresponding face at \(x+e_i\) transported back along i. Then
\(q_i\overline{q'_k}q_j=q'_j\overline{q_k}q'_i\)
by edge cancellation. Expanding about 1, the imaginary part of the linear terms gives the covariant exterior difference up to sign, and all other terms are bounded by \(C(m^*)^2\). Remove transports. No term proportional to a first difference of A alone occurs.

We first verify \(r^2 m=o(1)\). In boxes B escaping to infinity use the distance d to their complement in max norm, here only as a scalar. Let \(d^2 m\) have maximum at y, say \(d(y)=D,\ m(y)=m_0\). On the half-radius box the chords are at most \(4m_0\). If \(D^2m_0\) stays above a fixed \(\delta_0>0\), put \(l=\lfloor\theta/\sqrt{m_0}\rfloor\) for fixed sufficiently small \(\theta>0\), so \(l\to\infty\) and \(4l+10<D/2\). In a slightly padded box of radius \(3l\) use a coordinate tree, moving from a corner in fixed axis order. Commuting one added edge back through the later coordinates bounds its chord by at most \(C l\) face chords via telescoping unitary products. Thus \(A\le C l m_0\).

Apply \(f_0=\delta G*d f_0+dG*\delta f_0\) to \(f_0=\chi f\) for a cutoff equal to 1 on radius l and zero beyond \(2l\), with differences \(O(1/l)\). This identity for finite support follows from the symbol. At y the first-order kernel costs \(O(l)\) in \(\ell^1\) up to this radius. By (2) the interior contribution is \(O(l^2 m_0^2)\). The cutoff errors cost \(O(l^{-2}\|m\|_{\ell^2(B)})\) by Cauchy on their annulus. Consequently
\[
            m_0\le C l^2 m_0^2+C l^{-2}\|m\|_{\ell^2(B)} .
\]
Choose \(\theta\) small enough also to absorb the first term. Since \(l^2m_0\to\theta^2\) and the norm tends to zero this is impossible. Take boxes of radius a fixed fraction of the distance to 0. This proves the assertion.

## 3. One gauge preserving a local decay estimate

We will need a single gauge satisfying, at all sufficiently large r,
\[
          A(x)\le C r(x)\sup_{r(y)\ge(2/5)r(x)}m(y).                          \tag{3}
\]
Here the numerical fraction matters in a subsequent fast-decay argument. The following explicit patching also works for connections not known to be stationary if \(r^2m=o(1)\).

Use levels \(R=(51/50)^j\) and the max-norm shell \([.97R,1.1R]\). For each of eight signed axes take a rectangular box inside \([-1.2R,1.2R]^4\) with that signed coordinate at least \(.9R\), endpoints rounded to lattice sites. Use the coordinate-tree frames there. For \(m_R=\sup_{r(y)\ge .89 R} m(y)\) their errors on links are \(\le C R m_R\). Relative frame matrices on a pairwise intersection oscillate by \(\le C R^2m_R=o(1)\), by paths of length \(O(R)\) in the rectangular intersection. Frames act on column quaternions on the left, so here an error on a link means that the frame column at x differs from the transport of the next one by that norm. A frame column can be multiplied on the right by a constant unit quaternion.

Align the columns on a tree of overlaps by those right constants. Use \(+1\) as root, attach both signs of the three other axes to it, and attach \(-1\) to \(+2\). For three labels on distinct axes the triple intersection is nonempty. If two pairs are aligned to the above accuracy, so is the third at the common point and hence on its whole intersection. This reaches all pairs. First it covers pairs of distinct axes among the three other axes, then the pairs of \(-1\) with \(\pm3,\pm4\), then with \(-2\). Interpolate with weights proportional to \((\pm x_i-.92R)_+\) on the shell. Their changes are \(O(1/R)\), so after normalization of the weighted column to length one the link error is still \(C R m_R\). Indeed all active columns are within \(O(R^2m_R)\), the weights sum to one, and the active boxes have spare room for adjacent sites.

Align these shell frames successively by a single right rotation each on the overlap with the previous level. The full overlap is connected with intrinsic diameter \(O(R)\), so after alignment the column difference there is \(O(R^2m_R)\) for the earlier R. On \(R\le |x|_\infty\le(51/50)R\) interpolate from the level R frame to the next using the linear radial weight in max norm and normalize. Both frames are available with spare room. The Lipschitz cost is \(O(1/R)\) times the difference, also across the endpoints by comparison with the common frame there. Since \(r(x)\le1+2(51/50)R\), we get (3). Choose arbitrary frames on the finite interior. In particular \(A=o(1/r)\). This construction does not sum a series of frame errors from infinity.

## 4. Improving the critical power by inversion

Write \(a=\delta f,\ b_3=d f\). Everywhere, with the actual finite core included,
\[
                      f=dG*a+\delta G*b_3 .                                  \tag{4}
\]
The convolutions converge absolutely, for example by the square summability of f, its first differences and the first differences of G. Applying L gives \(L f\) on the right. Both sides tend to zero at infinity by approximation in \(\ell^2\) and Cauchy, so the difference vanishes by the maximum principle.

Use \(\|w\|_s=\sup_x r(x)^s |w(x)|\). For \(0<s<3\),
\[
            \sum_y r(x-y)^{-3} r(y)^{-1-s}\le C_s r(x)^{-s}.                  \tag{5}
\]
Split at half the radius near 0 and x, and sum dyadic annuli beyond twice the radius. By (2)–(3), outside a sufficiently large ball the pair of sources in (4) is a linear operator on a fixed stencil of f with matrix size bounded by \(\eta/r\) for arbitrarily small \(\eta\). This assertion is about the given field only. For example use the rank-one map taking that stencil vector to the actual pair, and zero for a zero vector. Freeze the map. The part of (4) using these exterior sources now has operator norm \(<1/2\) on both weighted spaces \(s=2,11/4\) by (5). The remaining finite part is \(O(r^{-3})\). The Neumann series yields the same f in the stronger space, by uniqueness in the weaker. Thus \(m=O(r^{-11/4})\).

When \(m=O(r^{-\lambda})\) for \(\lambda\ge11/4\), (2)–(3) give sources \(O(r^{1-2\lambda})\). Their total sums are zero. In fact both are absolutely summable and \(\delta a=0,\ d b_3=0\). Taking Fourier transforms at small momenta in every coordinate direction shows that the contraction of \(\widehat a(0)\), respectively the wedge of \(\widehat b_3(0)\), by every coordinate vector vanishes. This proves both cancellations, including the second because \(3<4\).

In (4) subtract the kernel value at x from the kernel at \(x-y\). On \(|y|\le |x|/2\) the difference is \(O(|y|r^{-4})\) by the second Green differences. On the complement sum the kernels absolutely as in (5). For source power \(q=2\lambda-1\) the result is \(O(r^{1-q})\) for \(4<q<5\) and \(O(r^{-4})\) for \(q>5\). Thus \(\lambda=11/4\) gives \(7/2\), which gives 4. This proves (1). In this same gauge the first-order sources are now \(O(r^{-7})\).

The script checks the shell coverage algebra, the signs in the nonlinear cube equation and the exponents. The exterior argument is analytic.
