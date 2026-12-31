# Bulk accuracy and exponential concentration from the terminal grid

30 December 2026, w-9c5a. This note proves a finite-dimensional result about a class of positive gauge measures. The input is local, at the **last** level of a multiscale integration. It will let us transfer a local curvature measurement to the actual time vacuum, uniformly in the spatial volume. Large-field activities need only a small absolute upper bound and a prescribed value on the good set. They may have signs.

## 1. A terminal comparison theorem

Use a fixed compact matrix Lie group with its normalized Hilbert–Schmidt chord \(r\), real invariant Lie inner product, Lie dimension \(s\), Haar probability and Wilson cost \(r^2/2\). Write \(k(U)\) for the Lie projection of \((U-U^\dagger)/2\). The coordinate estimates needed below are \(k(e^x)=x+O(|x|^3)\), \(r(e^x)^2=|x|^2+O(|x|^4)\), \(|k|\le r\le2\). Faithfulness gives one identity chart containing all sufficiently small chords.

Let
\[
 B\to\infty,\quad W=\exp((\log\log B)^2),\quad
 q=4\lceil W^{1/3}/4\rceil,\quad u=\lceil(\log B)^2\rceil,\quad
 t=W/\sqrt B,\qquad B/2\le z\le 2B .
\]
Take a four-dimensional periodic grid of side \(p\) any multiple of \(q\), including \(q\) itself. Put \(V=p^4\). Constants may depend on the fixed group and scheme but are uniform in \(p\), in finer ancestry and in \(B\). Write \(d\) for the cubical curl from edges to oriented plaquettes, and label positive faces by \((x,i,j)\), \(i<j\). Consider an unnormalized nonnegative density relative to product Haar
\[
                      e^{-z S(U)-E(U)}\, K(U) .                         \tag{1}
\]
A site scalar is **removed** in (1). Here are sufficient assumptions.

1. \(S\) is a sum of direct plaquette terms and nonnegative row squares. The direct terms equal \(c_d r^2/2\) at \(r\le t\), and are at least \(c t^2\) otherwise, with \(c_d\) bounded above and away from zero and \(c>0\). Each row square is half the squared norm of a sum of \(k(U_f)\)'s transported to its root by adjoints on paths, or is zero by a selector. Finite weighted channels with nonnegative weights are allowed. Use uniform exponential absolute row and column bounds in the lengths of the paths, including the distance of every read from its root. The selector is one whenever all plaquettes within \(C(1+\log B)\) of the row are good (\(r\le t\)). In particular all rows are on if all faces are good.
2. The flat rows come from common translation-invariant real cover kernels \(J\) by path periodization on every period, with channel weights absorbed by square roots. They act trivially on color, up to the identity tensor. Their flat form metric is \(H=c_d I+J^*J\), uniformly bounded with the stated exponential decay, \(H(0)=I\) in Fourier coordinates. Oriented changes of plaquette convention are included in these flat maps. Denote their periodization by \(H_p\).
3. \(|E|\le \omega_B V\), \(|K|\le e^{\omega_B V}\) with \(\omega_B\to0\). Also \(K=1\) on the all-good set. No smallness of \(V\omega_B\) is required.

Let \(I_p(z)\) be the integral of (1). Let \(\mu_p\) be its normalized law. On a separate periodic **\(q\)**-grid use the centered Gaussian \(Y\) with density proportional to \(\exp(-\langle Y,H_qY\rangle/2)\) on the real exact two-forms \(\mathrm{im}\,d\) with all colors. Define bounded readings
\[
 f_x(U)=e^{-B r(U_{x,12})^2/2},\qquad
 g_x(Y)=e^{-(B/z)|Y_{x,12}|^2/2}.
\]
The temporal coordinate is 4. Fix \(j\ge1\) and allow either \(F_x=f_x\) or \(F_x=f_x f_{x+j e_4}\). Call \(m_F(z)\) the expectation of the corresponding \(g\) expression in the \(q\)-periodic Gaussian. These expectations can depend on the ancestry. All comparisons use the same ancestry in (1) and in \(m_F\).

**Theorem.** There is a number \(A_q(z)\) independent of \(p\), with
\[
 \left| V^{-1}\log I_p(z)- A_q(z)\right|\le \eta_B,\qquad
 |A_q(z')-A_q(z)|\le 2s\,|\log(z'/z)|,\quad \eta_B\longrightarrow0.       \tag{2}
\]
For each fixed \(\delta,\theta>0\), every deterministic subset \(D\) of sites with \(|D|\ge\theta V\), and \(B\) sufficiently large,
\[
 \mu_p\!\left\{\left||D|^{-1}\sum_{x\in D} F_x-m_F(z)\right|>\delta\right\}
                   \le e^{-c_{\delta,\theta} V}.                        \tag{3}
\]
The limit \(B\to\infty\) concerns uniformity of the estimates. One later fixes one such \(B\) before sending the bare mesh to zero.

The volume exponent in (3) and the vanishing cost per site in (2) matter together. A fixed crude bound on \(|\log I_p|/V\), or a variance estimate by itself, does not have the strength needed for the time-vacuum application.

## 2. One open Gaussian per tile

Tile by \(q^4\)-site open cubes \(Q\), cutting every link between tiles, including links across the last seam. Use a coordinate-order tree in each tile starting at its lower corner. Tree gauge fixing leaves independent Haar coordinates on all other links including the cuts. Indeed integrate the root-to-vertex transports successively, changing every nontree link by left and right translations on its endpoints. The forest variables have total mass one. This argument applies to gauge-invariant densities and readings as in the application. Equivalently take the bounds on (1) after any such frame choice, since the direct actions, transported row norms and the readings are gauge invariant. The bounds on \(E,K\) use no frame choice.

Call a tile regular if all of its **internal** faces are good. Every internal link in tree gauge on a regular tile has chord at most \(Cq^2 t\). Compare the path to its source followed by the link with the coordinate-order path to its target. They differ by \(O(q^2)\) adjacent swaps, each costing at most \(t\) by bi-invariance. Use scaled logarithms \(x_e=\sqrt z\log U_e\) on the free internal links in this gauge and \(x_e=0\) on the tree. Put \(y=d_Q x\) on internal faces. The same swap argument additively gives
\[
 \|x\|_\infty\le C q^2\|d_Q x\|_\infty,\qquad
 \|x\|_2\le C q^4\|d_Q x\|_2 .                                         \tag{4}
\]
In particular \(d_Q\) is injective in these coordinates. Conversely every curl on the open cube is in their image, since subtracting a gradient can set the tree to zero.

Retain direct terms on all internal faces. Keep the square rows rooted farther than \(4u\) from the tile boundary and truncate their paths at length \(u\), with an inessential constant buffer for orientations. Write \(J_{\rm in}\) for these flat rows. Set
\[
  Q_0(x)=\tfrac12 c_d\|d_Q x\|^2+\tfrac12\|J_{\rm in}d_Qx\|^2 ,
 \quad
  G_q(z)=(h_0 z^{-s/2})^{m}\int_{\mathbb R^{sm}} e^{-Q_0(x)}\,dx ,
 \quad A_q(z)=q^{-4}\log G_q(z).                                        \tag{5}
\]
Here \(m\le4q^4\) is the number of free internal links and \(h_0>0\) is the Haar chart density at zero. Formula (5) gives the claimed Lipschitz estimate. By (4) and the uniform upper bound for \(d_Q\) and \(J_{\rm in}\) the precision lies between \(c q^{-8}I\) and \(C I\). In particular
\[
                         |\log G_q(z)|\le C q^4\log B .                  \tag{6}
\]
The unbounded Gaussian in (5) induces on \(y\) the centered Gaussian with form metric \(c_d I+J_{\rm in}^*J_{\rm in}\) restricted to the exact subspace. The Jacobian for this linear change is constant. The curvature covariance operator is bounded by \(1/c_d\) even where the link covariance is large.

## 3. Two partition bounds

On a regular tile all internal logarithms have size at most \(C q^2 W\) in scaled units. Haar chart replacement by the factor in (5), the direct Taylor expansion and replacement of \(\sqrt z k(U_f)\) by \(y_f\) cost \(o(1)\) per site in the exponent. In fact \(\sqrt z k(U_f)=y_f+O(B^{-1/2}(q^2 W)^2)\) by multiplication of the four links. An adjoint along a retained path differs from the identity by \(O(uq^2 W/\sqrt B)\). The omitted tail of any row has scaled norm at most \(C\sqrt B e^{-c'u}\) even if it runs through arbitrary fields. A squared-norm difference costs at most the difference of the vectors times the sum of their norms. Hence a bound for all these errors per site is
\[
               \rho_B=C B^{-1/2}(1+u+q+W)^C+C B e^{-c'u}=o(1) .        \tag{7}
\]
Enlarge the fixed constants as needed. The retained selectors are on in every regular tile for \(B\) large.

For an upper bound, fix the set of irregular tiles, of cardinality \(r_0\). Each pays \(c' W^2\) from an internal bad direct term. Drop all other unretained direct costs and row squares, integrate every free cut or irregular link with total mass one, and enlarge each regular integral to (5). With \(m_0=V/q^4\) this gives
\[
 I_p(z)\le e^{(2\omega_B+\rho_B)V} G_q(z)^{m_0}
                    \big(1+e^{-c' W^2}/G_q(z)\big)^{m_0}.              \tag{8}
\]
The ratio in parentheses besides one is at most \(e^{-c''W^2}\), since \(q^4\log B=o(W^2)\). The same bound with the corresponding binomial terms retained works for an event, with the event restricted in the regular Gaussian coordinates in any way implied by the original event.

For a lower bound fix every cut link in its tree-gauged frame to a chord ball of radius \(B^{-1/2}\). Total log cost is \(O((V/q)\log B)\). For each tile use
\[
                Q_+(x)=Q_0(x)+C_1\sum_{e\in\partial Q}|x_e|^2,
\]
where \(\partial Q\) contains internal links within \(10u+10\) of the boundary. Restrict all internal \(|y_f|\) and all boundary \(|x_e|\) to at most \(\epsilon_1 W\) for a sufficiently small fixed \(\epsilon_1>0\). In the \(Q_+\) Gaussian their single-component variances are bounded by constants, by the direct and added terms. A union bound costs at most half the mass for large \(B\), **in each tile**. By (4) all local chart estimates hold. All internal faces now satisfy \(r\le t\) by the Taylor estimate and all faces crossing cuts satisfy it by the four-link triangle inequality. Thus \(K=1\).

For this restriction, the full action times \(z\) is bounded above by the sum of the \(Q_+\)'s plus \(O((u/q+\rho_B)V)\) at suitable fixed \(C_1\). To verify it, use (7) for interior rows and the direct part. Bound the remaining direct terms by the sum of their four squared scaled chord sizes. For rows within \(4u\) of the boundary, first discard paths longer than \(u\) with the uniform error (7). Every remaining face touches only links in the indicated enlarged boundary or cut set. Squaring and summing costs at most a constant times the sum of those squared scaled chord sizes by the absolute row and column bounds and orthogonality of the transports. Cut links have bounded scaled size. No alignment of the gauges of adjacent tiles is required. The loss from adding \(C_1\) is at most \(C q^3 u\log(2q)\) in log integral per tile: conjugate the added precision by the inverse square root of the original one and use rank \(O(q^3 u)\) and norm \(O(q^8)\) by (4). This proves (2), with for example
\[
       \eta_B=C\big[\omega_B+\rho_B+(u/q)\log(2Bq)+q^{-4}\big].
\]
The lower estimate does not require high probability of the all-good event on a growing torus. It only needs the displayed cost per tile.

## 4. Comparing the two Gaussian means

Embed the tile curvature space into all periodic face coordinates on one \(q\)-grid by setting omitted faces to zero. Denote its exact subspace by \(S_o\) and the periodic exact subspace by \(S_p\). The two curl matrices, padded by zeros for cut columns and rows on the open side, differ in \(O(q^3)\) rows. Thus the orthogonal projections \(\Pi_o,\Pi_p\) differ in rank \(O(q^3)\): each range is contained in the other plus the range of the difference matrix, and the projections agree on the intersection and the common perpendicular.

Use a common range-\(u\) truncation of the flat periodic rows. Replacing the full periodic metric by this one costs \(O(e^{-c'u})\) in operator norm. Compared to the resulting periodic rows, the open rows after zero padding differ in \(O(q^3 u)\) rows. This includes every site omitted by the interior test. Extend the direct metric as \(c_d I\) everywhere. Thus the two metrics differ by a matrix of rank \(O(q^3 u)\), after the exponentially small replacement. For an orthogonal projection \(\Pi\) and a uniformly positive bounded metric \(H'\), the corresponding degenerate Gaussian covariance is
\[
              C(\Pi,H')=\Pi(\Pi H'\Pi+I-\Pi)^{-1}\Pi .
\]
All inverses are bounded by a common constant, and the inverse difference identity preserves the rank bound. The trace norm of the difference of the tile covariance and the original periodic covariance is therefore
\[
                         O(q^3 u+q^4 e^{-c'u}).                         \tag{9}
\]
Tree coordinates are absent from this estimate.

For each single or two-face reading in the tile, the Gaussian expectation changes by at most a constant times the sum of the absolute covariance differences on those coordinates. One proof uses the Gaussian integral \(\det(I+(B/z)C_{\rm small})^{-1/2}\), whose first derivatives are bounded along the segment of positive semidefinite small covariances. On summing over arbitrary allowed anchor sites, each coordinate occurs a bounded number of times. The sum of absolute selected matrix entries is at most \(C\) times the trace norm: pair the difference with the matrix of their signs, of bounded row and column sums. Thus (9) controls the **sum** of the errors at any subset of the internal readings. Translation invariance gives exactly \(m_F(z)\) for the periodic expectations. The \(O((1+j)q^3)\) anchor sites per tile where the two required faces do not fit can be dropped.

## 5. Exponential concentration

It suffices to take \(0<\delta\le1\). For each irregular tile pattern use the upper estimate of Section 3. Put \(h=\delta\theta/16\). Patterns with at least \(h m_0\) irregular tiles have aggregate normalized weight at most
\[
       \exp\big[(2\omega_B+\rho_B+\eta_B)V+
                    (\log2)m_0-c''W^2 h m_0\big]\le e^{-V}
\]
for sufficiently large \(B\), by \(W^2/q^4\to\infty\). In all other patterns omit the irregular tiles and the boundary anchors of Section 4 from \(D\). Compare the remaining sum with the sum of the corresponding \(g\) readings, dividing throughout by the original \(|D|\). On each retained anchor the Taylor error is \(o(1)\) uniformly by (7), or directly by the bounded derivative of the Gaussian reading applied to the scaled chord norm. The omitted entries change either normalized sum by at most \(h/\theta+O((1+j)/(\theta q))\). By (9) the remaining Gaussian mean differs from the corresponding fraction of \(m_F(z)\) by \(O((u/q+e^{-c'u})/\theta)\). Consequently the event in (3) implies a deviation by at least \(\delta/2\) from the expectation of this restricted Gaussian sum when \(B\) is large.

In the product Gaussian law on the regular tiles the curvature covariance has operator norm at most \(1/c_d\). The Euclidean Lipschitz constant of the normalized sum in curvature coordinates is at most \(C/\sqrt{|D|}\). Indeed the derivative of \(y\mapsto e^{-(B/z)|y|^2/2}\) is uniformly bounded and each face is used at most twice. Composition with a square root of the covariance increases this constant by at most \(c_d^{-1/2}\). The ordinary Gaussian concentration inequality now gives probability at most \(2e^{-c\delta^2\theta V}\). The proof uses no independence between neighboring plaquettes. Multiplying the restricted version of (8) by this factor, summing patterns and using (2) absorbs \(\exp(o_B(1)V)\). This proves (3). For example the Gaussian inequality follows by interpolating two independent standard vectors by \(X\cos v+Y\sin v\), \(0\le v\le\pi/2\). Its derivative vector is independent standard at each \(v\). Jensen's inequality on the angle and then the Gaussian moment-generating function give the centered exponential bound \(\exp(\pi^2 L^2 t^2/8)\) at Lipschitz constant \(L\).

## 6. Relation to the Wilson hierarchy

For the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), use its (7.4) at the terminal level, with the factor \(e^{vV}\) removed. The direct clipped cost and the selector of Section 7.4 meet item 1 since \(r\le2\), \(r_{\rm sel}\) is fixed and \(t=W/\sqrt B\). Section 7.3(1) gives item 2, using the square-root rows with their path labels and the fixed terminal smoothing data, uniformly in the finer ancestry. Here \(H\) denotes the metric in that factorization. The good-domain indicators and the classical, loop and regular bounds there give
\[
       |E|/V\le C[B(t^3+t^4)+B^{o(1)}t^2+B^{-11/10}]=o(1).
\]
For the forced gas, drop all constraints after taking absolute values and retain the unordered-family factorial. This bounds it by \(\exp(V e^{-W^{1/5}})\). Its value on the all-good set is one because each activity has a nonempty current flag set. These facts prove item 3, with nonnegativity supplied by the actual pushforward. All smallness conditions here concern the final level with fixed smoothing and group. No new support norm is needed for this theorem.

The resulting precision of pressure comparison is \(o_B(1)\) per **coarse** site. There is an additional scalar \(v\) at each period. For a comparison between periods that scalar must also be controlled, as in [the period descent](period_descent.md). Within one period the scalar cancels exactly from (3). The companion checks test the finite-dimensional curl, rank, determinant and concentration steps and give a failure example for treating the error in pressure as an uncontrolled constant per site.
