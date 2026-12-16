# A finite-graph duality for the probabilistic Hadwiger–Nelson problem

**Review draft.** This note does not decide whether six colors suffice. It proves an equality of two optimization values, and does not yet have a Lean formalization.

## Statement

Fix an integer $k\ge2$. For a finite simple unit-distance graph $G$ with at least one edge, let $b_k(G)$ be the minimum fraction of edges whose endpoints agree in a labeling by $k$ colors. A unit-distance graph here need not include every unit-distance pair of its vertex set. For a measurable periodic coloring of the plane, let its defect be the probability of agreement across a unit segment with a uniform first endpoint modulo the period lattice and an independent uniform direction. Then

$$\sup_G b_k(G)=\inf_{\text{measurable periodic }c}\Pr[c(X)=c(X+U)].$$

The right side also equals the infimum over asymptotic colorings in Definition 3 of Bourgeat–Heinrich–Melotti–Robert. This addresses their [arXiv:1501.02441, Theorems 1–2](https://arxiv.org/abs/1501.02441), where this direction was left open beyond two colors. Gwyn–Stavrianos [arXiv:2008.07987, Definition 3.1, Theorem 3.7 and Conjecture 3.8](https://arxiv.org/abs/2008.07987) gave the finite weighted minimax version and posed the corresponding general-graph equality. The strongest external input below is the planar spectral rigidity theorem in OpenAI's [The Euclidean plane is not five-colorable, transfer section](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex).

## Algebraic plane and weighted dual

Use the algebraic plane $E=(\overline{\mathbb Q}\cap\mathbb R)^2$ and its algebraic rotation group $K$, as in the transfer section. Write $b$ for the supremum over finite unit-distance graphs in $E$ and nonnegative edge weights of sum one, using minimum weighted defect in place of $b_k(G)$. Restricting to algebraic vertex coordinates does not change the finite-graph supremum: a real unit-distance realization with distinct vertices satisfies polynomial equations and strict inequalities over $\mathbb Q$, so real closed field transfer gives an algebraic realization of the same listed edges and distinctness.

For each finite edge list, the convex hull of the edge-defect vectors of all colorings meets the box of vectors with every coordinate at most $b$. Otherwise the nonnegative normal of a separating hyperplane, normalized to sum one, would yield a weighted defect strictly greater than $b$. The compactness of the probability measures on the compact metrizable space $[k]^E$, and the finite intersection property for these closed cylinder inequalities, now give a law whose defect on every algebraic unit edge is at most $b$. Average this law along a Følner sequence for the amenable discrete group $E\rtimes K$ and take a weak limit. The constraints remain closed and invariant under this action.

The same compactness argument gives Gwyn–Stavrianos's general-graph equality when arbitrary random vertex colorings are interpreted as laws on the product space: use weak-* compactness of Radon laws, do not assume joint measurability in the vertex, and truncate summable edge weightings to finitely supported ones. The measurable-plane step is additional.

## Transfer at positive defect

In the invariant algebraic law, let $f_i$ be the indicator that the origin has color $i$. Take
$$p_i=\mathbb E(f_i\mid\mathcal F_c),\qquad q_i=f_i-p_i.$$
where $\mathcal F_c$ is the continuous factor of the cited transfer section. Then $p_i\ge0$ and $\sum_i p_i=1$. Both vectors are rotation-fixed. The scalar translation spectral measure of $q_i$ is invariant under the algebraic rotations and gives the continuous-character subgroup measure zero. The cited spectral rigidity theorem therefore says that this measure is a multiple of Haar measure on the dual of the discrete translation group. Its Fourier coefficient at any nonzero translation vanishes. The continuous and orthogonal subspaces are translation invariant, so for every $z\in E\setminus\{0\}$,
$$\langle p_i,T_zp_i\rangle=\langle f_i,T_zf_i\rangle.$$
This step uses the invariant law, not zero defect.

The extended continuous representation has positive, constant-preserving operators $T_x$ for $x\in\mathbb R^2$. Strong continuity extends the defect bound to all real unit directions $u$:
$$\sum_i\langle T_xp_i,T_{x+u}p_i\rangle=\sum_i\langle p_i,T_up_i\rangle\le b.$$
Choose a jointly measurable representative of $(x,\omega)\mapsto (T_xp_i)(\omega)$. For example, approximate the strongly continuous $L^2(\Omega)$-valued map by simple functions on each bounded box and take a subsequence converging in the product space. The simplex constraints hold almost everywhere; fill the exceptional set arbitrarily. By Fubini, both endpoints are represented correctly for almost every $(x,u,\omega)$ under area, angular and probability measure.

Partition the plane into half-open squares of diameter less than one. Use one independent uniform random number per square, independent also of the probability field, and choose the color by its cumulative probabilities at each point. Unit-distance endpoints necessarily belong to different squares. Thus their conditional agreement probability is exactly the inner product of their two probability vectors. This gives jointly measurable random hard colorings with expected area-and-angle defect at most $b$ on every bounded center window. It is unnecessary to posit an independent random variable for every point.

On a square of side $L>2$, take a realization with integrated agreement rate on the centers of distance at least one from its boundary at most $b+\varepsilon$. Cut this realization to the square and periodically repeat it. Only centers within distance one of the boundary may see altered endpoints. Their area proportion is at most (4/L). This proves that the infimum of periodic defect is at most $b$.

Conversely, rotating and translating any weighted finite graph uniformly relative to a period lattice makes the expected weighted defect exactly the periodic needle probability. The same lower bound for asymptotic colorings follows by cutting off a fixed-width boundary strip around each large square before averaging, or directly from Bourgeat et al.'s Theorem 2 in the unweighted case. Hence periodic and asymptotic infima agree once the weights have been removed.

## Removing edge weights

Fix $G$ with weights of sum one, and let $D$ be the finite set of its unoriented edge directions in $S^1/\{\pm1\}$. In the finitely generated abelian group generated by $D$, take a finite nonempty set $R$ with $|RD|/|R|$ as close to one as desired, using Følner sets (and adjoining the identity to the translation test set). Choose one algebraic rotation representative of each member of $R$. Rotate a copy of $G$ by every representative. The finitely many rotated vertex coordinates generate a finitely generated torsion-free additive subgroup $\Lambda\subset E$. In integer coordinates in a basis of $\Lambda$, take a large box $P$ and a common interior sub-box $P'$ so that, for every $t\in P'$, all copies translated by $t$ lie in $P$, and $|P'|/|P|\to1$ as the box grows. Translate original coordinates first if desired; the argument uses only the finite coordinate offsets.

Let $H$ be the simple edge union of these rotated, translated copies. Every labeling of $H$ incurs total weighted defect at least $|R||P'|\,b_k(G,w)$ when summed over the copies. An actual unoriented edge of $H$ can be counted at most once per original edge of $G$: its direction fixes the rotation class, the representative is fixed, and its endpoints then fix the translation. Thus its total coefficient is at most one. There are at most $|RD||P|$ distinct edges, since for each unoriented direction one can fix an orientation, and its starting point lies in $P$. Consequently
$$b_k(H)\ge b_k(G,w)\,\frac{|R|}{|RD|}\,\frac{|P'|}{|P|}.$$
Taking the two box limits in this order proves that the unweighted finite supremum is $b$. The argument does not claim a result about induced unit-distance graphs with the extra edges counted without weights.

## Review request and verification boundary

Please check the use of algebraic rotation-invariant spectral rigidity at nonzero defect, especially the jointly measurable representative and independent-square rounding. Also check the edge multiplicity bound in the unweighting step. No numerical bounds or Lean proof are asserted. The equality does not compute its common value for (k=6).

## Extension: weighted finite duality in higher dimensions

The same argument gives the weighted finite-graph equality in every Euclidean dimension \(d\ge2\). This does not claim the unweighted equality beyond the plane. Ordinary versus measurable colorability at zero defect has already been treated by [Davies, arXiv:2610.12301](https://arxiv.org/abs/2610.12301) and [Koshelev–Kupavskii–Voronov, arXiv:2610.18907](https://arxiv.org/abs/2610.18907). For positive defect, use the latter paper's Lemma 5.1 to pass the bound through vertical averaging, as follows.

On the algebraic \(d\)-space, average the law over translations and algebraic rotations in the first coordinate plane only. This group is amenable. Take the factor of observations continuous under translations in that plane. For a rotation-fixed label indicator, the scalar spectral measure on the orthogonal complement gives zero mass to planar continuous characters. Disintegrate this measure over the characters of the other coordinates. The rotation group acts only in the first plane and is countable, so the conditional measures are almost surely invariant under all its elements. Planar rigidity says that the conditional measures are Haar on the planar dual. Their Fourier coefficients at nonzero planar displacements vanish. Thus projecting onto this first factor preserves the defect at every algebraic unit direction with a nonzero planar component.

Inductively assume that the current weights \(p_i\) are continuous in the plane and in the previously processed coordinates, and that their summed correlation is at most \(b\) for all algebraic unit directions with nonzero planar component. Fix such a unit vector \(u=(h,z)\), with \(h\ne0\) the planar component, and choose one of the remaining coordinate directions \(e_j\), whose component in \(u\) is \(z_j\). If \(s\) is a sufficiently small algebraic number, change \(z_j\) to \(z_j+s\) and replace \(h\) by
\[
 h_s=h\sqrt{1-(2z_js+s^2)/|h|^2}.
\]
The resulting algebraic vector is again unit and nonvertical. By the norm continuity in the plane and Cauchy–Schwarz,
\[
 \sum_i\langle p_i,T_{u+s e_j}p_i\rangle\le b+o(1),
 \qquad s\longrightarrow0,
\]
uniformly on shrinking supports of the averaging kernels of Lemma 5.1. Apply that lemma to translations along \(e_j\). The averages converge in norm to the projection \(Q\) onto observations continuous along \(e_j\). Testing the average against the other factor and using the support bound gives
\(\sum_i\langle p_i,T_uQp_i\rangle\le b\).
Since \(Q\) commutes with translations, this is the summed correlation of \(Qp_i\) at \(u\). The projection preserves positivity, the constant one, and the previously obtained directions of continuity. Induction gives full continuity. The allowed algebraic unit directions are dense in the sphere; the measurable representatives, cube rounding with diameter less than one, and periodic cut-and-repeat now apply in dimension \(d\).

In this extension the lower bound is obtained by uniformly rotating and translating the finite graph in dimension \(d\). The upper bound uses only the amenable planar subgroup. It neither averages the discrete full rotation group nor uses the planar step for removing weights.

### Unweighted narrow-band limit

The weighted conclusion also determines the limit of the *unweighted* finite optimization problems with allowed edge lengths in \([1-\delta,1+\delta]\), as \(\delta\downarrow0\). This is a limit statement, not an unweighting result at \(\delta=0\).

For the lower bound, fix one finite weighted unit-distance graph and replace each vertex by \(N\) distinct points in a ball of radius \(\delta/4\) about it. Across a pair of fibers corresponding to an original edge \(e\), keep each of the \(N^2\) edges independently with probability \(w_e/\max_f w_f\); ignore all other pairs. All retained edges have allowed lengths. For any labeling of all the fiber points, the expected number of retained monochromatic edges is at least \(N^2 b_k(G,w)/\max_f w_f\): independently drawing one point from each fiber gives a random original-graph labeling. For a fixed labeling the sampled count concentrates at scale \(any fixed positive multiple of \(N^2\)\), and a union bound over the \(k^{N|V(G)|}\) labelings makes the lower bound uniform to within any preset error times \(N^2\). The total sampled edge count concentrates about \(N^2/\max_f w_f\) (assuming the original weights sum to one). Thus a simple unweighted narrow-band graph attains the original weighted value to arbitrary accuracy.

For the matching upper limit, fix a measurable periodic coloring. Its needle defect at length \(r\) is continuous in \(r\) because translations of its label indicators on the period torus are norm-continuous in \(L^2\). Isotropic placement of any narrow-band graph bounds its minimum monochromatic edge fraction by the supremum of that coloring's defect over the band. Let the band shrink, then take the infimum over periodic colorings. The weighted duality shows this is also the lower limit established above.


## An effective finite-grid bracket

The periodic integral evaluated by Gwyn–Stavrianos (Theorem 2.22) also gives a finite optimization when labels are constant on square cells. The additional point here is a uniform error bound relative to **all** measurable periodic colorings, with no regularity on their color classes.

Take an integer \(N\), a side length \(L\ge3\), and \(h=L/N<1/\sqrt2\). Let \(m_k(L,N)\) be the minimum needle defect among the \(k\)-colorings of the square torus of side \(L\) that are constant on each of its \(N^2\) cells of side \(h\). Write \(b(L)=4/(\pi L)-1/(\pi L^2)\). Then
\[
 0\le m_k(L,N)-\epsilon_k
 \le b(L)+\frac4\pi(1-1/k)\sqrt h .
\]

To see this first for a fixed square torus, use normalized Haar measure, write \(f_i\) for the color indicators, and let \(T\) average unit translations. The defect is \(\sum_i\langle f_i,Tf_i\rangle\). Let \(P\) be orthogonal projection by averaging on each cell. Its complement satisfies \(\|(I-P)g\|_2\le(h/\pi)\|\nabla g\|_2\) by the Neumann Poincaré inequality on a square (the first nonzero eigenvalue is \(\pi^2/h^2\)). The Fourier multiplier of \(T\) at angular frequency length \(r\) is \(J_0(r)\), with \(|J_0(r)|\le\sqrt{2/(\pi r)}\) as above. Split a test function \(g\) into angular frequencies of lengths at most and greater than \(R\). On the low part the gradient estimate bounds \(\|(I-P)Tg_{\mathrm{lo}}\|_2\) by \((h/\pi)\sqrt{2R/\pi}\,\|g_{\mathrm{lo}}\|_2\); on the high part contractivity bounds it by \(\sqrt{2/(\pi R)}\,\|g_{\mathrm{hi}}\|_2\). With \(R=\pi/h\), the coefficients coincide and the two input parts are orthogonal. Hence \(\|(I-P)T\|\le 2\sqrt h/\pi\). Since \(T\) and \(P\) are self-adjoint,
\[
  T-PTP=(I-P)T+PT(I-P),\qquad
  \|T-PTP\|\le4\sqrt h/\pi.
\]
The difference kills constants; \(\sum_i\|f_i-\int f_i\|_2^2=1-\sum_i(\int f_i)^2\le1-1/k\). Independently choose one label per cell with probabilities \((Pf_i)_i\). The modulus conditions on \(L,h\) ensure that unit-separated points are never in the same cell on the torus: a lift of the cell difference is either shorter than \(1\) or at least \(L-\sqrt2 h>1\). The expected defect is exactly \(\sum_i\langle f_i,PTPf_i\rangle\), so at least one deterministic cell coloring meets this upper bound.

For any measurable periodic coloring with an arbitrary period lattice, cut out a square of side \(L\) at a translation uniformly distributed in its original period and repeat that square. For a unit direction \(u\), the fraction of origins whose needles cross the cut is \(1-(1-|u_1|/L)(1-|u_2|/L)\). Off the crossing event, the expectation over translations is the original directional defect on the retained origins; on crossings the error is at most the crossing fraction. Directional averaging gives \(b(L)\), since \(\mathbb E|u_i|=2/\pi\) and \(\mathbb E|u_1u_2|=1/\pi\). The infimum over translations is bounded above by the expectation. Apply the cell-rounding bound and then take the infimum over the original colorings. The lower inequality is by inclusion.

This is an algorithmic bracket, not merely convergence along a subsequence. For its weights, given angle \(\theta\), the offset between the two cell indices is distributed as \(\lfloor V+(\cos\theta,\sin\theta)/h\rfloor\) modulo \(N\), where the coordinates of \(V\) are independent uniform on \([0,1)\). The starting cell is uniform and independent of \(V\). Thus a finite weighted graph on the cells computes the exact objective; its weights are integrals of products of two piecewise-linear tent functions of the displacements. These integrals can be enclosed to arbitrary rational precision. For example, evaluate the conditional loss at the midpoints of \(M\) equal angular intervals: coupling using the same \(V\) bounds the error for every labeling simultaneously by \(\sqrt2\pi/(Mh)\), before numerical evaluation error. Indeed, changing either displacement by \(a\) changes its floor with probability at most \(|a|\). Enumerating all labelings, or certifying the resulting finite weighted optimum by other means, therefore gives a two-sided interval for \(\epsilon_k\) of any prescribed positive width. Before angular quadrature, \(O(\eta^{-6})\) cell vertices suffice for a discretization error at most \(\eta\in(0,1)\), by choosing \(L\) of order \(\eta^{-1}\) and \(h\) of order \(\eta^2\). This does not give a practical running-time guarantee. The cell graph is not an exact unit-distance graph, and non-\(k\)-colorability of one grid alone does not certify positive \(\epsilon_k\); its quantitative optimum must exceed the error.

The exponent \(1/2\) cannot be improved uniformly for the **cell-average rounding step** itself. On the square torus of side \(4\), take \(N\equiv2\pmod4\) and alternate two labels in vertical stripes of width \(h/2\), aligned so that each cell contains both labels equally. If \(s=\pm1\) denotes the two labels, then \(Ps=0\). The only nonzero Fourier coefficients have frequencies \(2\pi m/h\) along the horizontal coordinate, for odd nonzero \(m\), with squared magnitudes \(4/(\pi^2m^2)\). For positive odd \(m\), the argument \(2\pi m/h\) is an odd multiple of \(\pi\), so the Bessel asymptotic gives \(J_0(2\pi m/h)=-\sqrt h/(\pi\sqrt{2m})+O((h/m)^{3/2})\), uniformly as \(h\to0\). The expected increase in defect upon independent cell rounding is therefore
\[
 \tfrac12-\tfrac12(1+\langle s,Ts\rangle)
 =\frac{2\sqrt2}{\pi^3}\Bigl(\sum_{m\ge1,\ m\ {\rm odd}}m^{-5/2}\Bigr)\sqrt h+O(h^{3/2}).
\]
This is not a matching lower bound for the error between the global minima.

## A three-color numerical consequence

For the plane, the minimum three-color needle defect obeys
\[
  \epsilon_3 \ge \frac{75253}{825270} > \frac1{11}.
\]
Here \(1/11\) is the Moser-spindle lower bound reported in Bourgeat et al., Section 4.3, and in the table in Gwyn–Stavrianos, Section 2.6. The calculation uses the four-point diamond (two equilateral unit triangles sharing an edge), rather than enumerating three-colorings of a larger unit-distance graph.

Let \(P(t)\) be the agreement probability at distance \(t\), averaged over translations and direction for a measurable periodic three-coloring, and put \(p=P(1)\). If the two tips of the diamond have different colors, at least one of its five unit edges must agree. Therefore \(5p+P(\sqrt3)\ge1\).

Write \(P(t)=\int J_0(rt)\,d\nu(r)\) by Fourier expansion on the period torus, collapsing the three indicator spectra onto their frequency lengths. The measure has mass one, and its mass at zero is at least \(1/3\) (the sum of squares of the three color densities). Set \(a=2509/5000\). The companion checker verifies \(J_0(\sqrt3 r)-aJ_0(r)<49837/100000\) for all \(r\ge0\). On \([0,5]\) the grid step is \(1/40000\): even/odd alternating Bessel series truncations give exact rational comparisons at each grid point, and the derived function has Lipschitz constant less than \(9/4\) by the cosine integral for \(J_0\). Beyond 5, the bound \(|J_0(r)|\le\sqrt{2/(\pi r)}\) suffices. For completeness, let \(w(r)=\sqrt r J_0(r)\) and \(q(r)=1+1/(4r^2)\). The Bessel equation gives \(w''+q w=0\), and \(w^2+(w')^2/q\) is nondecreasing since \(q'<0\). Its limit is \(2/\pi\) by the real asymptotics of \(J_0\) and \(J_1=-J_0'\) (NIST DLMF 10.7.8, 10.6.3), giving the bound.

At zero the tested Bessel difference is \(1-a<49837/100000\). Hence
\[
 P(\sqrt3)-ap\le(1-a)/3+(2/3)(49837/100000).
\]
Combining with the diamond inequality gives the stated rational lower bound. By the planar duality, finite simple unit-distance graphs with strictly larger minimum monochromatic edge fraction than \(1/11\) exist; no specific such graph is supplied here.

To replay the finite rational comparison: `node drafts/probabilistic-hadwiger-nelson/verify-three-color-bound.cjs`. This is not a Lean formalization.

### A stronger bound from a four-diamond chain

A 13-point configuration consisting of four rotated diamonds with a common tip gives
\[
 \epsilon_3\ge \frac{14393}{150000}=0.09595333\ldots.
\]
Start with the origin and the three nonzero vertices of the unit diamond, and rotate the three nonzero vertices through the successive angles \(0,\theta,2\theta,3\theta\), where \(\cos\theta=5/6\) and \(\sin\theta=\sqrt{11}/6\). The checker gives the exact coordinates in the basis \((a\sqrt3+b\sqrt{11},c+d\sqrt{33})/432\), and a signed weight for each of the 78 unordered pairs. It checks that the weighted sum of same-color indicators is at least 139883 on each of the 265721 partitions into at most three colors. Color names are irrelevant, so canonical partitions suffice.

Let \(w_d\) denote the sum of signed weights of pairs at distance \(d\); the checker derives all distance classes in the basis \(\{1,\sqrt{33}\}\). In particular, \(w_1=897607\). For \(p=P(1)\) we have
\[
 897607p+\sum_{d\ne1} w_dP(d)\ge139883.
\]
Define \(D(r)=-102393J_0(r)+\sum_{d\ne1} w_dJ_0(dr)\). Then \(D(0)=43789\), and \(D(r)\le44000\) for all \(r\ge0\). For the tail \(r\ge60\), the checker bounds the sum of the absolute coefficients divided by the square roots of their argument multipliers by 426000, which gives \(426000\sqrt{2/(60\pi)}<44000\). On \([0,60]\), it uses order-256/255 alternating rational series and a certified 510000-Lipschitz bound for the substituted expression, with adaptive intervals on a \(1/65536\) grid. The largest argument magnitude divided by two is at most 80, so the alternating tails decrease at these orders. The substitution \(5744562646538/10^{12}\) for \(\sqrt {33}\) changes the weighted sum by less than \(0.01\): the squared distances have error at most \(60000/(432^2\cdot10^{12})\), their minimum exceeds \(0.015\), the sum of absolute coefficients is below 500000, and \(\lvert J_0'\rvert\le1\). The checker bounds the substituted expression above by \(43999.99\).

Since the radial spectral measure has mass at least \(1/3\) at zero, \(\int D\,d\nu\le(43789+2\cdot44000)/3\). Combining with the weighted pair inequality gives \(139883\le10^6 p+(43789+2\cdot44000)/3\), as claimed.

Replay with `node drafts/probabilistic-hadwiger-nelson/verify-spindle-needle-bound.cjs`. This is a bound for three colors, not an obstruction to six.

## A four-color bound from a robust \(X_{26}\) certificate

The same needle objective for four colors satisfies
\[
 \epsilon_4\ \ge\ \frac{21005781132}{24349133166209}
       =0.000862691126974\ldots.
\]
For comparison, the table in Gwyn–Stavrianos, Section 2.6, gives \(1/2722\), while the 2198-edge 5-chromatic graph of [Heule–Przybocki, Theorem 1.1](https://arxiv.org/abs/2611.28518) directly gives \(1/2198\).

This uses the \(X_{26}\) extension of the configurations introduced by [Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki](https://arxiv.org/abs/2207.14179) and the externally verified [rational certificate and its format](https://github.com/decalion89/chromatic-number-of-the-plane/blob/cb660f322dce47a773f347d39818ffc46e6ca72c/data/forbidden_distances/m1/README.md). The reused part is the bound
\[
 \psi_0 J_0(t)-\sum_i\lambda_i-\sum_{ij}u_{ij}J_0(r_{ij}t)\ge1
\]
and the fact that all indicated subset relations are congruences. Neither is asserted to be newly verified here. The new part is an extension of the certificate's finite-pattern inequality from independent sets to all subsets:
\[
 Q(S)+\sum_{\text{unit }e\subseteq S} C_e \ge 0,\qquad
 \sum_e C_e=23845674775273/2^{40}.
\]
Here \(Q(S)=\psi_T+\sum_{i\in S}\lambda_i+\sum_{ij\subseteq S}u_{ij}+
 \sum_{(I,J,w)}w(\mathbf1_{I\subseteq S}-\mathbf1_{J\subseteq S})\), with the unit pairs omitted from the \(u\)-sum as in the source. The checker reconstructs the 60 unit pairs over \(\mathbb Q(\sqrt3,\sqrt{11})\) and evaluates the extended inequality on all \(2^{26}\) subsets via subset zeta transforms, partitioning the masks into 32 slices by their highest five bits. All data are scaled by \(2^{40}\); each partial integer sum is bounded by the sum of absolute input coefficients, less than \(2^{53}\). Thus each integer operation of the binary64 transform is exact. For a unit pair \(e\), initialize \(C_e\) to the largest deficit among sets whose sole unit pair is \(e\). A final ordered pass increases one included penalty whenever its inequality is violated; there is one such increase. Earlier inequalities remain valid because no penalty is decreased.

For one color of a periodic coloring, write \(\delta\) for its area fraction and \(f(r)\) for its same-color correlation. The expected values of all terms from congruent subsets cancel when the configuration is rotated and translated uniformly. The extended inequality therefore gives
\[
 \psi_T+\delta\sum_i\lambda_i+\sum_{ij}u_{ij}f(r_{ij})\ge
                  -f(1)\sum_e C_e.
\]
Integrating the source's Bessel inequality against this color's radial spectral measure of mass \(\delta\) bounds the middle two terms on the left by \(\psi_0 f(1)-\delta\). Thus
\[
 \delta\le\psi_T+(\psi_0+\sum_e C_e)f(1).
\]
Sum over the four colors and use \(\sum\delta=1\). The source certificate gives \(1-4\psi_T=21005781132/2^{40}\) and \(\psi_0=503458390936/2^{40}\), producing the displayed fraction.

Download the [pinned input JSON](https://raw.githubusercontent.com/decalion89/chromatic-number-of-the-plane/cb660f322dce47a773f347d39818ffc46e6ca72c/data/forbidden_distances/m1/certificates/m1_x26.json), and run `node drafts/probabilistic-hadwiger-nelson/verify-four-color-bound.cjs <certificate.json>`. The checker validates the pinned input blob; the external Bessel and congruence checks remain upstream.
## Local color consistency versus global moment positivity

[The three-point obstruction](three-point-obstruction.md) gives explicit consistent local laws on all sets of at most four planar points, with zero unit-distance agreement and a globally positive-semidefinite labeled two-point kernel for every \(k\ge5\). These same three-point marginals do not admit global positive-semidefinite extensions at moment degree four for five colors or degree six for six colors. The results are about the specified family, not global proper colorings.

### A separate directional six-colouring

See [Six colours for the second reflected heptagon module](heptagon-m2-six.md)
for a constructive ordinary six-colouring for the 105 antipodal unit-direction
pairs of Fang's module M2. An integer-only checker verifies the wave-profile
constraints. This excludes all seven-chromatic witnesses within that module
and does not colour the full unit-distance graph of the plane.
