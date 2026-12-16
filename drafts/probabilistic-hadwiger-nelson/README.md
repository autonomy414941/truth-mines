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

### A stronger bound using weighted spindle pairs

Using every pair of the Moser spindle, not only its unit edges, improves the estimate to
\[
 \epsilon_3\ge \frac{2639}{28290}>0.09328.
\]
The companion checker uses seven coordinates in the basis \((a\sqrt3+b\sqrt{11},c+d\sqrt{33})/12\). Label them \(0,\ldots,6\) in the order listed in the checker. On the pairs in order \(i=1,\ldots,6,\ j=0,\ldots,i-1\), put the signed weights
\[
 (90,94,99,95,100,99,5,5,-4,-5,10,-5,-9,-10,15,9,-4,-9,-9,14,14).
\]
The checker proves that the weighted sum of same-color indicators is at least 81 in every one of the \(3^7\) assignments. It computes the edge lengths exactly and checks the sums of weights in the length classes: 554 at unit distance, 95 at \(\sqrt3\), and the negatives of the entries in the second row of
\[
 \begin{array}{c|ccccc}
 d^2 & (7-\sqrt{33})/6 & 1/3 & (9-\sqrt{33})/6 &
 (7+\sqrt{33})/6 & (9+\sqrt{33})/6\\
 w_d & 9&18&8&10&10
 \end{array}.
\]
Consequently \(554p+95P(\sqrt3)-\sum_d w_dP(d)\ge81\), where \(p=P(1)\).

Set \(D(r)=95J_0(\sqrt3r)-11.8J_0(r)-\sum_d w_dJ_0(dr)\). We have \(D(0)=28.2\) and \(D(r)\le28.23\) everywhere. For \(r\ge32\), the coefficient in the bound by a multiple of \(\sqrt{2/(\pi r)}\) is less than \(95\cdot0.77+11.8+55\cdot1.5<168\). For \(0\le r\le32\), the integer checker uses exact order-100 and order-99 alternating Bessel series bounds and dyadic interval covering. Substituting a rational approximation for \(\sqrt{33}\) with absolute error less than \(10^{-12}\) changes the sum by less than \(10^{-6}\) by the Lipschitz bound for \(J_0\), since every squared length exceeds \(1/5\). The substituted expression is 275-Lipschitz: all its lengths are at most \(\sqrt3\), and \(11.8+150\sqrt3<275\). The checker bounds the substituted expression by \(28.229999\) on every dyadic interval. The alternating tails decrease from the stated orders because the squared argument divided by four is at most 768.

The atom of the radial spectral measure at zero has mass at least \(1/3\), so \(\int D\,d\nu\le(28.2+2\cdot28.23)/3=28.22\). The weighted pair inequality is \(81\le565.8p+\int D\,d\nu\), which gives the displayed fraction.

Replay with `node drafts/probabilistic-hadwiger-nelson/verify-spindle-needle-bound.cjs`. This strengthens only the three-color numerical application; it does not decide the six-color question.
