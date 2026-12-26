# Low-energy holonomy fluctuations of the Wilson covariant Laplacian

Research draft for mathematical review. The proof is on paper. The operator below acts on site fields in a sampled gauge background. Its spectral edge is distinct from the gap of the physical transfer operator.

## Question and result

The random-operator question is whether one can obtain a sharp Lifshitz tail, including its coefficient, for a non-Abelian connection rather than just a double-logarithmic exponent. The four-dimensional model has a direct physics motivation. Greensite, Kovalenko, Olejník, Polikarpov, Syritsyn and Zakharov, [Phys. Rev. D 74, 094507 (2006)](https://arxiv.org/abs/hep-lat/0606008), Section III, study the low eigenvalue count of the adjoint covariant Laplacian on four-dimensional Wilson SU(2) configurations. Their Eqs. (3.1)–(3.8) discuss a power law relative to a fitted edge. We determine the leading logarithmic asymptotics at the true bottom at fixed lattice coupling. This concerns the full counting function. It makes no assertion about spectral type, the mobility edge, or extrapolation of a fit outside the observed range. For an earlier magnetic Lifshitz tail in a two-dimensional scalar random-flux model see S. Nakamura, [Ann. Henri Poincaré 1 (2000), 823–835](https://doi.org/10.1007/PL00001016). The mechanism here counts the entropy of a nearly parallel section modulo its freedom at each vertex.

Sample the SU(2) links of a periodic four-dimensional grid from product normalized Haar tilted by
\(\exp(\beta \sum_p \mathrm{Re}\,\mathrm{Tr}(U_p)/2)\), with one plaquette per unordered pair of directions at each site. Consider the following orthogonal connections \(O\) on a side \(L\) torus in dimension \(d\).

* For \(d=4\), use all links, either in the three-dimensional real adjoint representation on imaginary quaternions, or acting by left multiplication on real quaternions.
* For \(d=3\), restrict either construction to a spatial slice. Also allow \(O_e q=A_e q B_e^{-1}\) on quaternions, with \(A,B\) the spatial links of two distinct slices. This is the coupling of temporal links conditional on the spatial field for consecutive slices.

We take L at least six. For the adjoint convention, Eqs. (2.2)–(2.4) in the cited study use the negative of the covariant lattice Laplacian with neighbor coefficient one. Its real transport entries are half the trace of the product of Pauli matrix a, U, Pauli matrix b and the adjoint of U, in that order. Expanding Q gives this normalization, since each site has 2d incident edges. Our identification uses traceless Hermitian matrices with the half-trace inner product directly.

In each case one may first take straight products along the edges of a grid of spacing \(n\), with underlying side \(nL\). Write \(m=2\) in the adjoint case and \(m=3\) otherwise. The unit sphere of the real fiber is \(S^m\). Put \(V=L^d\). Let \(H\) have quadratic form
\[
 Q(f)=\sum_{x,i}|f_x-O_{x,i} f_{x+e_i}|^2,
 \qquad N_L(E)=V^{-1}\mathbb E\,\#\{\lambda(H)\le E\}.
\]
All eigenvalues include real multiplicity. Write \(v_d\) for the volume of the Euclidean ball with first Dirichlet eigenvalue one, i.e. \(v_d=|B_1|\lambda_1(B_1)^{d/2}\) for the ordinary negative Laplacian.

**Theorem.** As \(E\downarrow0\), \(L\sqrt E\to\infty\), uniformly over positive integers \(n\) and \(0\le\beta\le B<\infty\),
\[
 \frac{\log N_L(E)}{E^{-d/2}|\log E|}\longrightarrow
 -A,\qquad A=\tfrac12 m(d-1)v_d .
\]
In particular the four-dimensional adjoint coefficient is \(3v_4\). The bottom eigenvalue satisfies, in probability as \(L\to\infty\),
\[
 \lambda_{\min}(H)\left(\frac{\log V}{\log\log V}\right)^{2/d}
 \longrightarrow (2A/d)^{2/d}.
\]
This quantifies why a mean positive plaquette obstruction cannot give a volume-independent hard floor even for the linear operator.

## Conditional cap probabilities

For each coarse edge choose a single constituent fine link (from layer A in the two-layer case). Conditional on all other fine links, its density relative to Haar lies between \(\exp(-12B)\) and \(\exp(12B)\) since it belongs to six plaquettes. The chosen fine link occurs in no other coarse edge. Thus for any fixed unit vectors \(u,v\) and \(0<r<1\),
\[
 c_B r^m \le \Pr(|u-O_e v|\le r\mid O_{e'},\,e'\ne e)\le C_B r^m.
\]
Indeed Haar acts transitively, pushing a unit vector to surface probability, and fixed factors preserve that probability. The same estimate holds on conditioning on fewer edges. Successive conditioning gives product bounds for fixed edge tests, including when their targets are fixed by a previously revealed forest. For each test integrate its selected fine link first, treating the earlier tests as functions of the remaining fine links. Iterating the resulting inequalities proves the product claim by Fubini. Dependence of Wilson links incurs only a cost exponential in the number of edges, uniformly in the blocking scale.

## Lower estimate on the count

Fix \(0<\eta<1/4\). Use lattice sites in a Euclidean ball of radius
\((1+\eta)\lambda_1(B_1)^{1/2} E^{-1/2}\) centered at a lattice site. Their number is \(s=((1+\eta)^d v_d+o(1))E^{-d/2}\). There is a nonnegative real unit vector \(g\) supported there with free Dirichlet energy at most \((1-c_\eta)E\). To see this, sample a smooth compactly supported near-minimizer on the unit ball after dilation and use Riemann sums for the norm and first differences. The ball is connected by coordinate steps toward its center. Reveal a spanning tree and transport a unit vector from the root so the resulting unit field \(u\) is parallel on that tree. Require \(|u_x-O_e u_y|\le a_\eta\sqrt E\) on every other internal edge. There are at most \((d-1)s+1\) such edges. Since
\[
 |g_x u_x-O_e g_y u_y|^2=(g_x-g_y)^2+g_xg_y|u_x-O_e u_y|^2,
\]
and \(\sum_{xy} g_xg_y\le d\), the field \(g u\) has energy at most \(E\) when \(d a_\eta^2<c_\eta\). This event has conditional probability at least
\((c_B a_\eta^m E^{m/2})^{(d-1)s+1}\) even given all other coarse edges outside the ball. Pack at least \(c_{d,\eta}V E^{d/2}\) such balls with pairwise periodic graph distance at least two between supports, using cubes with a vacant margin on every face. Successful trials span a subspace with Rayleigh quotients at most \(E\). Min-max and expectation, then \(\eta\downarrow0\), give the lower logarithmic bound.

## Localization to a Dirichlet cube

Fix \(R>2\). Translate a real cutoff supported on a cube of side \(k=\lceil R/\sqrt E\rceil\), normalized so its translates \(\chi_z\) satisfy \(\sum_z\chi_z(x)^2=1\). A product of discrete Dirichlet sine functions extended by zero, normalized in counting norm, gives \(\sum_z|\chi_z(x)-\chi_z(y)|^2\le \pi^2/(k+1)^2\) on each edge. Expanding squares bounds
\[
 \sum_z Q(\chi_z f)\le Q(f)+C_d k^{-2}\|f\|^2.
\]
Let \(E'=(1+2 C_d/R^2)E\). The dimension of the spectral subspace through \(E\) is at most the sum of the dimensions through \(E'\) for all the local Dirichlet restrictions. Otherwise a nonzero vector in that subspace would have every localized component orthogonal to the corresponding local low space, contradicting the last estimate. Thus \(N_L(E)\) is at most \((m+1)k^d\) times the maximal probability that such a cube has a unit field of energy at most \(E'\). For fixed \(R\), eventually \(k+2\le L\), so the enlarged cubes embed without wrapping for sufficiently small \(E\) along the specified limit.

## A large set with small boundary

Put \(M=k^d\), \(g=|f|\) extended by zero, and fix \(0<\delta<1/4\). The free energy of \(g\) is at most \(E'\) by the reverse triangle inequality. Coarea on edges gives a level \(t\) between \(\delta/\sqrt M\) and \(2\delta/\sqrt M\) such that \(S=\{g>t\}\) satisfies
\[
 |\partial_e S| \le C_d M\sqrt{E'}/\delta .
\]
Indeed the integral of the crossing count is bounded by the sum of absolute differences, at most \((2dM E')^{1/2}\). The truncation \(b=(g-t)_+\) has norm at least \(1-2\delta\) and energy at most \(E'\).

For clarity, interpolate \(b\) multilinearly on unit cubes in \(\mathbb R^d\) to obtain \(w\). The integral of each squared derivative is at most the corresponding sum of squared edge differences by convexity in the other coordinates and counting the \(2^{d-1}\) cubes sharing each edge. The \(L^2\) distance from the piecewise constant lower-corner extension is at most \(C_d\sqrt{E'}\) by telescoping along cube edges and bounded overlap. At most \(|S|+C_d|\partial_e S|\) cubes touch \(S\), since every additional cube contains a crossing edge. Applying the continuum Faber–Krahn inequality in its support-volume form to \(w\) gives
\[
 |S|\ge v_d(1-2\delta-C_d\sqrt{E'})^d(E')^{-d/2}-C_d|\partial_e S|.
\]
In particular the boundary term is \(o(E^{-d/2})\) with the other parameters fixed. This interpolation avoids a shape-dependent loss in the leading constant.

## Entropy of the section

On \(S\) put \(u_x=f_x/g_x\). The preceding square identity gives
\(\sum_{xy\subset S}|u_x-O_e u_y|^2\le M E'/\delta^2\).
Fix \(0<\epsilon<1/2\) and put \(r=E^{1/2-\epsilon}\). At most \(M E'/(\delta^2 r^2)=o(E^{-d/2})\) internal edges have error exceeding \(r\). Round each unit vector to an \(r\)-net of \(S^m\) of size at most \(C_m r^{-m}\), obtained by packing disjoint half-radius caps. Remaining edges have error at most \(3r\) after rounding. Enumerating the set and the exceptional edges costs at most \(2^{(1+d)M}\). For a specified set of size \(s\) and exceptional edges the union bound over rounded vectors costs at most
\[
 (C_m r^{-m})^s (C'_B r^m)^{ds-|\partial_e S|/2-o(E^{-d/2})}.
\]
Here \(ds-|\partial_e S|/2\) counts the internal edges exactly. The estimate uses cap probabilities for deterministic vectors after rounding. All volume-exponential costs have logarithm \(O_{R,B,\delta}(E^{-d/2})\), negligible after dividing by \(E^{-d/2}|\log E|\). For sufficiently small \(E\) we have \(3r<1\) and \(C_m(C'_B)^d r^{m(d-1)}<1\) uniformly, justifying use of the lower bound on \(s\) in this upper estimate. The resulting upper limit for the log count ratio is at most
\[
 -m(1/2-\epsilon)(d-1)v_d(1-2\delta)^d(1+2 C_d/R^2)^{-d/2}.
\]
Let \(\epsilon,\delta\downarrow0\) and \(R\to\infty\). This proves the first assertion.

Finally set \(E=a(\log\log V/\log V)^{2/d}\). The expected count is \(V^{1-2A/(d a^{d/2})+o(1)}\), so below the stated threshold Markov's inequality suffices. Above it choose \(\eta\) so the exponent stays positive with \(A\) replaced by \(A(1+\eta)^d\). The conditional lower bound in the packing argument implies that the chance all trials fail is at most \((1-p)^J\), where \(p\) is the displayed single-ball lower bound and \(J\) the packing size. Then \(Jp\to\infty\), finishing the proof.

## Sharp support estimate by two-point rearrangement

Here is an alternative to invoking the continuum Faber–Krahn theorem as a black box. It uses the polarization principle (compare [Van Schaftingen](https://arxiv.org/abs/0902.0637)), with an approximate moment minimizer. No regularity theorem for level surfaces is needed.

Suppose \(w\ge0\) is a compactly supported Lipschitz function on \(\mathbb R^d\), of squared norm \(M>0\), with \(|\{w>0\}|\le |B_r|\) for \(r>0\). Put
\[
 D_t(w)=\int_{|h|\le t}\int |w(x+h)-w(x)|^2\,dx\,dh,\qquad
 b_t=\int_{|h|\le t}h_1^2\,dh.
\]
Assume \(D_t(w)\le b_t Q\) for all \(t>0\). Then \(\lambda_1(B_1) M\le r^2 Q\).

For the multilinear interpolant above this increment estimate follows by integrating its piecewise directional derivative along a segment, applying Jensen and using \(\int_{B_t}h_i h_j\,dh=b_t\delta_{ij}\). Alternatively, start with the lower-corner step function and average over a unit cube of translations to obtain the interpolant up to translation. For each coordinate its increment in counting-integrated \(L^2\) has norm at most the step size in absolute value times the norm of the unit forward difference of the step function. This follows by telescoping the endpoints of the moving unit integral and Jensen. Average the squared norm of the full increment over independent coordinate signs. The two-shift identity
\[
 \tfrac12(\|\Delta_{a+b}f\|_2^2+\|\Delta_{a-b}f\|_2^2)
 =\|\Delta_a f\|_2^2+\|\Delta_b f\|_2^2-\tfrac12\|\Delta_a\Delta_b f\|_2^2
\]
for translations \(\Delta_a=T_a-I\) bounds it by the sum of the squared coordinate bounds. Integrate over \(B_t\).

Fix a large ball \(B_P\) containing the support and a positive Lipschitz bound \(K\). Among functions satisfying these same support, Lipschitz, mass, positivity-set volume and increment bounds, nearly minimize \(\int |x|^2 w(x)\,dx\). This infimum is finite and nonnegative. For any affine bisector reflection \(\sigma\) whose plane misses the origin, replace the two values in each reflected pair by their maximum on the side of the origin and minimum on the other. This preserves nonnegativity, the mass and positivity-set volume. It preserves the support bound since the near member has smaller radius. Maximum and minimum preserve the Lipschitz bound on each half, and the definitions agree on the plane, so splitting a segment there proves the global bound. The increment energies cannot increase. In the double integral with kernel \(1_{|x-y|\le t}\), pair each point with its reflection. For \(x,y\) on the near side, the two same-side weights agree and dominate the two opposite-side weights. Matching the larger values together minimizes the same-side squared differences, with the sum of all four differences unchanged. This proves admissibility after every such operation.

For any \(\epsilon,\delta>0\), with \(r+\epsilon<P\), sufficiently near minimizers \(v\) satisfy \(v(y)\le\delta\) whenever \(|y|\ge r+\epsilon\). Otherwise a point \(x\in B_{r+\epsilon/2}\) has \(v(x)=0\) by the volume bound. Reflect \(x\) to \(y\) across their bisector. On the ball about \(x\) of radius \(\rho=\min(\epsilon/8,\delta/(4K))\) the reflected value exceeds the near one by at least \(\delta/2\) and the difference of squared radii is at least \(\epsilon^2/16\). The moment drops by at least \(|B_\rho|\delta\epsilon^2/32\), contradicting a smaller error in the infimum. This gives the required near minimizer without a compactness theorem.

Truncate to \((v-\delta)_+\). The norm loss is at most \(\delta |B_P|^{1/2}\) and the increment bounds persist. Smooth by convolution with a nonnegative smooth probability kernel of radius less than \(\epsilon\). Jensen preserves the increment bounds. The smoothed function \(g\) is supported strictly inside \(B_{r+2\epsilon}\) and can approximate the truncation arbitrarily well in norm by the Lipschitz bound. For smooth compactly supported \(g\), scaling \(h=t z\) and dominated convergence give \(\lim_{t\downarrow0}D_t(g)/b_t=\int|\nabla g|^2\). Apply the defining ball Rayleigh infimum after rescaling, and let the approximation error, \(\delta\) and \(\epsilon\) decrease to zero. This proves the sharp estimate. Positivity of the unit-ball infimum follows, for instance, by translating a test function by two units along the first axis. The supports are disjoint and the squared increment is at most four times the Dirichlet energy, giving a lower bound of \(1/2\).
