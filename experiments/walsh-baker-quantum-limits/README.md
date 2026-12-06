# Quantum limits of the closed Walsh baker in each eigenphase

For the untwisted Walsh quantization of the \(D\)-baker, \(D\ge2\), we characterize all symbolic semiclassical measures of individual exact eigenvectors. The answer is the same in every prescribed sequence of eigenphases. Membership is equivalent to feasibility of an explicit hierarchy of finite positive-semidefinite matrix problems. At fixed cylinder length the hierarchy has an a priori error bound. In the binary model the exact range of the probability that two digits a fixed positive distance apart agree is
\[
\left[\frac12-\frac1\pi,\frac12+\frac1\pi\right].
\]
Both endpoints occur in each sequence of eigenphases. Already at two digits, no finite semidefinite lift over the real algebraic numbers describes the exact marginal set. The half-entropy theorem and explicit exceptional eigenstates for this model are due to Anantharaman and Nonnenmacher. [Original paper](https://arxiv.org/abs/math-ph/0512052)

## Reusable core & next barrier

A pure eigenstate of the finite twisted shift determines a stationary, Fourier-invariant quantum chain in the limit. The converse is the main step. Pack the eigendecomposition of one long marginal into a vector, mark a vanishing fraction of sites to distinguish every translate even after a local observation, and project onto the desired character. This realizes the entire quantum marginal, including its off-diagonal entries. It turns a sharp cylinder bound into an infinite-chain energy-density problem. The binary two-digit bound uses the solvable hopping chain. A quantitative description of joint constraints for several different lags remains open here. For Laplace eigenfunctions on general negatively curved manifolds, neither the exact twisted shift nor the phase projection used below is available. QUE for those manifolds remains open.

## The model and the criterion

Set \(\mathcal H_k=(\mathbb C^D)^{\otimes k}\), let \(V_{ab}=D^{-1/2}\exp(2\pi iab/D)\) for \(0\le a,b<D\), and define
\[
 U_k(v_1\otimes\cdots\otimes v_k)
       =v_2\otimes\cdots\otimes v_k\otimes Vv_1 .
\]
Then \(U_k^k=V^{\otimes k}\), \(U_k^{mk}=I\), where \(m=2\) for \(D=2\) and \(m=4\) for \(D>2\). We use the chronological order of the full two-sided shift \(\Sigma_D=\{0,\dots,D-1\}^{\mathbb Z}\). For a word \(a\) of length \(r\), \(P_a=|a\rangle\langle a|\) in the computational basis. A stationary process \(\mu\) has \(r\)-digit marginal \(\mu_r(a)\).

At resolution \(\ell\), assign to each cylinder specifying times \(-k+\ell,\ldots,\ell-1\) the squared overlap of the unit state with
\[
 e_{a_0}\otimes\cdots\otimes e_{a_{\ell-1}}
 \otimes Ve_{a_{-k+\ell}}\otimes\cdots\otimes Ve_{a_{-1}}.
\]
These vectors form an orthonormal basis. A symbolic Walsh-Husimi limit is a weak limit of laws with these cylinder masses as \(\ell,k-\ell\to\infty\). The choice of how to distribute mass inside each cylinder has no effect on the limit, since each fixed cylinder is eventually a union of partition elements.

A **stationary Fourier-invariant chain** here means matrices \(\rho_r\) for all \(r\ge1\) satisfying
\[
 \rho_r\succeq0,\quad \operatorname{Tr}\rho_r=1,\quad
 [\rho_r,V^{\otimes r}]=0,\qquad
 \operatorname{Tr}_{1}\rho_{r+1}=\operatorname{Tr}_{r+1}\rho_{r+1}=\rho_r .
 \tag{1}
\]
Partial traces identify the remaining sites in increasing order. These conditions define the state on every interval and hence on the local observables of the infinite chain. Fourier invariance in (1) acts simultaneously on all sites.

**Theorem 1 (realization and classification).** For a law \(\mu\) on \(\Sigma_D\) the following are equivalent.

1. \(\mu\) is a symbolic Walsh-Husimi limit along a sequence of pure \(U_k\)-eigenstates, \(k\to\infty\).
2. \(\mu\) is stationary and \(\mu_r(a)=(\rho_r)_{aa}\) for a chain (1).
3. \(\mu\) is stationary and for every \(R\) there exists a trace-one \(X_R\succeq0\) with diagonal \(\mu_R\), commuting with \(V^{\otimes R}\), with equal left and right \((R-1)\)-site marginals.

Moreover, for **each** chain in (1), for any choice \(\lambda_k^{mk}=1\), there exist unit vectors \(\Phi_k\) at every sufficiently large \(k\) with \(U_k\Phi_k=\lambda_k\Phi_k\), whose first \(r\)-site density matrices converge in trace norm to \(\rho_r\), simultaneously for all fixed \(r\). Thus every sequence of such sectors has exactly the same quantum limits. On the torus, the corresponding set of limits is the image of these laws under the usual continuous two-sided base-\(D\) coding (duplicate endpoint expansions may have the same image).

**Necessity and cylinder identification.** In an eigenvector, the expectations of a local observable on consecutive sites agree with its one-site translate as long as both intervals lie in the chain: conjugating by \(U_k\) moves an interior observable left without twisting it. The first \(r\)-site density matrix commutes with \(V^{\otimes r}\) by the \(k\)-th power identity. Successive compact extractions along any sequence give (1). For a Walsh rectangle specifying \(s\) past digits followed by \(r\) future digits, the projector on \(\mathcal H_k\) is
\[
 U_k^s(P_{a_{-s}\cdots a_{r-1}}\otimes I)U_k^{-s}.
\]
Indeed the first \(s\) digit projectors go to the suffix in chronological order conjugated by \(V\), and the next \(r\) go to the untwisted prefix. This is precisely the sum of the finer orthogonal Walsh coherent-state projectors at position resolution \(\ell\ge r,\ k-\ell\ge s\). It has the same expectation as the computational prefix in an eigenvector. Along \(\ell,k-\ell\to\infty\), convergence on all such clopen cylinders is equivalent to weak convergence on \(\Sigma_D\). This proves the first implication, including stationarity. Compactness of the symbolic law space also gives the stated pushforward assertion.

Taking \(X_R=\rho_R\) gives condition 3. Conversely the prefix reductions of \(X_R\) have equal end marginals at every smaller length: trace further sites out of the end-marginal equality. These reductions have the required diagonal by classical consistency. Compact diagonal extraction as \(R\to\infty\) gives all of (1) without assuming the \(X_R\)'s were chosen compatibly.

## Exact realization in a prescribed spectral sector

Fix a chain (1), a maximum observation length \(s\), and a block length \(L\ge s\). We first let \(k\to\infty\) with these fixed.

**Separating translates.** On a circle of \(k\) sites there is, for all sufficiently large \(k\), a partial two-coloring with at most \(2k^{3/4}\) colored sites such that for each nonzero displacement \(j\) there are more than \(s\) sites whose color and whose \(j\)-translate's color are opposite. To see this, independently color each site with probability \(\delta=k^{-1/4}\), choosing the two colors equally. The edges \(i\mapsto i+j\) contain a matching of size at least \(k/3\), by taking alternate edges on each cyclic orbit of length at least two. Opposite colors on these disjoint pairs are independent events of probability \(\delta^2/2\). If \(Y\) counts them, then
\[
 \Pr(Y\le s)\le 2^s\,\mathbb E[2^{-Y}]
 \le 2^s\exp(-k\delta^2/12).
\]
The union bound over \(j\ne0\) gives failure probability \(o(1)\); Markov's inequality gives probability at most \(1/2\) of using more than \(2k^{3/4}\) colored sites. Fix a successful coloring. Put orthogonal unit \(V\)-eigenvectors at the colored sites, one for each color. The nonzero vectors \(e_0\pm Ve_0\) have eigenvalues \(\pm1\) since \(V^2e_0=e_0\).

**Blocks and central character.** Reserve \(m-1\) further uncolored sites. Partition the chain linearly into consecutive \(L\)-blocks and a remainder of length \(<L\). In any block meeting a colored or reserved site, and throughout the remainder, use single-site \(V\)-eigenvectors. Leave the reserved choices open. This part occupies at most \(L(2k^{3/4}+m)\) sites. There are \(b\to\infty\) other blocks. Diagonalize \(\rho_L\) and \(V^{\otimes L}\) simultaneously, writing \(\rho_L=\sum_\alpha p_\alpha|\xi_\alpha\rangle\langle\xi_\alpha|\). Place one \(\xi_\alpha\) on each of the \(b\) blocks, rounding their counts to integers summing to \(b\) with \(|b_\alpha-bp_\alpha|\le1\). The empirical block density then differs from \(\rho_L\) in trace norm by at most \(D^L/b\).

The whole tensor product \(\psi\) can be given any prescribed eigenvalue \(\eta=\lambda_k^k\) under \(V^{\otimes k}\). All the chosen factors already have \(m\)-th root eigenvalues. Besides \(1\), \(V\) has a primitive \(m\)-th root \(\tau\) in its spectrum. For \(D>2\), \(V^2e_j=e_{-j\bmod D}\) has a nonzero odd subspace on which \(V^2=-I\), so \(i\) or \(-i\) occurs. For \(D=2\) use \(-1\). Using \(\tau\) on \(0,\ldots,m-1\) of the reserved sites and \(1\) on the rest realizes the requisite correction.

**Phase projection.** For \(i\ne j\) in \(\{0,\ldots,k-1\}\) and any operator \(A\) supported on at most \(s\) sites,
\[
 \langle U_k^i\psi,A U_k^j\psi\rangle=0 .
 \tag{2}
\]
Each \(U_k^i\) permutes tensor factors and applies a one-site \(V\) at each wrapped position. The two translates have more than \(s\) common colored locations with opposite labels. At one outside the support of \(A\), both vectors factor with orthogonal one-site vectors. Any seam twist multiplies each such eigenvector only by a phase. This argument also gives orthogonality for \(A=I\). Consequently
\[
 \Phi_k=k^{-1/2}\sum_{i=0}^{k-1}\lambda_k^{-i}U_k^i\psi
\]
is normalized, is an exact eigenvector with eigenvalue \(\lambda_k\) (use \(U_k^k\psi=\lambda_k^k\psi\)), and has the same local expectations as the uniform mixture of these translates.

For a prefix of length \(r\le s\), the \(k\) terms of the mixture sample the \(k\) circular windows. All \(b(L-r+1)\) windows lying within a good block are untwisted in this computation. For each fixed interior offset, their average reduced density is within \(D^L/b\) of \(\rho_r\) by (1) and trace-norm contractivity of partial trace. Other windows contribute trace distance at most 2 each, including those crossing the seam. Thus the prefix trace-norm error is at most
\[
 D^L/b+2\big(1-b(L-r+1)/k\big).
 \tag{3}
\]
Its limit superior is at most \(2(r-1)/L\). Take stages \(s=j,L=j^2\); for all \(k\) past a stage-dependent threshold (3) is at most \(3/j\) for every \(r\le j\). Increasing the thresholds and using the last stage reached gives convergence for all lengths and every sufficiently large \(k\). The thresholds are independent of the prescribed phases. This proves Theorem 1.

## Finite marginal tests and energy densities

The limit set is compact and convex by (1) and Theorem 1. For a fixed \(r\), relax its \(r\)-digit marginals to the prefix diagonals of individual feasible \(X_R\) from condition 3, omitting the prescribed diagonal, for \(R\ge r\). These nested outer sets have total-variation Hausdorff error at most \((r-1)/R\). In fact, place independent copies of \(X_R\) on consecutive \(R\)-blocks of the infinite chain and average over the \(R\) choices of origin. The resulting chain satisfies (1). A proportion \((R-r+1)/R\) of windows have exactly the relaxed marginal, by the two end traces; the others have some probability law. The same coupling-by-mixture bound works for quantum marginals in half trace norm.

For an explicit dual calculation, let \(f\) be any real \(r\)-digit payoff, \(M=\max|f|\), and twirl its diagonal operator:
\[
 h=m^{-1}\sum_{j=0}^{m-1}(V^{\otimes r})^{-j}\operatorname{diag}(f)(V^{\otimes r})^j,\quad
 K_R=\sum_{i=1}^{R-r+1} h_{i,\ldots,i+r-1},\quad E_R=\lambda_{\max}(K_R).
\]
Writing \(b_f=\max_\mu\int f\,d\mu\) over quantum limits, we have
\[
 \frac{E_R-(r-1)M}{R}\ \le b_f\le\frac{E_R}{R-r+1}.
 \tag{4}
\]
The upper bound follows by evaluating \(K_R\) in (1). For the lower bound, twirl a top-eigenstate density of \(K_R\) under \(V^{\otimes R}\), repeat it in independent blocks, and average the origin. The internal terms sum to \(E_R\) and each crossing contributes at least \(-M\). The two bounds differ by at most \(2M(r-1)/R\). Negating \(f\) computes the infimum as well.

For example, a Bernoulli digit law \(p^{\mathbb Z}\) is realizable exactly when \(p\) is the diagonal of a one-site density commuting with \(V\): take its infinite tensor power for sufficiency. In the binary case the one-site value \(p(0)\) ranges from \((1-1/\sqrt2)/2\) to \((1+1/\sqrt2)/2\) by diagonalizing \((Z+X)/2\), where \(Z=\mathrm{diag}(1,-1)\) and \(X\) flips the digits. Pure Fourier-eigenvector product examples already occur in the original paper.

## The sharp binary pair interval

**Theorem 2.** For \(D=2\) and each fixed integer \(q\ge1\), the probability \(\mu\{a_0=a_q\}\) takes precisely the closed interval displayed above, in every prescribed sequence of eigenphases.

The sign correlation has payoff \((-1)^{a_0+a_q}\), with agreement probability one half of one plus the correlation. Its twirled interaction is \((Z_i Z_{i+q}+X_i X_{i+q})/2\). A single-site rotation through \(\pi/2\) about \(X\) changes \(Z\) to \(\pm Y\), where \(Y\) is the Pauli \(Y\)-matrix. The open sum in (4) is unitarily equivalent to \(q\) disjoint open hopping chains on the residue classes modulo \(q\). On each path, \((XX+YY)/2\) interchanges \(01\) and \(10\) with coefficient one, and annihilates \(00\) and \(11\).

On a path of length \(t\) sites, the sector with \(j\) ones identifies with the ordered wedge basis of \(\bigwedge^j\mathbb C^t\). The hopping operator is the sum of the one-particle path adjacency acting in the \(j\) slots. An adjacent move to an unoccupied site preserves the order and hence its sign, while a repeated site gives zero. The path adjacency has sine eigenvectors with entries \(\sin(\pi\ell x/(t+1))\) and distinct eigenvalues \(2\cos(\pi\ell/(t+1))\), \(1\le\ell\le t\). Wedges of these eigenvectors diagonalize the many-particle sum. Over all sectors the maximum is the sum of the positive eigenvalues; the minimum is its negative by spectral symmetry. Dividing by \(t\) and taking the Riemann-sum limit gives \(\int_0^{1/2}2\cos(\pi x)\,dx=2/\pi\). The \(q\) lengths sum to \(R\) and each tends to infinity for fixed \(q\). Equation (4), first for \(f\) and then for \(-f\), gives both correlation endpoints. Compactness and convexity give the endpoints and everything between them; Theorem 1 realizes each by pure eigenstates. The assertion is for each lag separately.

In particular the stationary symmetric binary Markov chain of stay probability \(5/6\) is excluded already by one pair of neighbors, since \(\pi>3\). It is mixing, non-atomic, has full support and uniform one-site law, and has metric entropy \(\log6-(5/6)\log5>(\log2)/2\) by \(6^6>2^3 5^5\). This separates the pair criterion from both the one-site test and the half-entropy and atomic-mass restrictions.

**Corollary (finite-description threshold).** The binary one-digit marginal set is an interval with algebraic endpoints. For every $r\ge2$ the binary $r$-digit marginal set is not semialgebraic over the field of real algebraic numbers. In particular it has no finite semidefinite lift over that field. At every finite level $R\ge2$ the relaxation of the two-digit agreement maximum is strictly too large and that of the minimum strictly too small.

Indeed the rational linear map summing the probabilities with the first two digits equal projects the exact $r$-digit set onto the interval in Theorem 2. By real quantifier elimination, projections of semialgebraic sets over the real algebraic numbers are semialgebraic over the same field. Any finite endpoint of such a subset of the line is algebraic, as one sees by partitioning at the real roots of its finitely many defining polynomials. Both agreement endpoints are transcendental by the transcendence of $\pi$. Finite Hermitian positive-semidefinite constraints are semialgebraic in real and imaginary parts by principal minors, and the Walsh Fourier matrix has algebraic entries. At every finite level the projection is compact and contains the exact agreement interval, giving the strict inequalities. The coefficient-field qualification matters: the single projected interval has a two-inequality description if its transcendental endpoints are supplied as coefficients. Blakaj and Wolf used spin-chain energies to establish nonsemialgebraicity over the reals for full two-body marginals of translation-invariant chains. The projection onto classical Walsh cylinder data here retains a transcendental extremum. [Blakaj and Wolf](https://arxiv.org/abs/2308.14585v2)

## Sources and verification

The [source notes](sources.md) identify the quantization conventions and the scope of earlier results. The [audit record](audit.md) describes the independent checks. Run both scripts with the system Python standard library.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~
