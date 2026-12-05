# Large deviations of Gaussian elimination with partial pivoting

Let \(G\) have independent standard normal entries over \(\mathbb R\), or independent standard circular Gaussian entries over \(\mathbb C\) with \(\mathbb E|G_{ij}|^2=1\). Write \(\rho(A)\) for the largest modulus among all entries of all active Schur complements, including the input, divided by the input maximum \(b(A)=\max_{ij}|A_{ij}|\). At each step partial pivoting selects the largest modulus in the pivot column. Ties have probability zero in the matrix models below. Put \(M=2^{n-1}\), and use natural logarithms.

**Theorem 1 (Gaussian deviations).** Over either field, for each fixed \(\delta>0\), uniformly for all sufficiently large \(n\) and \(n^{1/2+\delta}\le t\le M/2\),
\[
 -\log\mathbb P\{\rho(G)\ge t\}\asymp_\delta \log^2(t/\sqrt n).
\]
The same estimate holds for \(\|U\|_{\max}/b(G)\) using the final upper triangular factor. In particular a fixed polynomial excess above \(\sqrt n\) has probability \(\exp[-\Theta_\delta(\log^2 n)]\) when \(t=n^{1/2+\delta}\). Exponential growth \(t=e^{an}\), \(0<a<\log 2\), has probability \(\exp[-\Theta_a(n^2)]\).

**Theorem 2 (the Wilkinson endpoint).** Over either field, uniformly in \(0<\epsilon\le 1/2\), \(h=\log(1/\epsilon)\), and sufficiently large \(n\),
\[
 -\log\mathbb P\{\rho(G)\ge (1-\epsilon)M\}
 \asymp n^2+nh\min(h,n).
 \tag{1}
\]
The estimate also holds for the last pivot \(|u_{nn}|/b(G)\). All three scales \(n^2,\ nh^2,\ n^2h\) occur. For \(A=A_0+\sigma G\), \(\sigma>0\), (1) holds for both statistics uniformly over deterministic centers satisfying \(\|A_0\|_F\le K\sigma n\), for \(n\ge n_0(K)\), with comparison constants depending only on fixed \(K\).

For either field and each \(a>0\), our construction gives probability at least \(\exp[-C_a\log^2 t]\) for \(\|U\|_{\max}/b(G)\ge t\) throughout \(n^a\le t\le M/2\). The upper estimate uses Gaussian singular-value bounds over the reals and the [complex Wishart density](circular-gaussian.md) over the complex numbers.

Urschel proved an upper bound \(\sqrt n\exp(C_\gamma\sqrt{\log n})\) with failure probability \(n^{-\gamma}\) for each fixed \(\gamma\). Spielman and Yu proved a lower probability \(\exp[-710\log^2(t/\sqrt n)\log n]\) beginning at \(100\sqrt n\log n\) and ending at exponential growth with base below 2. Our construction removes the factor \(\log n\) in the exponent throughout the range of Theorem 1. Their lower estimate also covers a range closer to \(\sqrt n\) where our two sides do not match. The upper side here uses an explicit confidence parameter in Urschel's spectral recursion. Neither the typical limiting distribution nor the sharp multiplicative constant in the large-deviation rate is determined. [Urschel, Theorem 1.4 and §5](https://arxiv.org/html/2610.06785v1) · [Spielman and Yu, Theorem 2.2](https://arxiv.org/html/2610.08701v2) · [Huang and Tikhomirov](https://arxiv.org/abs/2206.01726)

The same estimates yield \(\mathbb E\rho(G)=n^{1/2+o(1)}\) in either field, and this exponent persists for \(L^q\) norms with \(1\le q=o(\log n)\). For Haar orthogonal or unitary inputs, the growth exponent converges to 1 with arbitrarily high polynomial confidence. The proof transfers bounds on the elimination row vectors through QR factorization. [Haar corollary](confidence.md#orthogonal-inputs)

Trefethen proved that the probability of the final Gaussian pivot exceeding a fixed power above the square-root scale decays faster than any inverse power of the dimension. The endpoint estimate addresses the probability of that pivot approaching the deterministic maximum after normalization. [Trefethen, definition (2) and Theorem 2](https://arxiv.org/html/2610.04761v1)

The endpoint probability complements the characterization of exact real maximizers by D. J. and N. J. Higham and the analysis of how perturbations change those maximizers by Edelman, Urschel and Zhu. Stepaniants gave a positive-volume perturbation box for a smoothed exponential-growth example to disprove a proposed uniform exponential tail. Equation (1) gives matching orders for the negative logarithm, with all constants uniform over the stated centers. All growth factors here refer to exact arithmetic. [Edelman, Urschel and Zhu](https://arxiv.org/abs/2406.00737v2) · [Stepaniants, September 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/129)

## Elimination coordinates and volume

Write \(\beta=1\) or \(2\) for the real dimension of a scalar. A disk of radius \(r\) includes the real interval of that radius in the real case. Constants denoted by \(C,c>0\) may change at each occurrence and can be chosen for both fields. The active rows at stage \(j\) are linear functionals on each original column, with coefficient vectors determined by columns \(1,\ldots,j-1\). Their largest Euclidean norm \(H_j\) satisfies \(H_1=1,\ H_j\ge1,\ H_{j+1}\le2H_j\). Indeed each remaining row retains coefficient 1 on its own original row and 0 on all other unpivoted rows. Each elimination step subtracts a multiple of the pivot row of modulus at most 1. The same argument in the one-norm gives the deterministic bound \(\rho\le M\). Cauchy–Schwarz gives \(\rho\le\sqrt n\max_j H_j\).

For an \(m\times k\) leading panel, \(m\ge k\), prescribe unit lower trapezoidal \(L\) and upper triangular \(U\) on the chart with identity pivot order. Then the panel is \(LU\). Strict inequalities \(|l_{ij}|<1\) ensure its indicated pivots. The real Jacobian is
\[
 J=\prod_{j=1}^k |u_{jj}|^{\beta(m-j)} .
 \tag{2}
\]
Reveal variables column by column. Subtract the contribution of earlier columns of \(L\) using the new upper entries, which the first \(j\) row equations recover by a unit lower triangular system. The \(m-j\) remaining fresh scalars are multiplied by \(u_{jj}\). This proves (2) and gives injectivity whenever pivots are nonzero.

We shall restrict strict upper entries of a triangular \(k\times k\) matrix to unit disks and require their joint operator norm to be at most \(C_0\sqrt k\). At least half the product volume remains for an absolute \(C_0\). For fixed unit vectors \(u,v\), the real and imaginary parts of the form \(u^*Zv\) are sums of independent centered bounded terms, with squared bounds summing to at most \(\sum|u_i v_j|^2=1\). Hoeffding's inequality gives \(4e^{-c x^2}\) for the modulus tail. A maximal \(1/4\)-separated net of the unit sphere has size at most \(9^{\beta k}\) by disjoint-ball volume comparison. Testing two nets controls the norm within a factor 2, by approximation of each unit vector. A union bound proves the volume assertion.

## A localized growing pivot block

Take \(2\le k<n\) and \(s=B\sqrt{k+\log(en)}\), with a sufficiently large absolute \(B\). On the leading \(k\times k\) chart prescribe the first two strict subdiagonals of \(L\) in disks of radius \(\eta=1/1024\) around \(-a=-36/55\). Put the other lower entries in disks of radius \(\eta/\sqrt k\) around 0. Row norms are bounded by an absolute constant. For \(\lambda=6/5\), solve \(Lx=(1,\lambda-a,0,\ldots,0)^T\). Then
\[
 |x_i/x_{i-1}-\lambda|<1/10,\qquad 2\le i\le k .
\]
The initial error is at most \(\eta\). If the past ratios lie in the disk, they have modulus at least \(11/10\). The unperturbed expression \(a+a/(x_{i-1}/x_{i-2})\) differs from \(\lambda=a+a/\lambda\) by at most \(a/(10\lambda(11/10))<1/20\). All coefficient errors together contribute at most \(\eta\sum_{v\ge0}(10/11)^v=11\eta\). Thus \(\|e_k^TL^{-1}\|_2\ge (11/10)^{k-1}/2\).

Put \(u_{jj}\) in disks of radius \(1/4\) about \(2s\). Apply the volume restriction above to the strict upper part. Then \(\|U\|\le3s,\ \|U^{-1}\|\le1/s\). Consequently \(\|LU\|_F^2\le Cks^2\) and \(b(LU)\le Cs\). The centered Gaussian density on the block is bounded below by \(e^{-Cks^2}\). With \(m_0=k(k-1)/2\), (2) contributes at least \(s^{\beta m_0}\). The lower-entry volume contributes at least \(e^{-Ck^2}k^{-\beta m_0/2}\) and the upper volume at least \(e^{-Ck^2}\). The block event therefore has probability at least \(e^{-Ck(k+\log n)}\).

Conditional on the block, the remaining rows \(Y\) in its columns are independent Gaussian. With probability at least \(0.99\) both \(b(YU^{-1})<1\) and \(b(Y)\le Cs\), since each entry of the former has variance at most \(s^{-2}\), and there are fewer than \(n^2\) scalar tests in each array. The multipliers below the block are precisely \(YU^{-1}\), so the prescribed pivots survive competition from every row. Conditional on all first \(k\) columns, the entry in pivot row \(k\) of the final input column after \(k-1\) eliminations is \(e_k^TL^{-1}G_{[k],n}\), a Gaussian of scale \(\|e_k^TL^{-1}\|_2\). With probability greater than \(1/2\) its modulus exceeds a quarter of that scale. The chance any remaining original entry exceeds \(Cs\) is less than \(0.01\) for sufficiently large \(C\). Subtraction suffices even for that same column. This proves
\[
 \mathbb P\{\|U_{\rm full}\|_{\max}/b(G)\ge c(11/10)^{k-1}/s\}
 \ge e^{-Ck(k+\log n)} .
 \tag{3}
\]
Here \(U_{\rm full}\) is the full factor of the \(n\times n\) input. For \(t\ge n^a\) take \(k=\lceil B_a\log t\rceil\) with \(B_a\) large enough that the threshold in (3) exceeds \(t\) for all sufficiently large \(n\). If \(k\ge n\), then \(\log t\ge c_a n\). Use the lower probability in (1) at \(\epsilon=1/2\), proved independently below. This proves the stated probability lower bound. For \(t\ge n^{1/2+\delta}\), \(\log t\le (1+1/(2\delta))\log(t/\sqrt n)\). The reverse probability bound in Theorem 1 follows from the confidence estimate in [the spectral-recursion proof](confidence.md).

## The endpoint construction

Use the rectangular chart (2) for the first \(n-1\) columns with \(m=n,\ k=n-1\). Leave the original final column \(b\) free. Put
\[
 q=\min(n-1,\lceil\log_2(32n/\epsilon)\rceil),\qquad
 \tau=\epsilon/(16n).
\]
For \(1\le i-j\le q\), prescribe \(-l_{ij}\) in disks of radius \(\tau/4\) centered at \(1-\tau/2\). Elsewhere below the diagonal take \(|l_{ij}|\le 1/(4\sqrt n)\). All pivots are legal. Let \(D\) be the upper bidiagonal matrix with diagonal 1 and superdiagonal \(-1\). Put \(U=DV\), with diagonal entries of \(V\) in disks of radius \(1/4\) about \(B\sqrt n\) and its strict upper entries as in the net bound. The change from \(V\) to \(U\) preserves volume and the diagonal. Each row of \(LD\) has norm at most an absolute constant. Indeed the ideal row, consisting of a block of \(-1\)'s and a possible diagonal 1 followed by zeros, has at most three nonzero first differences of magnitude at most 2 (include the first entry). The error before differencing has norm at most \(\sqrt{n\tau^2+1/16}\) and \(\|D\|\le2\). Hence \(b(LDV)\le C\sqrt n,\ \|LDV\|_F\le Cn\). Put every \(b_i\) in the disk of radius \(\epsilon R/16\) about \(R=B'\sqrt n\), with \(B'\) large enough that \(b(LDV)\le R\).

The final pivot is the sum of \(M\) terms indexed by increasing paths ending at \(n\). A path starts with \(b_j\) at its first vertex and multiplies by \(-l_{ij}\) at each jump \(j\to i\). This is forward substitution for the last column in the unit lower triangular completion of \(L\). Choosing a uniform path includes each of \(1,\ldots,n-1\) independently with probability \(1/2\). A jump longer than \(q\) forces \(q\) consecutive missing vertices. The fraction of such paths is at most \(n2^{-q}\le\epsilon/32\) when \(q<n-1\), and is zero otherwise. On every good path the product \(P\) of edge weights satisfies \(|P|\le1\) and \(|P-1|\le 3(n-1)\tau/4\), by telescoping products in the unit disk. For its first vertex \(j\), \(|P b_j/R-1|\le |P|\,|b_j/R-1|+|P-1|\le n\tau+\epsilon/16\). On a bad path the difference is at most \(2+\epsilon/16\). It follows that \(|u_{nn}|\ge MR(1-\epsilon/4)\) and \(b(G)\le R(1+\epsilon/16)\), which suffices for (1).

The Gaussian density is at least \(e^{-Cn^2}\) throughout these coordinates, since the Frobenius norm of the input is \(O(n)\). There are \(m_0=n(n-1)/2\) lower coordinates, at most \(nq\) in the band. The Jacobian is at least \((c\sqrt n)^{\beta m_0}\). Each off-band disk cancels its share of \(n^{\beta/2}\), and the band disks cost at most \(C(h+\log(en))\) each in the negative logarithm. The upper-coordinate volume costs \(O(n^2)\). The last-column disks cost at most \(Cn(h+1)\). Therefore the negative log probability is at most
\[
 C[n^2+n(q+1)(h+\log(en))]\le C'[n^2+nh\min(h,n)].
\]
For \(h\le\log(en)\) use \(\log^2(en)=O(n)\). For larger \(h\) use \(q\le C\min(n,h)\).

## Necessary conditions for near-maximal growth

First we prove a macroscopic cost, allowing \(A=D_0+G,\ \|D_0\|_F\le Kn\). Denote the pivot moduli by \(p_j\). Conditional on previous columns, the maximum \(p_j\) dominates the projection onto a row of norm \(H_j\) selected before seeing column \(j\). That projection divided by \(H_j\) is a standard scalar Gaussian with a possibly nonzero mean. Its density is uniformly bounded, so for \(s=1/2\) its negative absolute moment is at most \(C\), uniformly in the mean. Iterating conditional expectations gives
\[
 \mathbb E\prod_{j=1}^n(H_j/p_j)^s\le C^n .
\]
If \(\rho(A)\ge M/2\), then \(\max_j H_j\ge M/(2\sqrt n)\). Since \(H_1=1,\ H_j\ge1,\ H_{j+1}\le2H_j\), at least \(c n\) of the preceding row maxima are at least \(e^{cn}\), for large \(n\). Hence \(\prod H_j\ge e^{cn^2}\). Outside an event of probability \(e^{-cn^2}\), \(\|G\|_F\le 3n\) by the Gaussian squared-norm exponential moment. On this ball \(\prod p_j=|\det A|\le[(K+3)n]^n\) by Hadamard. Markov's inequality now gives \(\mathbb P\{\rho(A)\ge M/2\}\le e^{-c_K n^2}\) for sufficiently large \(n\).

For the finer estimate first take \(D_0=0\), \(h\ge C_1\log(en)\). Since \(1-\epsilon>1/2\), doubling at each step forces the last pivot to qualify. Fix the full pivot permutation and order the entries accordingly. The absolute path sum divided by \(M b(G)\) is at least \(1-\epsilon\). Each path containing the edge \(j\to i\) loses at least \(1-|l_{ij}|\) from its possible normalized modulus. The fraction containing that edge is at least \(2^{-(i-j+1)}\) by prescribing its two vertices and the missing intermediate vertices. Thus
\[
 1-|l_{ij}|\le 2^{i-j+1}\epsilon .
 \tag{4}
\]
Put \(k=\lfloor n/2\rfloor,\ r=\min(k,\lfloor h/(2\log 2)\rfloor)\). For each \(j\le k\), enforce (4) at rows \(j+1,\ldots,j+r\). The multipliers all have modulus in \([1-\eta,1]\), \(\eta=2e^{-h/2}\). To bound the probability at the *fixed* order, use elimination in that order for every input (zero pivots are null). Conditional on earlier columns and the entries of column \(j\) in the first \(j\) rows of this fixed order, the \(r\) residual entries are independent translates of the original Gaussian scalars. Each must belong to an annulus of outer radius \(p_j\) and relative width \(\eta\), of volume at most \(C\eta p_j^\beta\). In particular the expectation of the indicator of these \(r\) tests times \(p_j^{-\beta r}\), conditional on earlier columns, is at most \((C\eta)^r\). Iteration over \(k\) columns bounds the corresponding weighted joint expectation by \((C\eta)^{kr}\).

On the radial ball \(\|G\|_F\le2n\), \(\prod_{j\le k}p_j\le(2n)^k\) by the leading minor determinant. The event defined by the desired growth and the actual order is scale invariant and independent of the centered Gaussian radius. The ball has probability at least \(3/4\) by the second moment. A union bound over the \(n!\) orders gives
\[
 \mathbb P\{\rho(G)\ge(1-\epsilon)M\}
 \le (4/3)n!(C\eta(2n)^\beta)^{kr}
 \le \exp[-cnh\min(h,n)]
\]
for sufficiently large \(C_1\). For smaller \(h\) the macroscopic bound suffices since \(n\log^2(en)=O(n^2)\). Together the two estimates give the lower bound on the negative logarithm in (1).

Finally divide a smoothed input by \(\sigma\), and write \(D_0=A_0/\sigma\). For an event invariant under sign reversal the density shift gives \(\mathbb P_{D_0}(E)\ge e^{-\beta\|D_0\|_F^2/2}\mathbb P_0(E)\) by averaging the two likelihoods (their hyperbolic cosine is at least one). Cauchy–Schwarz gives \(\mathbb P_{D_0}(E)\le e^{\beta\|D_0\|_F^2/2}\mathbb P_0(E)^{1/2}\). The first inequality transfers the constructive lower bound. The second gives the necessary cost when \(nh\min(h,n)\) exceeds a sufficiently large \(K\)-dependent multiple of \(n^2\). Elsewhere the shifted macroscopic bound suffices. This proves Theorem 2.

## Reproduction

The proofs give probability bounds for all sufficiently large dimensions. The following finite checks use exact integer or rational arithmetic and run with the Python standard library.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
python3 -E -B -O independent_wishart.py
```

The first verifier tests the elimination paths, growth recurrences, LU Jacobian, pivot flags and confidence budgets. The independent elimination verifier compares signed paths with exact forward substitution and checks the full differential of two pivoted rectangular panels using dual numbers. The Wishart verifier computes normalization constants independently as determinants of factorial moment matrices. The [audit record](audit.md) gives the scope of the independent checks and the issues raised in review.
