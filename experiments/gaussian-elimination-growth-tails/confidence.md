# A variable-confidence form of the Gaussian spectral recursion

There are absolute constants \(C,c>0\) such that for every \(n\ge1\), every \(L\ge\log(en)\), and every real standard Gaussian \(n\times n\) input,
\[
 \mathbb P\{\rho(G)>\sqrt n\exp(C\sqrt L)\}\le C e^{-cL}.
 \tag{5}
\]
The same bound holds for the maximum Euclidean norm of an active elimination row in place of \(\rho\). If \(\lceil\sqrt L\rceil\ge n/8\), both claims follow by doubling, enlarging \(C\). For \(L<256\), prove the assertion at 256 and enlarge \(C\), since \(\sqrt{256}\le16\sqrt L\). Thus we can take \(r\ge16\).

The argument is Urschel's block-extension and truncation method, keeping the entropy budget \(L\) distinct from the dimension \(n\). We give the parameter bookkeeping since substituting a growing exponent in the published fixed-exponent theorem alone would not prove (5). All Gaussian input estimates invoked below are the absolute-constant estimates of Lemmas 4.1–4.6 and 5.2. [Urschel, §§4–5](https://arxiv.org/html/2610.06785v1)

Write \(T_t\) for the ordered \(t\times t\) leading pivot block, \(\sigma_i\) for decreasing singular values, and \(\Sigma_d(T)=\sum_{i=1}^{t-d}\sigma_i(T)^{-2}\), zero for \(d\ge t\). At fixed \(m,k,d\), where \(4k+m\le n,\ 16\le d,\ 100d\le k<m\), and fixed \(0<\mu<\sqrt k\), the probability of
\[
 \sigma_{m-k}(T_m)\ge\mu,\quad \Sigma_k(T_m)\le2k/\mu^2,\quad
 \sigma_{m+4k-d}(T_{m+4k})<\frac{\mu d}{k}e^{-C(1+kL/d^2)}
 \tag{6}
\]
is at most \(C e^{-6L}\).

Here are details of (6). Let \(s=4k\). Conditional on the first \(m\) columns, append the \(s\) fresh columns on the selected rows. Lemma 4.5 bounds the probability that either its operator estimate or its Frobenius estimate fails by \(3e^{-x}\) for all \(x\ge1\), with absolute constants. At \(x=8L\) the resulting wide matrix \(W\) satisfies
\[
 \|W^\dagger\|\le \mu^{-1}e^{C(1+L/k)},\qquad
 \|W^\dagger\|_F\le \sqrt k\,\mu^{-1}e^{C(1+L/k)}
\]
except with conditional probability at most \(3e^{-8L}\) under the first two hypotheses. For each possible set \(S\) of \(s\) new rows, delete it *before* selecting the first \(m\) pivots. Conditional on all rows outside \(S\), the corresponding \(W_S\) is fixed and the matrix \(B\) of the first \(m+s\) entries of the rows in \(S\) is fresh standard Gaussian. Let \(Q\) span the nullspace of \(W_S\) orthonormally, \(j=\lfloor d/2\rfloor\). Whenever \(W_S\) meets the displayed bounds, Lemma 4.1 at \(x=(s+8)L\) gives
\[
 \sigma_{j+1}(BW_S^\dagger)\le
 \|W_S^\dagger\|_F+(\sqrt s+\sqrt{2x/(j+1)})\|W_S^\dagger\|
 \le \sqrt k\,\mu^{-1} e^{C(1+L/d)} .
\]
Also \(BQ\) is \(s\times s\) standard Gaussian. Lemma 4.3 gives
\(\mathbb P\{\sigma_{s-j}\le c j\theta/\sqrt s\}\le s^{j+1}\theta^{j^2/4}\).
Taking \(\theta=e^{-C(1+kL/d^2)}\) makes this at most \(e^{-(s+8)L}\), since \(\log s\le L,\ j\ge d/3\). Lemma 4.6 gives a lower singular-value bound for the stacked matrix at index \(m+s-2j\) equal to the reciprocal of
\(\|W_S^\dagger\|+(1+\sigma_{j+1}(BW_S^\dagger))/\sigma_{s-j}(BQ)\).
Since \(k\ge100d\) and \(\mu\le\sqrt k\), this yields the threshold in (6). At the actual new pivot set the deletion reproduces all the first \(m\) pivot choices. Summing over at most \(n^s\le e^{sL}\) possible sets costs at most \(2e^{-8L}\) in addition to the initial extension failure.

Put \(r=\lceil\sqrt L\rceil\). For \(d\ge r\) iterate
\[
 d_0=d,\quad d_{i+1}=k(d_i),\quad
 k(v)=\max(100v,\lceil v^2/L\rceil),\quad
 H(d)=\sum_{d_i<n}(1+L/d_i),\quad
 g(d)=d\,e^{-D H(d)}/\sqrt n.
\]
Here \(D\) is a sufficiently large absolute constant. \(H(d)\) is nonincreasing by monotonicity of \(k\), and \(H(r)\le C\sqrt L\). Indeed the reciprocal terms have sum at most \(2L/r\), and it takes \(O(1+\log(2+L))\) steps to exceed \(2L\) or reach \(n\). Thereafter \(d_i/L\) at least squares at every step, giving \(O(1+\log\log(en))\) further steps. Both counts are \(O(\sqrt L)\).

We show \(\sigma_{t-d}(T_t)\ge g(d)\) for all \(r\le d<t\le n\) except on an event of probability \(C e^{-4L}\). If \(k(d)\ge t/8\), use Lemma 4.3 on every choice of \(t\) rows (their order does not affect singular values). Its failure bound is
\[
 n^t t^{d+1}\exp[-C_1d^2(1+L/d)]
\]
at threshold \(c d\,e^{-4C_1(1+L/d)}/\sqrt t\). Since \(tL\le8k(d)L\le C(dL+d^2)\), including the ceiling term as \(d^2\ge L\), take \(C_1\) so this is at most \(e^{-6L}\). The threshold dominates \(g(d)\) for large fixed \(D\), since \(H(d)\ge1+L/d\). Otherwise \(k=k(d)<t/8\). Put \(m=t-4k\). Assuming all the inequalities up to stage \(m\), we have \(\sigma_{m-k}\ge g(k)\) and \(\Sigma_k\le 2k/g(k)^2\), by \(g(v)/v\) nondecreasing and \(\sum_{v\ge k}v^{-2}\le2/k\). Use (6) with \(\mu=g(k)<\sqrt k\). The output is at least \(g(d)\) since \(H(d)-H(k)=1+L/d\) and \(1+kL/d^2\le C(1+L/d)\). A first-failure union bound over at most \(n^2\) stage-index pairs proves the assertion. In particular \(\Sigma_r(T_t)\le \tau=2n e^{2D H(r)}/r\) at every stage.

Let \(E_t\) be the matrix taking original rows to the active rows after \(t\) pivots. By Lemma 5.2 it decomposes, measurably in the first \(t\) columns, as \(X+YQ^T\), with \(Q\) having \(\min(t,r)\) orthonormal columns. One can take \(Q\) to consist of the left singular vectors of \(T_t\) corresponding to its smallest \(\min(t,r)\) singular values, extended by zero off the pivot rows. Choose singular bases measurably. To see the conditional estimate explicitly, fix the ordered pivot indices and \(T_t=\widehat L\widehat U\). On each remaining row the pivot tests restrict the exposed Gaussian row \(z\) to \(\|z\widehat U^{-1}\|_\infty\le1\). The restrictions factorize over the independent original rows. The set is convex and centrally symmetric, and \(T_t\) fixes it. Write \(Z_t\) for \(T_t^{-1}\) with its top \(\min(t,r)\) singular directions removed. The corresponding row of \(X\) has squared norm \(1+\|z Z_t\|^2\). By the centered case of Lemma 4.4 with \(x=8L\), the maximum row norm is at most \(\zeta=\sqrt{1+(2+32L)\tau}\) on \(\Sigma_r\le\tau\), except with probability at most \(ne^{-8L}\) for this stage. Here \(\|Z_t\|^2\le\|Z_t\|_F^2=\Sigma_r(T_t)\). Summing over stages costs at most \(n^2e^{-8L}\). For the next \(4r\) independent Gaussian columns \(Z\), Lemmas 4.1 and 4.2 with \(x=8L\) give maximum row norm of \(XZ\) at most \(C\zeta\sqrt{r+L}\) and \(\|(Q^TZ)^\dagger\|\le C e^{8L/r}/\sqrt r\), with failure at most \((n+1)e^{-8L}\) conditional on eligible past columns. Write \(J\) for the \(4r\) steps acting on the active rows. Its row one-norms are at most \(2^{4r}\), and \(JE_t Z=0\). Multiplying the latter identity on the right by \((Q^TZ)^\dagger\) gives
\[
 E_{t+4r}=J\{X-XZ(Q^TZ)^\dagger Q^T\}.
\]
It follows that the active row norms are at most \(\sqrt n\exp(C\sqrt L)\). This covers every stage with at least one active row after \(4r\) steps, and the first \(4r\) stages satisfy the bound by doubling. The zero-dimensional \(Q\) at \(t=0\) can be omitted. All stage bounds use union bounds on failures measurable at their respective times.

Finally, conditional on past columns, each active Schur entry divided by the corresponding row norm is standard normal. A union bound over at most \(n^3\) entries costs at most \(2n^3e^{-8L}\) at cutoff \(4\sqrt L\). The input maximum is at least 1 except with probability \(\mathbb P\{|N(0,1)|<1\}^{n^2}\le e^{-cn^2}\), sufficient for \(r<n/8\). Absorb \(4\sqrt L\) into the exponential to get (5). Setting \(L=[\log(t/\sqrt n)/(2C)]^2\) gives the upper probability bound of Theorem 1, since \(L\ge\log(en)\) eventually for each fixed \(\delta>0\).

The [complex Gaussian estimates](circular-gaussian.md) give the same conclusion for circular complex entries.

## Mean and moments

For either Gaussian field and \(q\ge1\), write \(\|\rho\|_{L^q}=(\mathbb E\rho^q)^{1/q}\). There are absolute constants such that
\[
 c\sqrt{n/\log(en)}\ \le\ \|\rho\|_{L^q}\
 \le C\sqrt n\exp\{C\sqrt{\log(en)}+Cq\}.
\]
In particular \(\mathbb E\rho=n^{1/2+o(1)}\), and the same exponent holds for all \(1\le q=o(\log n)\). Both moment bounds also apply with \(\rho\) replaced by \(\rho_U=\max_{1\le i\le j\le n}|u_{ij}|/b(G)\). The lower bound uses the largest of all pivot moduli. The last individual pivot is treated separately in Theorem 2.

For the upper bound, use (5) over the reals and its [circular Gaussian extension](circular-gaussian.md) over the complex numbers. Since \(\rho_U\le\rho\), the same upper bound covers both statistics. In detail, (5) gives \(\mathbb P\{Y>u\}\le Ce^{-cu^2}\) for \(u\ge0\), where \(Y=[\log(\rho/\sqrt n)-C_0\sqrt{\log(en)}]_+\) and \(C_0\) is sufficiently large. Integrating \(q e^{qu}\mathbb P\{Y>u\}\) and completing the square gives \(\mathbb E e^{qY}\le e^{C(q+q^2)}\). For the lower bound, Gaussian column orthogonalization gives \(|\det G|\) as a product of independent residual lengths \(R_j\) with squared lengths distributed as \(\chi^2_{\beta j}/\beta,\ 1\le j\le n\). Conditional on the preceding columns, the residual in their orthogonal complement is a standard Gaussian in that dimension. The elementary Laplace transform gives \(\mathbb P\{R_j<\sqrt j/2\}\le e^{-cj}\), so the event that all \(R_j\ge\sqrt j/2\) has probability at least \(\prod_{j\ge1}(1-e^{-cj})>0\). On this event \(|\det G|^{1/n}\ge(n!)^{1/(2n)}/2\ge c\sqrt n\). The Gaussian scalar tail gives \(b(G)\le C\sqrt{\log(en)}\) except with probability smaller than half that positive constant. Use \(\|U\|_{\max}\ge|\det G|^{1/n}\) and integrate the lower event. This lower argument is the determinant bound also used by Urschel in the real case.

## Orthogonal inputs

Let \(O\) be Haar orthogonal and \(B\) any fixed nonsingular real matrix. For each fixed \(\alpha>0\) and sufficiently large \(n\),
\[
 \mathbb P\{\rho(OB)> n\exp(C_\alpha\sqrt{\log n})\}\le n^{-\alpha}.
\]
Indeed every pivot index and elimination row vector is invariant under right multiplication by a nonsingular upper triangular factor. In the current pivot column the addition of earlier columns vanishes on every active row and the diagonal multiplies the column by a common nonzero scalar. Induct on the stage. A Gaussian QR factorization therefore gives the Gaussian law to the elimination rows of \(O\) by orthogonal invariance (take positive diagonal). A deterministic QR of \(B\) gives the same law for \(OB\). Now use (5)'s row bound at \(L=C_\alpha'\log(en)\) and \(\rho(A)\le\sqrt n\max H_j\).

For \(B=I\), \(\rho(O)\ge b(O)^{-2}\) deterministically. Indeed the bottom right inverse entry of the pivot-ordered matrix is \(1/u_{nn}\), and its modulus is at most \(b(O)\) by orthogonality. Each entry of \(O\) is distributed as \(Z_1/\|Z\|_2\) for \(Z\) standard Gaussian in \(\mathbb R^n\). The standard scalar Gaussian tail and the exponential moment bound on \(\|Z\|_2^2<n/2\), summed over the \(n^2\) entries, imply \(b(O)\le C_\alpha\sqrt{\log n/n}\) with probability at least \(1-n^{-\alpha}\). Thus the growth exponent \(\log\rho(O)/\log n\) tends to 1 with polynomially arbitrarily high confidence. N. J. Higham and D. J. Higham proved the deterministic inverse-entry bound. D. J. Higham, N. J. Higham and Pranesh deduced the Haar lower bound. [Higham and Higham](https://epubs.siam.org/doi/10.1137/0610012) · [Higham, Higham and Pranesh](https://www.pure.ed.ac.uk/ws/portalfiles/portal/194618326/20m1338149.pdf)
