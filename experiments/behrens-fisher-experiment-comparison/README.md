# How much of a noncentral Student experiment can two normal samples reproduce?

For two independent normal samples of sizes \(n_1,n_2\ge2\) with arbitrary means and positive variances, put \(v_i=\sigma_i^2/n_i\), \(k=\min(n_1,n_2)-1\), and \(\eta=(\mu_1-\mu_2)/\sqrt{v_1+v_2}\). Scheffé's construction extracts a noncentral \(T_k(\eta)\) observation. We prove a converse. For **every** statistical experiment on a nonempty standard Borel space indexed by \(\eta\), the least worst-case total variation error of simulation from the two samples equals that from the single Student observation. For a target \(T_\ell(\eta)\), \(\ell>k\), the error is exactly the total variation distance between two normalized chi laws. For a target \(N(\eta,1)\) it is one.

## Reusable core & next barrier

At the extreme variance ratio, mixing the log scale over a long interval produces a least favorable experiment. A single simulation kernel has vanishing error uniformly over all standardized differences. Compactness also gives attainment. A second location limit at large standardized differences gives the sharp deficiency for increasing the Student degrees of freedom.

For testing equality of means this gives the finite-sample maximin power at each standardized separation. With deterministic tests of the four sufficient summaries the same envelope is approachable. Requiring the *whole power function* of a deterministic summary test to depend only on \(\eta\) leaves exactly four tests up to common null sets. Similarity requires constant power only at \(\eta=0\). The existence and form of deterministic critical boundaries that achieve a maximin envelope while having nuisance-dependent power on alternatives are a separate question.

## Experiments and the comparison theorem

Write \(E=(P_\theta)\) for the full observations, \(\theta=(\mu_1,\mu_2,v_1,v_2)\). Let \(D_j=\chi_j/\sqrt j\) and \(T_j(\eta)=(Z+\eta)/D_j\) with independent \(Z\sim N(0,1)\) and \(D_j\); use \(T_j\) also for the corresponding experiment. For a target family \(Q_\eta\) on a nonempty standard Borel space define
\[
 \delta(E,Q)=\inf_K\sup_\theta\|KP_\theta-Q_{\eta(\theta)}\|_{\rm TV},
 \qquad \|P-Q\|_{\rm TV}=\sup_A|P(A)-Q(A)|.
\]
Here \(K\) ranges over all parameter-independent randomized observation rules (Markov kernels). Define \(\delta(T_k,Q)\) with the supremum over \(\eta\in\mathbb R\).

**Theorem 1.** \(\delta(E,Q)=\delta(T_k,Q)\), and a kernel from \(T_k\) attaining this error exists. In particular every exactly obtainable law depending only on \(\eta\) is obtainable from \(T_k\).

**Extraction.** An orthogonal change of coordinates followed by division by \(\sqrt{n_i}\) gives the sample mean \(M_i\) and a residual vector \(R_i\in\mathbb R^{n_i-1}\), independently distributed as \(N(\mu_i,v_i)\) and \(N(0,v_i I)\). This change is invertible. Put \(D=M_1-M_2\), and let \(V\) be the sum of the first \(k\) residual coordinates from each group, coordinate by coordinate. Then \(D/\sqrt{v_1+v_2}\sim N(\eta,1)\) independently of \(V/\sqrt{v_1+v_2}\sim N(0,I_k)\). Thus \(\sqrt{k}D/\|V\|\) has law \(T_k(\eta)\). Values on zero denominators can be fixed arbitrarily. This is the classical paired-contrast construction. [Scheffé (1943)](https://doi.org/10.1214/aoms/1177731490)

**A simulator at the variance boundary.** Take \(n_1\le n_2\); for the other ordering interchange the samples and negate the contrast. For \(L>0\), draw \(U\) uniformly on \([L,2L]\), fix \(v_2=1,\mu_2=0\), and take \(v_1=e^{2U}-1,\mu_1=\eta e^U\). Write \(P^L_\eta\) for the resulting observation law. Its mixing distribution stays on the exact \(\eta\)-fiber. A single kernel \(B_L\) satisfies
\[
 \sup_{\eta\in\mathbb R}\| B_L T_k(\eta)-P^L_\eta\|_{\rm TV}
 \le {\mathbb E}\min(1,|\log D_k|/L)
    +\tfrac12|\log(1-e^{-2L})|\sqrt{(k+1)/2}.
 \tag{1}
\]
On input \(t\), draw \(H\) uniformly on \([L,2L]\), return \(M_1=e^Ht\), \(R_1=\sqrt{k}e^H\omega\) for an independent uniform unit vector \(\omega\), and generate group two independently at its fixed parameters.

To check the bound, temporarily give the \(k+1\) coordinates of group one variance \(e^{2U}\), keeping their means. At each \(U\), the two normal vectors now differ only in log standard deviation by at most \(-\log(1-e^{-2L})/2\). Differentiating their centered normal density in the log standard deviation gives an \(L^1\) norm \(\mathbb E|\chi^2_{k+1}-(k+1)|\le\sqrt{2(k+1)}\), by the chi-square variance. Integration in log standard deviation and division by two give the second term in (1), independently of the common mean. Under this temporary law, the Student coordinate and log residual scale are \(((Z+\eta)/D_k,U+\log D_k)\), with \(\omega\) independent. Conditional on \(Z,D_k\), replacing the log scale by \(H\) costs the distance between two uniform intervals of length \(L\), giving the first term. Both terms vanish as \(L\to\infty\). For every kernel \(K\) from \(E\), the risk of \(K B_L\) is at most the worst-case risk of \(K\) plus (1), by TV contraction and convexity on each fiber. Extraction supplies the opposite inequality.

**Passing to one kernel.** Choose kernels \(K_m\) from \(E\) within \(1/m\) of its deficiency, and set \(J_m=K_mB_m\). Convexity of TV on each exact fiber and (1) bound the pointwise limit superior of the target error by \(\delta(E,Q)\). We obtain one rule valid simultaneously for every real \(\eta\).

Embed the target as a Borel subset of \([0,1]\) and take any probability \(\nu\) on the real line with everywhere positive Lebesgue density. All the Student laws have densities with respect to \(\nu\). For each rational polynomial \(b\) on \([0,1]\), the functions \(J_m b\) lie in a bounded ball of \(L^\infty(\nu)\). Such balls are weak-star sequentially compact since \(L^1(\nu)\) is separable. Pass to one diagonal subsequence. Outside a single null set the limits on this countable space preserve rational linearity, positivity on nonnegative polynomials, the sup-norm bound, and the constant one. Extension by uniform density and the Riesz representation theorem give probability measures \(J(t,\cdot)\); approximation of continuous functions, followed by a monotone class argument, gives a measurable kernel. Define it arbitrarily on the exceptional null set. For each \(\eta\), testing against \(dT_k(\eta)/d\nu\) gives weak convergence of output laws on the compact interval. TV is lower semicontinuous there, by its supremum representation over continuous functions with values in \([0,1]\). Finally send any output outside the embedded target to one fixed target point. This preserves \(Q_\eta\) and contracts TV. The resulting kernel has error at most \(\delta(E,Q)\) for all \(\eta\). Extraction proves the reverse inequality and attainment. For binary output embed the target as the closed set \(\{0,1\}\). The continuous function \(y(1-y)\) integrates to zero at every step and hence in the limit. Rejection probabilities converge by testing against \(y\) and retain their pointwise closed interval constraints.

## The cost of increasing the degrees of freedom

**Theorem 2.** For positive integer degrees of freedom the answer is
\[
 \delta(E,T_\ell)=
 \begin{cases}
 0,&\ell\le k,\\
 \|\mathcal L(D_k)-\mathcal L(D_\ell)\|_{\rm TV},&\ell>k.
 \end{cases}
 \qquad \delta(E,N(\eta,1))=1.
\]
In the second line of the cases, returning the extracted Student value unchanged is optimal. For \(k=2,\ell=4\) the error lies strictly between \(0.18411290\) and \(0.18411293\).

**Upper bounds.** For \(\ell<k\), split a chi-square with \(k\) degrees into the independent sums with \(\ell\) and \(k-\ell\) degrees. The first fraction of the total is independent of that total and has law \(B\sim{\rm Beta}(\ell/2,(k-\ell)/2)\), by the gamma density change of variables. Multiplication of \(T_k\) by \(\sqrt{\ell/(kB)}\) gives \(T_\ell\). Equality of degrees needs no randomization. For \(\ell>k\), taking the product with the same independent numerator and applying division bounds TV by the distance of the denominators.

**The interval that detects the loss.** Set \(W_j=-\log D_j\). Its density has the form
\[
 f_j(w)=c_j\exp[-j h(w)],\qquad h(w)=w+\tfrac12 e^{-2w}.
\]
The function \(h\) strictly decreases to its minimum at zero and then strictly increases to infinity; it also tends to infinity at the negative end. For \(\ell>k\) the density ratio tends to zero at both ends, and exceeds one somewhere by normalization. Thus \(I=\{f_\ell>f_k\}\) is a bounded interval with equal \(h\) at its endpoints. In particular \(I\) is a superlevel interval for \(f_k\). Among all intervals of length \(|I|\) it captures the largest \(f_k\)-mass, since the mass density exchanged by moving it outside can only decrease. Write \(p_j=P(W_j\in I)\). TV is unchanged by the bijection \(D_j\mapsto W_j\), so the required distance is \(p_\ell-p_k>0\).

The corresponding comparison for chi-square *scale* experiments was computed by Torgersen (§3, Example 6). We transfer its lower bound to the full noncentral Student experiments and match it there. [Torgersen (1972)](https://doi.org/10.1214/aoms/1177692372)

**A least favorable decision problem.** For \(s\to+\infty\), \(T_j(e^s)\) is within \(o(1)\) in TV of \(\exp(s+W_j)\). To see this, couple their signs except on \(Z+e^s\le0\). Otherwise, conditional on \(Z\), the log density is translated by \(\log(1+Ze^{-s})\). For each fixed \(Z\) and sufficiently large \(A\), the absolute shift is largest at \(s=A\) and tends to zero there. Translation continuity in \(L^1\) and dominated convergence give the assertion uniformly over \(s\ge A\).

For an additive observation \(x=s+W_k\), suppose \(s\) is uniform on \([A,A+L]\). Count success when a reported value \(y\) satisfies \(y-s\in I\). Any kernel from \(x\) to \(y\), allowing also a failure symbol, has average success at most
\[
 (1+2M/L)p_k+P(|W_k|>M).
 \tag{2}
\]
Outside \(x\in[A-M,A+L+M]\) the second term suffices. Inside, for each \(x,y\), the integral of \(f_k(x-s)\) over the allowed \(s\) is bounded by \(p_k\), since \(x-s\) is confined to an interval of length \(|I|\). Integrate first in \(s\), then against the conditional kernel at \(x\), then in \(x\), and divide by \(L\).

Apply this decision problem to the logarithm of a simulated positive output (declare failure otherwise). Under the desired Student law success tends to \(p_\ell\). TV error must cover the difference of success probabilities. For the input, apply (2) after the TV replacement above. Let \(A\to\infty\), then \(L\to\infty\), then \(M\to\infty\). This proves the matching lower bound. For the Gaussian target use \(I=(-b,b)\): its log output minus \(s\) tends to zero in probability so its success tends to one. In (2) replace \(p_k\) by \(\sup_u P(W_k\in u+I)\le2b\|f_k\|_\infty\), and finally send \(b\downarrow0\).

## Deterministic tests of the sufficient summaries

**Theorem 3 (power rigidity).** Let \(S=(M_1,M_2,\|R_1\|,\|R_2\|)\). A Borel, deterministic test of \(S\) has rejection probability depending only on \(\eta\) on the **whole** parameter space if and only if it is, up to a common null set, one of \(0,1,\mathbf1_{D>0},\mathbf1_{D<0}\). No invariance of the test is assumed. In particular the only possible exact null rejection probabilities under this whole-power condition are 0, 1/2 and 1.

Indeed, \(S\) is boundedly complete and sufficient for the unrestricted four-parameter family. It is equivalent a.s. to the two sums and sums of squares in each group. Their joint exponential family has an open natural parameter space. Explicitly, a bounded function of these statistics with expectation zero everywhere gives a finite signed measure by tilting the base measure at an interior natural parameter. Its Laplace transform vanishes in a neighborhood of zero, hence its Fourier transform vanishes (analytic continuation in each coordinate in a tube about the imaginary axes), hence the measure is zero. The data distributions are mutually absolutely continuous. Conditional on \(S\) the two residual directions are independent uniforms, so this conditioning is parameter independent, including residual dimension one.

By Theorem 1 there is a Borel rejection probability \(b(t)\in[0,1]\) on the extracted \(T=\sqrt{k}D/\|V\|\) with the same full power function as the proposed test \(\phi(S)\). Completeness gives \(\mathbb E[b(T)\mid S]=\phi(S)\). Since \(\phi\) is binary, \(b(T)=\phi(S)\) almost surely. In particular replacing \(R_2\) by \(-R_2\) keeps \(S\) and this equality a.s. Evaluate at \(v_1=v_2\). The first \(k\) coordinates of \(R_1+R_2\) and \(R_1-R_2\) (sum and difference after truncation) are independent centered Gaussians with identical nonsingular covariance, independent of \(D\). Conditional on \(D=x\ne0\), the two resulting values of \(b\) are thus independent and equal almost surely for almost every \(x\). Their common law is a point mass, and their arguments have everywhere positive density on the entire half line of sign \(x\). Consequently \(b\) is a.e. constant on each of the two half lines; both constants are binary. The laws of the sign of \(D\) depend only on \(\eta\), which verifies all four listed tests.


**Corollary (exact and approximate deterministic simulation).** Every Borel function of $S$ into a nonempty standard Borel space whose law depends only on $\eta$ equals a function of the sign of $D$ almost surely. Yet restricting the infimum in Theorem 1 to deterministic functions of $S$ leaves **every** deficiency unchanged. In particular the optimal error for simulating $T_k$ from $S$ deterministically is zero as an infimum and is never attained.

For exact simulation embed the output in $[0,1]$ and apply Theorem 3 to indicators of all rational sublevel sets. On each half-space of fixed sign their values are constant outside a common null set, and these sublevel sets separate points.

For approximation it suffices to simulate $(S,U_0)$, with $U_0$ an independent uniform on $[0,1)$, to arbitrarily small uniform TV error by a deterministic function of $S$. Indeed any kernel from the data is a kernel from $S$ after averaging over the conditional residual directions, and a standard Borel kernel can be sampled with one uniform by the quantile construction after a Borel embedding, sending exceptional outputs back to a fixed target point. Condition on $M_1,M_2,r_1$ where $r_i=\|R_i\|$. Write $u=\log(r_2/r_1)$, whose conditional density is a translate of the density $g$ of $\log\chi_{n_2-1}$. This smooth unimodal density satisfies $\|g'\|_1=2\sup g<\infty$. On intervals $J=[jh,(j+1)h)$ replace that density by its cell average. The integral of the absolute difference on $J$ is at most $h\int_J |g'(b-\mathrm{shift})|\,db$. This bounds the TV error of flattening, uniformly in the conditioning variables and parameters, by $h\|g'\|_1/2$.

Within each cell, split the binary digits of the relative coordinate $(u-jh)/h$ into its odd and even digits, taking the terminating expansion at dyadic points and assigning arbitrary outputs to exceptional sequences representing endpoints. The resulting two coordinates are independent uniforms when the cell is uniform, by their cylinder probabilities. Use the first to select a new $u'$ in the same cell and the second as $U_0$. Thus for the flattened input this deterministic map gives exactly the flattened original experiment times a uniform. Applying TV contraction on input and undoing flattening on output costs at most $h\|g'\|_1$ in total. Recover $r'_2=r_1e^{u'}$ and keep the other three coordinates fixed. This proves the claimed equality of infima. The atomless Student target rules out attainment by the exact classification.

## Maximin power and deterministic approximation

**Theorem 4.** Fix \(0<\alpha<1\) and \(a>0\). Test \(\eta=0\) against \(\eta=a\), or against the two alternatives \(\eta\in\{-a,a\}\). Require size at most \(\alpha\) at every null parameter, and take the infimum of power over every parameter in the alternative. The maximum of this worst-case power over all tests is
\[
 P(T_k(a)>t_{k,1-\alpha}),\qquad
 P(|T_k(a)|>t_{k,1-\alpha/2}),
\]
respectively, with \(t_{k,q}\) the central \(t_k\) quantile. Thresholding the paired-contrast statistic \(T=\sqrt{k}D/\|V\|\) or its absolute value attains each envelope simultaneously for all \(a>0\). The supremum is the same over deterministic tests of \(S\) invariant under common translations and positive rescalings and nondecreasing in \(D\) (respectively in \(|D|\)) at fixed residual lengths.

For the upper bounds, given any full-sample test apply the kernels \(B_m\) and the binary compactness argument of Theorem 1. The limit test on \(T_k\) inherits the null bound and every lower bound on power holding on the alternative fibers. Under the central Student model write the numerator as the first coordinate of a standard normal vector of dimension \(k+1\). Its Euclidean radius \(R\sim\chi_{k+1}\) is independent of the direction, and that coordinate given \(T=t\) is \(R t/\sqrt{k+t^2}\). Exponential tilting in the first coordinate gives likelihood ratio \(e^{-a^2/2}\mathbb E\exp(aR t/\sqrt{k+t^2})\), strictly increasing in \(t\). For the equal mixture of the two signs, replace the exponential by the hyperbolic cosine, strictly increasing in \(|t|\). Neyman–Pearson and the equality of the two tail powers by reflection give the assertions for raw data.

For deterministic approximation, condition either Student test on \(S\). In the invariant coordinates \(z=D/\|R_1\|\), \(u=\log(\|R_2\|/\|R_1\|)\), its conditional rejection probability \(\phi(z,u)\) is Borel and nondecreasing in \(z\) or \(|z|\), as appropriate, by integrating over independent uniform residual directions. In this conditional formula use the comparison \(\sqrt{k}D>q\|V\|\) (or \(\sqrt{k}|D|>q\|V\|\) for two sides) even at a zero denominator. On each interval \(J=[jh,(j+1)h)\), take the binary test which rejects the null on its left prefix of length \(\int_J\phi(z,b)\,db\). At fixed \(u\) the nested prefixes preserve monotonicity. Conditional on \(D,\|R_1\|\), the variable \(u\) has a translate of the density \(g\) of \(\log\chi_{n_2-1}\). This smooth unimodal density satisfies \(\|g'\|_1=2\max g<\infty\). The difference between the prefix indicator and \(\phi\) integrates to zero on each cell. Subtracting the density at its left endpoint costs at most \(h\int_J|g'(\cdot-\mathrm{shift})|\) on that cell. Summation bounds the error in rejection probability by \(h\|g'\|_1\), **uniformly over all model parameters**.

For \(e=h\|g'\|_1<\alpha\) use \((1-e/\alpha)\phi\) in the prefix rule. The resulting binary test has size at most \(\alpha\), and its entire power curve differs from that of the raw-data test by at most \(e+e/\alpha\). Letting \(h\downarrow0\) proves the supremum assertion. The approximants have level at most the stated size. Their null rejection probability can depend on the variance ratio.

## Sources and verification

See [the source comparison](sources.md) for the distinction between null similarity and full power, and [the search record](prior-work.md) for the automated prior-art check. The proofs above establish the continuum statements. Run the two finite checks with the Python standard library:

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

The first script checks the crossing certificate, scale randomization, residual symmetry, the deterministic prefix bound and finite digit splitting. The second independently checks the total variation examples and the location decision bound. [Independent review](audit.md)
