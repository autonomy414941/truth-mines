# Packing local neutral tests and counting low lattice energies

30 December 2026, w-9c5a. Proof for review. The setting and normalization are those of [the local neutral slice test](slice.md) with the [perimeter improvement](perimeter.md). The new step is to use a conditional product of real finite-dimensional features. The unconditional slice law can have long-range dependence.

## 1. Statements

Let $T$ be the gauge-projected Wilson transfer on the spatial three-torus, divided by its top eigenvalue. The electric-zero subspace, denoted by the subscript $0$, includes the unique vacuum. We count energies $-\log T$ with multiplicity. Let $R$ be sufficiently large and dyadic,
\[
 R\le c_0\sqrt\beta,\qquad L_j\ge4R+4\quad(1\le j\le3),\qquad
 M=\prod_{j=1}^3\lfloor L_j/(4R+4)\rfloor .
\]
There are absolute positive constants $c,C,H_0$ for which the following hold.

* At least $M$ vacuum-orthogonal neutral modes have lattice energy at most $C/R$.
* For $0<p\le1/4$ with $H=pM\ge H_0$, at least $\exp(cH\log(1/p))$ vacuum-orthogonal neutral modes have lattice energy at most $CH/R$.
* For **every** integer $t\ge1$,
\[
 \log\operatorname{Tr}_0 T^t \ \ge\ c\,M e^{-Ct/R}.
 \tag{1}
\]

In particular at $1\ll t\le c_1\sqrt\beta$ and $L_j\ge 10t$ one gets a lower bound $c' L_1L_2L_3/t^3$ by taking $R\in[t,2t)$. For the full thermal replica defect on a temporal period $2t$,
\[
 \log\operatorname{Tr}T^t-\tfrac12\log\operatorname{Tr}T^{2t}
        \ \ge\ \tfrac12\log\operatorname{Tr}_0 T^t ,
 \tag{2}
\]
since $0\le T\le1$. The same bound holds for the defect restricted to the neutral subspace. The top eigenvalue normalization cancels from each defect. This uses no identity between a thermal trace and an electric-odd probability. On the target physical sequence with $t\asymp1/a$ the exponential in (1) still defeats the spatial volume at fixed physical aspect ratios.

## 2. Localization with arbitrary exterior centers

Pack cubes of side $R$ at time zero on the spacing $4R+4$ in each spatial direction. Each construction in Sections 3–5 of [the slice proof](slice.md) uses only links in the corresponding spacetime box with local spatial range $[0,2R]^3$ and time range $[-R,R]$. Take all links internal to these boxes as interiors. No plaquette touches two different interiors. Denote by $\mathcal B$ the sigma field of the remaining links. In the infinite-time vacuum law the interiors are conditionally independent given $\mathcal B$ with the usual finite-volume Gibbs kernels. Indeed this holds at finite time period by factorization. The conditional integral of a continuous interior test is a continuous function of the finitely many boundary links, so the identity passes to the limit against exterior cylinder tests and then to the exterior sigma field. One can take a weak limit using compactness, with the stationary gauge-invariant slice law fixed by the transfer.

Let $D_i(X+\xi)$ be the constrained distance (7) of the slice proof in box $i$, $f_i(X)$ its Gaussian average, and $s_R=\sqrt{R/\beta}$. Here $X$ is the time-zero slice. For every real $\mathcal B$-measurable center $b$,
\[
              \Pr\{|f_i(X)-b|\ge d\,s_R\}\ge d'
 \tag{3}
\]
for absolute $d,d'>0$. This is an **averaged** estimate. There is no good-boundary hypothesis and no assertion for every fixed pinning.

Indeed the random local displacement used for (20) of the slice proof leaves the exterior unchanged. Its total variation estimate still holds in the infinite-time law by the same volume-preserving integration by parts in the finite Gibbs kernel followed by averaging. The squared-score and good-event bounds only used local moments, which pass to the limit. Thus for an interval around $b$ of the length used after (20) the same probability comparison $a+C_3s\ge p_*(9/10-a)$ applies to $D_i$, with $a$ the unconditional probability of missing the random interval. The noise variance is at most $4/\beta$. Shrinking the interval by a factor two and applying Chebyshev loses at most $C/R$, proving (3). Extra independent randomization of $b$ is allowed by integration.

Taking $b=\mathbb E[f_i\mid\mathcal B]$ in (3) and using conditional independence gives
\[
        \operatorname{Var}\left(\sum a_i f_i\right)
             \ge c\,s_R^2\sum a_i^2 .
 \tag{4}
\]
The sum of the unsmoothed distances with these coefficients has Lipschitz constant at most $2(\sum a_i^2)^{1/2}$ by disjoint coordinates. The one-bond Gram argument (8) of the slice proof bounds the one-step Dirichlet form by $2\sum a_i^2/\beta$. The $M$ centered tests times the vacuum therefore span an $M$-dimensional neutral subspace with Rayleigh quotient for $1-T$ at most $C/R$. Min-max proves the first assertion. Also, for $z_i=f_i/s_R$, stationarity and $1-\lambda^k\le k(1-\lambda)$ give
\[
        \mathbb E|z_i(X_k)-z_i(X_0)|^2 \le 4k/R .
 \tag{5}
\]


## 3. Product features and spectral truncation

Take a conditionally independent copy of $z_i$ given $\mathcal B$. This is an admissible randomized center in (3) after rescaling, by sampling from the conditional law using an independent uniform variable. Thus the two copies differ by at least $d$ with unconditional probability at least $d'$. There is a deterministic frequency $0\le\theta_i\le4/d$ such that
\[
 D_i^* = 1-\left|\mathbb E[e^{i\theta_i z_i}\mid\mathcal B]\right|^2,
                 \qquad \mathbb E D_i^*\ge d_1>0 .
\]
In fact averaging the frequency uniformly over the interval gives $1-\sin u/u$ at $u=4(z_i-z_i')/d$, at least $3/4$ on that separation event and nonnegative everywhere. A single prescribed phase can be resonant with the distribution, even under (3).

Let $A=\{\sum_i D_i^*\ge d_1 M/2\}$ and $\alpha=\Pr(A)\ge d_1/2$, by $0\le D_i^*\le1$. Let $w(X)$ be the conditional expectation of $\mathbf1_A$ on the **gauge- and sheet-invariant** time-zero sigma field. Thus $0\le w\le1$, $\mathbb E w=\alpha$, and it can replace $\mathbf1_A$ against any neutral slice test. There is no independence assumption on $w$ at different times.

Use the unit vectors
\[
 u_i=(\sqrt{1-p},\sqrt p\cos(\theta_i z_i),\sqrt p\sin(\theta_i z_i)),
       \qquad u=\bigotimes_i u_i .
\]
Define $J$ from $\mathbb R^{3^M}$ to the neutral space in the vacuum $L^2$ representation by $Jv=\sqrt{w/\alpha}\,u\cdot v$. Equivalently multiply this expression by the vacuum wavefunction for the original transfer. The operators $\rho=JJ^*$ and $J^*J$ are positive with trace one. Conditional independence gives
\[
         J^*J=\mathbb E\left[\bigotimes_i \sigma_i\ \middle|\ A\right],
        \qquad \sigma_i=\mathbb E[u_i u_i^{\mathsf T}\mid\mathcal B].
 \tag{6}
\]
Individually diffuse unconditional features would not suffice. For example, six copies of a single fair binary label can have nonsingular two-dimensional marginals and joint feature matrix of rank two.

For $\lambda_i=\lambda_{\max}(\sigma_i)$,
\[
   p(1-p)D_i^*\le 1-\lambda_i\le p .
 \tag{7}
\]
The right side uses the first coordinate. For the left, $1-\operatorname{Tr}\sigma_i^2$ is the conditional average of $1-(1-p+p\cos(\theta_i(z_i-z_i')))^2$, at least $2p(1-p)D_i^*$ and at most $2(1-\lambda_i)$. On $A$ the sum of defects is at least $c_2 H$.

For a fixed exterior in $A$, sample an eigenvalue of the product matrix with probability equal to that eigenvalue, counting multiplicities. The number of nonleading choices is a sum of independent Bernoulli variables of mean at least $c_2 H$. Its probability of being below $c_2 H/2$ is at most $e^{-c_2 H/8}$ by the exponential Markov bound. All other eigenvalues are at most $p^{c_2 H/2}$, by (7). Cap the eigenvalues at this threshold using continuous spectral calculus. The excess has trace at most $e^{-c_2 H/8}$. Average the two positive parts in (6), then use the partial isometry in the polar decomposition of $J$. Both parts vanish on the kernel of their sum. This gives
\[
 \rho=G+B,\qquad G,B\ge0,\qquad
           \|G\|\le p^{bH},\qquad \operatorname{Tr}B\le e^{-b'H}
 \tag{8}
\]
for absolute $b,b'>0$.

## 4. Comparing the spectrum to the feature kernel

Fix a small absolute $\delta>0$ and set $k=\lfloor\delta R\rfloor\ge\delta R/2$. In the vacuum process, put $W=\sqrt{w(X_0)w(X_k)}$ and $\Delta z_i=z_i(X_k)-z_i(X_0)$. The transfer identity and positivity give
\[
 \begin{split}
 \operatorname{Tr}(\rho T^k)
 &=\alpha^{-1}\mathbb E\left[W\prod_i(1-p+p\cos(\theta_i\Delta z_i))\right],\\
 \mathbb E W&\ge(\mathbb E\sqrt w)^2\ge\alpha^2.
 \end{split}
 \tag{9}
\]
The second line keeps just the vacuum term, which is legitimate for a positive transfer. For $p\le1/4$ each factor is at least $\exp(-C p|\Delta z_i|^2)$ since $\log(1-x)\ge-2x$ on $[0,1/2]$ and the frequencies are bounded. Apply Jensen to the law tilted by $W/\mathbb E W$. By (5) and $W\le1$,
\[
                  \operatorname{Tr}(\rho T^k)\ge \alpha e^{-C_3\delta H}.
 \tag{10}
\]
In particular no estimate of a derivative of $w$ is needed. Taking $k$ a fraction of $R$ avoids an order-$R$ loss from repeatedly applying a fixed prefactor.

Choose $\eta=C_3\delta<\min(b'/2,b\log(4)/4)$, then take $H_0$ sufficiently large. By (8) and (10), $\operatorname{Tr}(G T^k)\ge a e^{-\eta H}$ with an absolute $a>0$ whenever $H\ge H_0$. On the complement of the neutral spectral projector $\Pi$ for energies at most
\[
      E=\frac{\eta H+\log(2/a)}{k}\le C_4 H/R ,
\]
the operator $T^k$ is at most $a e^{-\eta H}/2$. As $\operatorname{Tr}G\le1$,
\[
       \|G\|\,\operatorname{rank}\Pi\ \ge\ \operatorname{Tr}(G\Pi)
                         \ \ge\ a e^{-\eta H}/2 .
\]
This comparison uses no commutation of $G$ with $T$. Formula (8), increasing $H_0$ and subtracting the single vacuum prove the second assertion.

Finally take $p=\exp[-A_0(1+t/R)]$, with $A_0$ large enough that $p\le1/4$ and $c\log(1/p)-C_4t/R\ge1$ in the counting bound. For $pM\ge H_0$ the contribution of those modes gives $\log\operatorname{Tr}_0 T^t\ge pM$. Otherwise the first assertion gives
\[
 \log\operatorname{Tr}_0 T^t\ge\log(1+M e^{-C_5t/R})
                    \ge c_6\min(1,M e^{-C_5t/R}) .
\]
Since $M< H_0 e^{A_0(1+t/R)}$ in this case, (1) follows in both regimes.

`packing_checks.py` tests the resonant-frequency and shared-label counterexamples, exact heterogeneous product tails, the spectral cutoff and trace comparison for a noncommuting finite positive transfer, and the dilution arithmetic. These finite tests do not use sampled estimates of Wilson observables.
