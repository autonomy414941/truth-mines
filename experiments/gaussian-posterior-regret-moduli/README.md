# Sharp regret–Hellinger moduli for Gaussian posterior means

Two Gaussian mixture densities can be close in Hellinger distance while their posterior means disagree. We determine the sharp small-distance order of the largest possible unregularized regret in every fixed dimension, including its leading constant for stretched-exponential tails below the sub-Gaussian threshold and for bounded moments of order at least two. At the sub-Gaussian threshold the squared iterated logarithm in the Chen–Wu upper bound is necessary. The lower example concentrates oscillations where two Gaussian components of unequal mass cross. On the heavier-tailed side a single rare atom gives the exact leading constant.

Let the observation be $X=\Theta+Z$, where $Z$ is an independent standard normal vector in $\mathbb R^d$. Write $f_G$ for its density and $m_G(x)$ for the posterior mean under prior $G$. All logarithms are natural. Our conventions are
$$
 h^2(f,g)=\int(\sqrt f-\sqrt g)^2,\qquad
 \mathcal R(G,H)=\int\|m_G-m_H\|^2 f_G,\qquad
 W_{\mathcal C}(\epsilon)=\sup_{G,H\in\mathcal C:\ h(f_G,f_H)\le\epsilon} \mathcal R(G,H).
$$
The orientation uses $G$ as truth. By Tweedie's identity, $\mathcal R(G,H)=\int f_G\|\nabla\log(f_G/f_H)\|^2$, the relative Fisher information of the two observation laws. The posterior at a fixed observation exists even for priors without a first moment, since the Gaussian likelihood damps polynomial growth. The integral defining regret can take extended values.

**Theorem.** Fix $d\ge1$, $s>0$, and write $L=\log(1/\epsilon^2)$. As $\epsilon\downarrow0$, the exponential-moment class $\mathcal C_\alpha(s)=\{G:E_G\exp((\|\Theta\|/s)^\alpha)\le2\}$ satisfies

| Exponent | Regret modulus |
|---|---|
| $0<\alpha<2$ | $W\sim s^2\epsilon^2 L^{2/\alpha}$ |
| $\alpha=2$ | $W\asymp_{d,s}\epsilon^2 L(\log L)^2$ |
| $\alpha>2$ | $W\asymp_{d,s,\alpha}\epsilon^2 L/\log L$ |

For $\mathcal M_p(B)=\{G:E_G\|\Theta\|^p\le B^p\}$, $B>0$, the corresponding conclusions are

| Exponent | Regret modulus |
|---|---|
| $p>2$ | $W\sim B^2\epsilon^{2-4/p}$ |
| $p=2$ | $W\to B^2$ |
| $0<p<2$ | $W=\infty$ for each $\epsilon>0$, even when restricted to finite supports |

Here $\sim$ denotes ratio tending to one, and $\asymp$ denotes upper and lower bounds by fixed positive multiples. The lower bounds hold for every sufficiently small prescribed radius. With the alternative convention $h^2=\tfrac12\int(\sqrt f-\sqrt g)^2$, the leading constants become $2s^2$ for $\alpha<2$ and $2^{1-2/p}B^2$ for $p>2$. Embedding scalar examples on a coordinate line preserves both distances. The norm in the moment constraints and in the loss is Euclidean.

Chen and Wu prove the univariate upper bound in the middle row in Theorem 3. Their Theorems 1–2 give the compact-support order with a sequence of lower examples. Their Appendix C, Proposition 16, already constructs the rare-atom moment example used below. Hundrieser and Manole ask in §5 whether a sharper sub-Gaussian conversion could establish regret optimality of the NPMLE. The middle row rules out that improvement as a uniform deterministic inequality. The sampling distribution of the estimated prior can carry information beyond its Hellinger error. No conclusion about statistical suboptimality of the NPMLE follows. [Chen–Wu](https://arxiv.org/html/2605.02070v2), [Hundrieser–Manole](https://arxiv.org/html/2610.30109v1#S5)

## The sub-Gaussian lower bound

Let $\phi$ denote the univariate standard normal density. The following approximation in the weight $d\mu(v)=dv/(\pi\cosh v)$ is the ingredient that produces the squared logarithm.

**Oscillation lemma.** For each sufficiently large integer $k$ there is a real exponential sum $E(v)=\sum_j c_j e^{a_jv}$ with $0\le a_j<1/4$, $\sum_j|c_j|\le e^{Ck^2}$, and $\|E\|_{L^2(\mu)}\le2$. On $[-1,1]$ it approximates $\sin(Tv)$ with error $o(1)$ in $C^1$, where $T\asymp\log k$.

To prove it, use the Meixner–Pollaczek generating function in the normalization
$$
 K(z,v)=(1+z^2)^{-1/2}\exp((2v/\pi)\arctan z)=\sum_{j\ge0}P_j(v)z^j .
$$
We include the orthogonality calculation. The substitution $u=e^{2v}$ in the beta integral gives $\int e^{av}d\mu=1/\cos(\pi a/2)$ for $|\Re a|<1$. For small real $z,w$, integrating $K(z,v)K(w,v)$ gives $1/(1-zw)$ by the cosine addition formula. Comparing coefficients gives $\int P_iP_j\,d\mu=\mathbf1_{i=j}$. Differentiation here is justified by an integrable exponential majorant in a small bidisc. [Classical generating function, DLMF 18.23.7](https://dlmf.nist.gov/18.23.E7)

Set $r=1-k^{-1/2}$. At $z=ir$, the imaginary part of $\sqrt{1-r^2}\,K(ir,v)$ equals $\sin(Tv)$ for $T=\pi^{-1}\log((1+r)/(1-r))$. The degree-$k$ truncation in $z$, including the prefactor, has $L^2(\mu)$ norm at most one by the geometric series. On $|v|\le1$ the tail and its first $v$-derivative tend uniformly to zero. Indeed on $|z|=(1+r)/2=r'$, the logarithm formula for $\arctan z$ gives bounded real part and modulus $O(\log k)$. Thus $K,\partial_vK$ have at most polynomial growth in $k$ there, while Cauchy's coefficient bound supplies $(r/r')^{k+1}/(1-r/r')$.

Replace each $P_j$ by $\Delta_h^jK(0,\cdot)/(h^j j!)$ using forward differences in the real $z$ coordinate, with $h=e^{-Ak}$ for an absolute constant $A$. This replacement works in the intersection of $L^2(\mu)$ and $C^1([-1,1])$, equipped with the sum of the two norms. On a fixed small disc around zero both norms of $K$ are uniformly bounded, since $|(2/\pi)\Re\arctan z|<1/4$ there. The normalized difference is the average of $\partial_z^j K(h\sum_{\ell=1}^j u_\ell,\cdot)/j!$ over $[0,1]^j$. Cauchy's bound for derivative $j+1$ on a smaller disc gives an error at most $C^{j+1}j(j+1)h$. The sum of all replacement errors is $o(1)$ for large fixed $A$. At a real argument $\ell h$, $0\le\ell\le j$, the slope is $(2/\pi)\arctan(\ell h)\in[0,kh]$, which is below $1/4$ for large $k$. The absolute coefficient sum is bounded by $\sum_{j=0}^k 2^j h^{-j}/j!\le e^{Ck^2}$. Taking imaginary parts proves the lemma.

**Realization by positive priors.** Fix $b>1+2/s^2$, a large $M$, $x_*=bM$, and $v=M(x-x_*)$. Begin with the unnormalized mixture $B_0(x)=\phi(x)+q\phi(x-2M)$, where $q=e^{-(2b-2)M^2}$. Its two components have equal density at $x_*$. With $\phi_*=\phi(x_*)$, define a signed density $D$ by
$$
 B_0=2\phi_* e^{-(b-1)v-v^2/(2M^2)}\cosh v,\qquad
 D=2\phi_* e^{-(b-1)v/2-v^2/(2M^2)}E(v).
$$
Choose $k=\lfloor\sqrt M\rfloor$. A term $c_j e^{a_jv}$ gives a Gaussian $\phi(x-\theta_j)$ with
$$
 \theta_j=M((b+1)/2+a_j),\qquad d_j=2c_j\phi_*/\phi(x_*-\theta_j)
$$
as coefficient. Write $D=D_+-D_-$ by splitting these coefficients. In particular
$$
 \int D^2/B_0\le 2\pi\phi_*\,\|E\|_{L^2(\mu)}^2/M .
$$
Take $f_G=F/\int F$ and $f_H=J/\int J$ for $F=B_0+aD_+$, $J=B_0+aD_-$, with $a=c_0\epsilon\sqrt{M/\phi_*}$ and $M^2=\kappa L$. The raw square-root distance is at most $a(\int D^2/B_0)^{1/2}$. Normalizing two vectors of norms at least one increases their distance by at most a factor two. An absolute $c_0>0$ therefore enforces $h\le\epsilon$.

Choose $\kappa>0$ sufficiently small depending only on $b,s$. Indeed $\sum |d_j|\exp((|\theta_j|/s)^2)\le\exp(C_{b,s}M^2+Ck^2)$, while $\log a=-L/2+b^2M^2/4+O(\log M)$. Thus all added exponential moments tend to zero and $a\exp(Ck^2)\to0$ for every fixed $C$. The unnormalized baseline has exponential moment $1+q e^{4M^2/s^2}=1+o(1)$. Both normalized priors satisfy the required budget, and both normalizing masses tend to one.

On $[-1,1]$ in the $v$ coordinate let $U_\pm=D_\pm/B_0$ and $w(v)=e^{(b-1)v/2}/\cosh v$. Then $U_+-U_-=wE$ and $\|U_\pm\|_{C^1}\le e^{C_b+Ck^2}$. Positivity and $a e^{Ck^2}\to0$ give uniformly
$$
 \partial_v\log(F/J)=a\big((wE)' +o(1)\big).
$$
For example the error after division by $a$ is bounded by $a\sum_\pm\|U_\pm U_\pm'\|_\infty$. The $L^2[-1,1]$ norm of $(wE)'$ is at least $c_b T$ for large $k$, since $w$ is bounded below there, $\int_{-1}^1\cos^2(Tv)\,dv=1+O(1/T)$, and $w'E$ is bounded. Tweedie's identity $m_G=x+\nabla\log f_G$ follows by differentiating the Gaussian integral. The normalized $F$ is bounded below by $c_b\phi_*$ on the same interval. Changing variables and differentiating with respect to $x$ gives
$$
 \mathcal R(G,H)\ge c_b(\phi_*/M) M^2 a^2 T^2
       \gtrsim_s \epsilon^2 L(\log L)^2 .
$$
All normalizations drop out of the logarithmic derivative. The choice of $M$ permits every sufficiently small $\epsilon$.

The same lower bound survives a polynomially small density floor. For a fixed $\beta>0$ and $0<\rho\le\epsilon^\beta$, replace the fitted posterior mean by $x+\nabla f_H(x)/\max(f_H(x),\rho)$, as in Chen–Wu §1. Choose $\kappa$ smaller if needed so $b^2\kappa<\beta$. On the entire window used for the lower bound, both densities are at least $c_b\phi_*=c_b(2\pi)^{-1/2}\epsilon^{b^2\kappa}>\rho$. Either or both scores may therefore be clipped without changing the integrand on that window. In dimension $d>1$ restrict the other coordinates to their unit ball, which has fixed positive Gaussian probability and a positive lower bound on its Gaussian density. This observation concerns the lower bound only.

## Two upper estimates for Gaussian smoothing

In this section $C$ can increase from line to line. The estimates hold for squared Hellinger distance as defined above. All error terms used below are uniform in the two priors.

**Compact mixing ball.** If both priors are supported on a ball of radius $R\ge1$ about the same point, there are absolute constants $C_0,C_1$ such that for every integer $k\ge C_0 R^2$,
$$
 \mathcal R(G,H)\le C_d A(k,R)\,[h^2(f_G,f_H)+e(k,R)],
 \quad A(k,R)= k+R^2\log^2(2k),\qquad
 e(k,R)=e^{C_1 R^2}(C_1 R^2/k)^k .                                      \tag{1}
$$
We give the proof to retain the joint dependence on radius and degree. In one dimension translate the mean of $\nu=(G+H)/2$ to zero. The support is now in $[-2R,2R]$. Put $u=(f_G-f_H)/\phi,\ w=\phi^2/f_\nu$. The identity
$$
 m_G-m_H=(m_G+m_H)(f_H-f_G)/(f_G+f_H)+2(m_Gf_G-m_Hf_H)/(f_G+f_H)
$$
and $\phi u'=m_G f_G-m_H f_H$ give $\mathcal R(G,H)\le C(R^2h^2+\|u'\|_w^2)$, $\|u\|_w^2\le4h^2$. Here $\|\,\cdot\,\|_w$ denotes $L^2(w\,dx)$. This is the reduction of Chen–Wu, §3.1, Lemma 8.

For polynomials of degree at most $k$, differentiation in this norm has operator norm at most $C(\sqrt k+R\log(2k))$. To see this, let $q_0,\ldots,q_k$ be orthonormal polynomials with positive leading coefficients. Integration by parts, using $-w'/w=x+m_\nu(x)$, identifies the derivative matrix with the strictly upper part of multiplication by $x+m_\nu$ in this basis (compress multiplication to the polynomial subspace). For $i<j$ the term $\langle q_i',q_j\rangle_w$ vanishes. Gaussian decay justifies the boundary terms since the mixing support is bounded. Compressed multiplication by $x$ is tridiagonal by degree and self-adjointness. Its upper entries $a_j>0$ are the ratios of the leading coefficients of $q_{j-1}$ and $q_j$. Thus
$$
 j/a_j=\langle q_{j-1},q_j'\rangle_w=a_j+\langle q_{j-1},m_\nu q_j\rangle_w,
 \qquad a_j\le\sqrt j+2R .
$$
Compressed multiplication by $m_\nu$ has norm at most $2R$. Its strict upper part has norm at most $2R\lceil\log_2(k+1)\rceil$. Pad to a power of two and split the index interval recursively in halves. The off-diagonal upper rectangles at one level have disjoint row and column sets, so their sum has norm at most the original norm. Each pair $i<j$ belongs to exactly one rectangle. This combines the tridiagonal computation of Chen–Wu §3.4 with their triangular truncation method in Appendix B.

The probabilists' Hermite generating function $e^{xt-t^2/2}=\sum_{j\ge0}H_j(x)t^j/j!$ expands $u$ with coefficients $\int t^j\,d(G-H)/j!$, bounded by $2(2R)^j/j!$. Jensen gives $w\le e^{2R^2}\phi$ since $\nu$ is centered. Orthogonality $\int H_iH_j\phi=j!\mathbf1_{i=j}$ follows by integrating the product of two generating functions. For the degree-$k$ truncation $P$, the squared errors of both $u-P$ and $u'-P'$ in $w$ are bounded by $4e^{2R^2}\sum_{j>k}(j+1)(4R^2)^j/j!\le e(k,R)$ with a universal $C_1$. This uses $H_j'=jH_{j-1}$, $j!\ge(j/e)^j$, and a geometric tail for $k\ge C_0 R^2$. The generating series converges locally with its derivative and the indicated tails converge in the weighted norm. Applying the polynomial bound to $P$ proves (1) in one dimension.

For each coordinate, condition on the other $d-1$ observations. The remaining experiment is a scalar unit-variance mixture with both priors in an interval of radius $R$, for every conditioning value. The required Hellinger disintegration bound for joint densities $F,J$ with marginals $F_0,J_0$ is
$$
 \int F_0(u)\,h^2(F(\cdot|u),J(\cdot|u))\,du\le 4h^2(F,J).            \tag{2}
$$
Indeed, insert $\sqrt{J_0}\sqrt{J(\cdot|u)}$ between the two vectors weighted by $\sqrt{F_0}$ and use $h(F_0,J_0)\le h(F,J)$ by Cauchy–Schwarz. This applies also to subprobability densities with arbitrary conditional probability kernels at zero marginal mass. Summing over coordinates proves (1).

**Comparable likelihoods.** Write $f=f_G,\ g=f_H$. For arbitrary priors and each fixed $K>1$, there exists $\epsilon_0(d,K)>0$ such that for $0<\epsilon\le\epsilon_0(d,K)$,
$$
 \int_{\{f\le K g\}} \|m_G-m_H\|^2f
 \ \le\ C_{d,K}\epsilon^2 L(\log L)^2,\qquad h(f,g)\le\epsilon.        \tag{3}
$$
Introduce $U=X+W$ with an independent standard normal $W$. Denote the joint laws of $(X,U)$ by $F,J$. Their Hellinger distance is unchanged; the extra observation leaves the posterior given $X$ unchanged. In each joint law discard the latent event $\|\Theta-U\|>R$ to obtain subdensities $F',J'$. Both lose mass $\eta=\Pr(\|Z+W\|>R)$. In either truncated experiment denote the posterior mean by $m'$, taking $U$ when the likelihood vanishes. Its distance to $U$ is at most $R$. For each of the original two joint laws,
$$
 E\|m-m'\|^2\le E[(\|\Theta-U\|+R)^2\mathbf1_{\|\Theta-U\|>R}]
 \le C_d e^{-cR^2}.
$$
The first inequality follows by conditioning $(\Theta-m')\mathbf1_{\|\Theta-U\|>R}$ on $(X,U)$ and using Jensen. This conditional expectation exists for every prior because the discarded displacement is bounded in norm by $\|\Theta-U\|+R$, which has a finite second moment. The Gaussian tail in the last expression is independent of the prior. On $f\le Kg$ the second posterior error is integrated at a cost at most $K$ times this bound. For the difference of the two truncated means, replacing the integration measure $F$ by $F'$ costs at most $4R^2\eta$, and one can then discard the likelihood-ratio restriction.

Condition on $U=u$ in the truncated experiments. Completing the square shows that $\sqrt2(X-u)$ observes $(\Theta-u)/\sqrt2$ in unit Gaussian noise, with a conditional prior supported in the ball of radius $R/\sqrt2$. Hence (1) applies, with a factor two for the squared loss when returning to $\Theta$. At zero marginal mass choose the point prior at $u$ for $\Theta$. Use (2) and
$$
 h(F',J')\le h(F,J)+2\sqrt\eta
$$
by the triangle inequality and domination of the truncated laws. Taking $R^2=C_d L$ and then $k=\lceil C' R^2\rceil$ with $C'$ large makes the Gaussian tail (including the polynomial factors) and $e(k,R)$ at most $O(e^{-2L})$. This proves (3).

## Rare observations and the heavier tails

On $A=\{f>K g\}$ the true probability $a$ is at most $\epsilon^2/(1-K^{-1/2})^2$. Each prior class in the theorem puts at least half its mass in the closed ball about zero of radius $r_0$. One may use $s(\log 4)^{1/\alpha}$ for the exponential class and $2^{1/p}B$ for the moment class. The wrong score satisfies
$$
 \|m_H(x)-x\|\le\sqrt{(\|x\|+r_0)^2+2\log2}\le\|x\|+C .
$$
Indeed posterior relative entropy with respect to $H$ is nonnegative, giving
$E[\|\Theta-x\|^2|x]\le-2\log\int e^{-\|\theta-x\|^2/2}dH(\theta)$.
This is the multivariate form of the score estimate in Chen–Wu, Lemma 15. Under the true law $m_G(X)-X=-E[Z|X]$. Consequently
$$
 \|(m_G-m_H)\mathbf1_A\|_{L^2(f)}
 \le \|\Theta\mathbf1_A\|_2+2\|Z\mathbf1_A\|_2+C\sqrt a,\qquad
 \|Z\mathbf1_A\|_2=O_d(\sqrt{a\log(e/a)}).                          \tag{4}
$$
Here the latent variables on the right use the true joint law; event $A$ can depend on the noise. The Gaussian estimate follows by integrating the minimum of $a$ and the Gaussian tail bound for $\|Z\|^2$.

For $p\ge2$, Hölder gives $\|\Theta\mathbf1_A\|_2\le B a^{1/2-1/p}$, also for $p=2$ by the unconditional moment bound. For the exponential class put $t=s(\log(2/a))^{1/\alpha}$. Integration of the minimum of $a$ and $2e^{-(u/s)^\alpha}$ gives
$$
 E[\|\Theta\|^2\mathbf1_A]\le a t^2+4\int_t^\infty u e^{-(u/s)^\alpha}du
      =a t^2(1+O_\alpha(1/\log(2/a))).
$$
The error follows by changing variable to $(u/s)^\alpha$ and integrating the exponential tail against a fixed power. For $0<\alpha<2$ the noise term in (4) is of smaller order, as is (3) for each fixed $K$. The same holds for every finite $p\ge2$. The tail envelopes above increase with $a$ for small $a$. First take the upper limit at fixed $K$, then let $K\to\infty$. This gives the stated leading constants. For $\alpha=2$, (4) costs only $O_{d,s,K}(\epsilon^2L)$; (3) gives the upper half of the critical result for every $d$.

For the matching lower bounds take $H=\delta_0$, $G=(1-\eta)\delta_0+\eta\delta_b$ on a line. This is the example from Chen–Wu, Proposition 16. Its latent squared Hellinger distance is $2(1-\sqrt{1-\eta})$; choose $\eta=\epsilon^2-\epsilon^4/4$. Marginalization contracts that distance. Since $m_H=0$, Pythagoras gives $\mathcal R=E\Theta^2-E(\Theta-m_G)^2$. The threshold estimator $b\mathbf1_{X\ge b/2}$ shows $\mathcal R\ge b^2(\eta-e^{-b^2/8})$. For moment classes choose $b=B\eta^{-1/p}$. For $p<2$ let $\eta$ tend to zero below the allowed radius. For the exponential class choose $b=s(\log(1+1/\eta))^{1/\alpha}$, which uses exactly the allowed exponential moment. For $\alpha<2$, $b^2/\log(1/\eta)\to\infty$, giving the claimed equivalent.

## Lighter tails

For $\alpha>2$, each posterior satisfies
$$
 \|m_H(x)\|\le C_{s,\alpha}(1+\|x\|^{1/(\alpha-1)}).
$$
To see this, write its likelihood tilt as $e^{x\cdot\theta-\|\theta\|^2/2}$; the normalizer is at least $\tfrac12 e^{-r_0\|x\|-r_0^2/2}$. For $\|\theta\|>t=C(1+\|x\|^{1/(\alpha-1)})$, choose $C$ so that
$\log(2\|\theta\|)+\|x\|\|\theta\|+r_0\|x\|+r_0^2/2\le(\|\theta\|/s)^\alpha$. The contribution of these $\theta$ to the posterior first absolute moment is at most two, and the rest is at most $t$. The marginal of $X$ has a Gaussian tail envelope under either prior by the triangle inequality. On $f>2g$ the observation therefore contributes $O(\epsilon^2 L^{1/(\alpha-1)})$ to regret by tail integration as in (4). This is $o(\epsilon^2 L/\log L)$.

On $f\le2g$, truncate both priors to $\|\theta\|\le R=s(C L)^{1/\alpha}$. The discarded probability and $E[(\|\Theta\|+R)^2\mathbf1_{\|\Theta\|>R}]$ are $O(e^{-2L})$ for $C$ large. The same conditional Jensen and subprobability comparison as in the proof of (3), now with fixed center zero and no extra observation, bounds this contribution by $C_d A(k,R)[\epsilon^2+e^{-2L}+e(k,R)]+O(e^{-2L})$. Use (2) with trivial conditioning to normalize the truncated measures when applying (1). Take $k=\lceil C' L/\log L\rceil$; then $\log(k/(C_1 R^2))=(1-2/\alpha+o(1))\log L$. With $C'$ large the error is at most $e^{-2L}$, and $R^2\log^2(2k)=o(k)$. This proves the last exponential-class upper bound.

For completeness the following compact examples give its lower bound for every prescribed small radius, including arbitrarily small fixed $s$. Put $k=\lfloor c L/\log L\rfloor,\ h_0=k^{-3}$, and define
$$
 U(x)=\sum_{j=0}^k c_j e^{jh_0 x-(jh_0)^2/2},\qquad
 c_j=(-1)^{k-j}\binom{k}{j}/(h_0^k\sqrt{k!}).
$$
For $n<k$ the moments $m_n=\sum c_j(jh_0)^n$ vanish, and $m_k=\sqrt{k!}$. At $n=k+\ell$, averaging the $k$-th derivative of the monomial over the finite-difference cube gives
$$
 |m_{k+\ell}|\le (k+\ell)!(kh_0)^\ell/(\ell!\sqrt{k!}).
$$
By Hermite orthogonality, $\int U^2\phi=\sum m_n^2/n!\le\sum_{\ell\ge0}\binom{k+\ell}{\ell}(kh_0)^{2\ell}\le2$ for large $k$, whereas $\int(U')^2\phi\ge k$ by the first nonzero term. Write $U=U_+-U_-$ by coefficient signs, and take normalized densities proportional to $\phi(1+aU_\pm)$ with $a=c_0\epsilon$ for small absolute $c_0$. Their Hellinger distance is at most $\epsilon$ by the same normalization estimate as above.

The coefficient sum is at most $e^{Ck\log k}$. Since all means lie in $[0,k^{-2}]$, $|U'|\le e^{Ck\log k+|x|/k^2}$; hence $\int_{|x|>k}(U')^2\phi=o(1)$. Inside this interval, the functions $U_\pm$ and their first derivatives have size at most $2e^{Ck\log k}$. Taking $c>0$ small gives $a e^{2Ck\log k}=o(1)$, so the difference of the log derivatives equals $a(U'+o(1))$ uniformly there. The true normalized density dominates $(1-o(1))\phi$, since its added mass tends to zero. Thus $\mathcal R\gtrsim\epsilon^2 k$. Shrinking support ensures both priors are in $\mathcal C_\alpha(s)$ eventually for any fixed $s,\alpha>0$.

## Verification and scope

The scripts check exact polynomial Gram matrices, Gaussian crossing identities, finite differences, and the Hellinger normalization, with negative controls. The proofs address the deterministic comparison of two posterior means. Estimator-specific sample-size regret, in-sample dependence, and Poisson observations require separate arguments. The [source notes](sources.md) locate the results used and the [review record](audit.md) describes the independent checks. From this directory run

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~
