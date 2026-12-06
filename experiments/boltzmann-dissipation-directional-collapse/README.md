# Strong velocity compactness and the entropy cost of directional collapse

For the three-dimensional elastic Boltzmann collision operator with a non-cutoff angular kernel, squeezing a velocity distribution towards a plane costs at least order $\lambda^{-s}$ in entropy production, where $\lambda$ is its smallest covariance eigenvalue and $s$ is the angular singularity exponent. The constant requires a positive fraction of velocity pairs separated at a fixed finite scale. The estimate uses no upper bound on the entropy of the distribution. A family of smooth positive densities attains the power when $-3<\gamma\le1$ and $\gamma+2s>-2$, including Maxwell molecules and hard potentials. Applied at each space-time point, the estimate bounds the space-time cost of directional collapse by the global entropy budget.

## Reusable core & next barrier

On a chordal annulus of the collision sphere, a fixed fraction of azimuths sends two separated velocities out of any slab much thinner than their transverse displacement. Reversing these collisions bounds the return flux by the mass outside the slab. Comparing the two fluxes in the entropy production gives both an inverse-power cost in the slab width and a logarithm in the exterior mass. The argument localizes in velocity, permits arbitrary slab orientation at each point, and supplies the tube nonconcentration hypothesis of Gressman–Strain.

For hard and soft potentials this yields an instantaneous compactness alternative. A sequence of probability densities with bounded entropy production that converges narrowly to a non-Dirac probability converges strongly in $L^1_v$, even without a moment bound. A sequence of cold Maxwellians shows exactly where this fails. With only a space-time integral of the production, Corollary 5 upgrades narrow convergence of the velocity measures in measure to strong space-time-velocity convergence away from monokinetic fibers, provided the mass densities are uniformly integrable. The space-time entropy inequality controls an integral of the production. Turning that integral into control at every potential singular point, and preventing local mass or energy from concentrating in space, remain open steps towards classical large-data regularity.

## The shell and slab estimate

Use unnormalised surface area $d\sigma$ on $S^2$. Write $r=|v-w|$, $k=(v-w)/r$, $V=(v+w)/2$, $v'=V+r\sigma/2$, $w'=V-r\sigma/2$. Put $h=|\sigma-k|$ and $\theta=\arccos(k\cdot\sigma)$. For a probability density $g$ on velocity space let $F=g(v)g(w)$, $F'=g(v')g(w')$ and
\[
 D_B(g)=\tfrac14\int B(r,k\cdot\sigma)(F-F')\log(F/F')\,dv\,dw\,d\sigma.
\]
Use the nonnegative extended-value convention, including value zero if both products vanish. Assume $B=r^\gamma b(\cos\theta)$ with $b\ge0$ and $b\ge b_0 h^{-2-2s}$ when $0<h\le h_0$, where $b_0>0$, $0<s<1$ and $0<h_0\le1/2$. Only this lower bound enters the next theorem. In particular any real $\gamma$ is allowed on the separated shell.

**Theorem 1.** Fix a ball $B_R$ and $0<a<2R$. Suppose independent draws $v,w$ from $g$ satisfy
\[
 \Pr(v,w\in B_R,\ r\ge a)\ \ge\ \eta>0 .
\]
Let $\Phi_*=\min(a^\gamma,(2R)^\gamma)$ and let $S=\{|v\cdot e-d|\le\delta\}$ be any affine slab, with $|e|=1$. Write $q=\int_{B_{2R}\setminus S}g$, using concentric balls. If $H=16\delta/a>0$, $2H\le h_0$, and $q\le\eta/48$, then
\[
 D_B(g)\ \ge\ c_s b_0\Phi_*\,H^{-2s}\eta\log\frac{\eta}{8q},
 \qquad c_s=\frac{3\pi}{32}\,2^{-2-2s}. \tag{1}
\]
The right side is infinite when $q=0$.

**Proof.** Average $\sigma$ uniformly on $H\le h\le2H$, with law $P_k$. Its area is $3\pi H^2$ since $d\sigma=h\,dh\,d\phi$. If both velocities are in $S$ and $r\ge a$, then $|k\cdot e|\le 2\delta/r\le h/8$. Resolve the azimuth about $k$ using the projection of $e$ onto $k^\perp$ as the zero direction. The component of $\sigma$ along $e$ is
\[
 (1-h^2/2)(k\cdot e)
 +h\sqrt{1-h^2/4}\sqrt{1-(k\cdot e)^2}\cos\phi .
\]
Choose the third of azimuths where $\cos\phi$ has the sign of $k\cdot e$ and $|\cos\phi|\ge1/2$ (choose the positive sign at zero). The second term has magnitude greater than $h/3$ because $h\le1/2$ and $|k\cdot e|\le1/16$. Thus $r|\sigma\cdot e|>2\delta$ and at least one outgoing velocity lies outside $S$. Both lie in $B_{2R}$ by energy conservation relative to the ball center.

In $dv\,dw\,P_k(d\sigma)$ restrict to the event $E$ of incoming velocities in $B_R\cap S$, $r\ge a$, and these good azimuths. Set $p=\int_E F$ and $u=\int_E F'$. Discarding a bad incoming endpoint costs at most $2q$, so $p\ge(\eta-2q)/3\ge\eta/4$. The map $(V,r,k,\sigma)\mapsto(V,r,\sigma,k)$ preserves the measure since it is a constant multiple of $dV\,r^2dr\,dk\,d\sigma$ on the symmetric annulus. Reversing $E$ and discarding restrictions gives $u\le2q$. Jensen's inequality for the two relative entropies (the log-sum inequality) gives $\int_E(F-F')\log(F/F')\ge(p-u)\log(p/u)$. Here $p-u\ge\eta/8$ and $p/u\ge\eta/(8q)$. The pointwise lower bound for $B$ times the annulus area and the factor $1/4$ gives (1). All restrictions are made on the nonnegative integrand before using Jensen's inequality.

In fact both outgoing velocities escape on $E$. The midpoint is in $S$, while $r|\sigma\cdot e|/2>rh/6\ge 8\delta/3$. Independence after reversal therefore gives $u\le q^2$ and permits $\log(\eta/(4q^2))$ in (1).

## Directional temperature and the space-time estimate

Let $\lambda(g)$ be the least eigenvalue of the covariance of a probability density with finite second moment. For the corresponding unit eigenvector choose the slab centered at the mean and take $\delta^2=48\lambda/\eta$. Chebyshev's inequality gives $q\le\eta/48$. Define
\[
 L=\frac{\eta}{48}\left(\frac{a h_0}{32}\right)^2 .
\]
Whenever $\lambda\le L$, (1) yields
\[
 D_B(g)\ \ge\ K\,\lambda^{-s},\qquad
 K=c_s b_0\Phi_*\,\eta\log(6)
              \left(\frac{\eta a^2}{48\cdot16^2}\right)^s. \tag{2}
\]
Another direct localization of (2) uses $\inf_{e,d}\int_{B_{2R}}(v\cdot e-d)^2g(v)\,dv$ with $|e|=1$ in place of the global covariance eigenvalue. The minimizing offset is the mean projection in the ball and a minimizing direction exists by compactness. The same Chebyshev bound applies without a second moment outside $B_{2R}$.

With a density of positive mass every directional variance is positive. Two independently occupied velocity balls a positive distance apart already give a shell as in Theorem 1. A positive lower bound on the trace of the covariance gives a uniform shell if the squared speeds are uniformly integrable. Indeed the mean of $|v-w|^2$ is twice the covariance trace. Truncate the two endpoints to a fixed ball using uniform integrability and independence, and then discard $r<a$ with cost at most $a^2$. The remaining expectation is at most $(2R)^2$ times the shell probability.

**Corollary 2.** For a spatially inhomogeneous solution $f$ with total entropy-production budget $\int D_B(f(t,x,\cdot))\,dx\,dt\le\mathcal H$, let $\rho=\int f\,dv$, $g=f/\rho$ where $\rho>0$. On the measurable set $A$ where $\rho>0$, $g$ has finite second moment, the shell condition holds for a fixed ball and fixed $a,\eta$, and $\lambda(g)\le L$,
\[
 \int_A \rho^2\lambda(g)^{-s}\,dx\,dt\ \le\ \mathcal H/K . \tag{3}
\]
This follows from (2) and $D_B(\rho g)=\rho^2D_B(g)$. For example, if a solution on a spatial torus satisfies the relative entropy inequality $H(f(T)\mid M)+\int_0^T\int D_B(f)\,dx\,dt\le H(f(0)\mid M)$ for a fixed global Maxwellian $M$, one may take $\mathcal H=H(f(0)\mid M)$ since relative entropy is nonnegative. Here $H(f\mid M)=\int(f\log(f/M)-f+M)\,dx\,dv$. No pointwise hydrodynamic estimate and no smallness of the data enter (3). The factor $\rho^2$ and the localization to small $\lambda$ allow (3) even when $\rho^2$ has no independent space-time bound.

## Matching upper bound for compression to a plane

**Proposition 3.** Assume the angular lower bound of Theorem 1. Suppose $-3<\gamma\le1$, $\gamma+2s>-2$, and $\sin\theta\,b(\cos\theta)\le C\theta^{-1-2s}$ on $0<\theta\le\pi/2$, with the kernel supported on this hemisphere. There are smooth positive probability densities with uniform second moments and fixed shell parameters such that $\lambda\downarrow0$ and $D_B(g)\asymp\lambda^{-s}$.

Let $A_\epsilon=\operatorname{diag}(1,1,\epsilon^{-1})$ and $g_\epsilon(v)=c\,\epsilon^{-1}(1+|A_\epsilon v|^2)^{-8}$ for $0<\epsilon\le1$. This is the pushforward of $g_1$ by $A_\epsilon^{-1}$. Its smallest variance is $\epsilon^2\lambda(g_1)$. Two small balls in the original variables centered at $(\pm1,0,0)$ retain fixed masses, bounded speeds, and positive horizontal separation after compression. All moments needed below are bounded uniformly, by comparison with $g_1$.

First truncate the angular integral away from zero and write $\Delta=\log F-\log F'$. For positive products, $|F-F'|\le(F+F')|\Delta|$. With pre/post symmetry this gives $D_B(g_\epsilon)\le\tfrac12\int FB\Delta^2$. The inequality $\langle z+y\rangle\le\langle z\rangle(1+|y|)$, used also with $-y$, bounds $|\Delta|$ by $C\log(1+r\theta/\epsilon)$, since $|A_\epsilon(v'-v)|\le r\theta/(2\epsilon)$ and the second particle has the opposite displacement. The substitution $z=r\theta/\epsilon$ yields
\[
 \int_0^{\pi/2}\theta^{-1-2s}\log^2(1+r\theta/\epsilon)\,d\theta
 \le (r/\epsilon)^{2s}\int_0^\infty z^{-1-2s}\log^2(1+z)\,dz .
\]
The last integral is finite for $0<s<1$. Thus it suffices to bound the expectation of $r^{\gamma+2s}$ under $g_\epsilon\otimes g_\epsilon$. For nonnegative exponent this follows from the uniform moments. For $-2<\gamma+2s<0$, let $u$ be the horizontal projection of $v-w$. Its density is uniformly bounded since the one-particle horizontal marginal is fixed, bounded and integrable. On $r<1$ use $r^{\gamma+2s}\le |u|^{\gamma+2s}$ and integrate on the two-dimensional unit disk. Monotone convergence in the original nonnegative production removes the cutoff. For sufficiently small $\epsilon$, the variance is below $L$ in (2), which gives the matching lower bound. Sharpness here concerns instantaneous distributions. Realizing this compression along a solution is a separate dynamical question.

## Strong compactness for tight velocity laws

**Theorem 4.** Let $-3<\gamma\le1$, $0<s<1$, and assume the standard two-sided power law $\sin\theta\,b(\cos\theta)\asymp\theta^{-1-2s}$ on the forward hemisphere, with zero kernel on the other hemisphere. Suppose probability densities $g_j$ have uniformly bounded $D_B(g_j)$ and $g_j\,dv$ converges narrowly to a probability measure $\mu$. If $\mu$ is not a point mass, then $\mu=g\,dv$, $g_j\to g$ strongly in $L^1(\mathbb R^3)$, and $\sqrt{g_j}$ is bounded in $H^s_{\rm loc}$ on a tail. No uniform moment or entropy hypothesis is required. If the sequence also has a uniformly bounded moment of any fixed positive order, it is bounded in $L^{1+\varepsilon}(\mathbb R^3)$ on that tail for some $\varepsilon>0$, so its positive entropy is bounded.

**Uniform estimate used in Theorem 4.** Take velocity balls centered at the origin in this section. For a single probability $g$ with fixed shell data $(R,a,\eta)$ and $D_B(g)\le D_0$, set $\alpha=\max(0,\gamma)$ and $m=\max(\alpha-\gamma,\alpha+2s)$. For $L\ge1$ there is a cutoff $\chi_L$ equal to one on $B_L$ such that
\[
 \|\chi_L\sqrt g\|_{H^s}^2\le C(1+L)^m.
\]
Here $C$ depends only on the shell data, $D_0$ and the kernel. The next two steps prove this estimate for all such $g$. We use the range $-3<\gamma\le1$ to state the result for the usual physical class of kinetic factors.

**Obtaining a fixed amount of mass outside every tube.** Two separated open balls of positive $\mu$-mass supply uniform shell parameters on a tail by narrow convergence. Take $B_R$ centered at zero and fix $\delta>0$ with $32\delta/a\le h_0$, also $\delta<R$. By (1), if $D_B(g_j)\le D_0$, then
\[
 \int_{B_{2R}\setminus S}g_j\ \ge\
 \min\left(\eta/48,\;(\eta/8)
     \exp\left[-D_0 H^{2s}/(c_s b_0\Phi_*\eta)\right]\right)
\]
for every slab of half-width $\delta$. Every tube of radius $\delta$ about an affine line fits inside one such slab. Thus $G_j=\mathbf1_{B_{2R}}g_j$ satisfies the tube condition (9) of Gressman–Strain uniformly. Specifically, for the pure-power kernel $r^\alpha b_s$ below, their (11) bounds $N_{G_j,r^\alpha}(u)$ below by $C\kappa^2\|u\|_{\dot N^{s,\alpha}}^2/\|G_j\|_1$, where $\kappa$ is the uniform mass outside each tube and $C$ depends only on the tube geometry, dimension and kernel. [Gressman–Strain, §§1 and 4](https://arxiv.org/pdf/1007.1276)

**Localizing the collision form.** Set $\alpha=\max(0,\gamma)$ and $\sin\theta\, b_s(\cos\theta)=\theta^{-1-2s}$ on the forward hemisphere, zero elsewhere. Fix $L\ge1$. Choose $M=4(2L+2R+1)$ and a smooth cutoff $\xi$ on $[0,\infty)$ equal to one on $[0,1]$, zero on $[2,\infty)$ and taking values in $[0,1]$. Use the auxiliary factor $\psi(r)=r^\alpha\xi(r/M)$, with $r^0=1$. Define
\[
 N_{g,\psi}(u)=\tfrac12\int \psi(r)b_s\,g(w)(u(v')-u(v))^2\,dv\,dw\,d\sigma .
\]
Then uniformly for $g=g_j$,
\[
 2N_{g,\psi}(\sqrt g)\le C M^{\alpha-\gamma}D_B(g)+C M^\alpha. \tag{4}
\]
Indeed $\psi b_s\le C M^{\alpha-\gamma}B$. Cut off angles below $\tau>0$. Pre/post and endpoint interchange give the corresponding production as $\int \psi b_s g(w)g(v)\log(g(v)/g(v'))$ with this cutoff. Apply $A\log(A/B)-A+B\ge(\sqrt A-\sqrt B)^2$. The additive remainder is $\int \psi b_s g(w)(g(v')-g(v))$. At fixed $w,r,\theta$, integrating over $k$ and azimuth makes the direction of $v'-w$ uniform, and $|v'-w|=r c$ for $c=\cos(\theta/2)$. The substitution $r\mapsto rc$ in the gain integral expresses the remainder as
\[
 2\pi\iint gg_*\int_\tau^{\pi/2}\theta^{-1-2s}
       \left[c^{-3}\psi(r/c)-\psi(r)\right]\,d\theta\,dv\,dw ,
 \qquad g_*=g(w).
\]
Here $\|\psi\|_\infty+\sup_{r>0}|r\psi'(r)|\le C M^\alpha$, so the bracket is bounded in absolute value by $C M^\alpha\theta^2$, using $|\log c|\le C\theta^2$. The angular integral is uniformly finite. At positive cutoff the gain integral is finite by the same substitution, which bounds the negative part of the single logarithm via $A\log^-(A/B)\le B$. Thus the splitting is valid with zeros or infinite positive integrals as well. Let $\tau\downarrow0$ by monotone convergence of the nonnegative form. This proves (4) without a singular convolution error for soft potentials.

Put $\chi_L(v)=\xi(|v|/L)$. For the pure-power form $N_{G_j,r^\alpha}(\chi_L\sqrt{g_j})$, expand the difference as
\[
 \chi_L(v')(\sqrt{g_j(v')}-\sqrt{g_j(v)})
     +\sqrt{g_j(v)}(\chi_L(v')-\chi_L(v)).
\]
In either nonzero term $|w|\le2R$ and at least one tagged endpoint $v$ or $v'$ is in $B_{2L}$. The identity $|v'-w|=r\cos(\theta/2)\ge r/\sqrt2$ gives $r\le M$. The first term squared is controlled by (4), since $\psi=r^\alpha$ here. For the second use $|\chi_L(v')-\chi_L(v)|\le C r\theta/L$ and integrate $\theta^{1-2s}$. The cost is at most $C M^{\alpha+2}/L^2\le C_R M^\alpha$, using unit mass. The square of the sum costs a further factor of two.

By Gressman–Strain (11) this bounds the homogeneous anisotropic seminorm squared of $\chi_L\sqrt{g_j}$ for exponent $\alpha$, with a coercivity constant depending on the fixed tube data and independent of $L,j$. For a measurable test function of finite form energy, the same (11) follows from the positive-integral proof in their §4. In (42)–(49) they compare nonnegative integrals of squared differences using the pointwise inequality (43) and changes of variables, (54)–(56) sum them by Tonelli, and the final enlargement of the distance cutoff uses (43) again. These steps require no initial Sobolev regularity. Adding the weighted $L^2$ term in (6) costs at most $C M^{\alpha+2s}$. Their comparison (13) bounds $\int\langle v\rangle^\alpha |(I-\Delta_v)^{s/2}u|^2$ by a constant times the squared inhomogeneous anisotropic norm. Since $\alpha\ge0$, this now bounds its unweighted $H^s$ norm squared by $C(1+L)^m$, where $m=\max(\alpha-\gamma,\alpha+2s)$ and $C$ may depend on the fixed shell, kernel, and $D_0$. Their assumption (8) controls weighted convolutions of the background density for the upper form estimates. Applying (11) to $G_j$ avoids any such convolution bound for the original $g_j$. The local Sobolev bounds and Rellich compactness give local $L^1$ compactness of $g_j$ by Cauchy–Schwarz applied to differences of squares. Narrow convergence to a probability gives uniform tightness, so this is global $L^1$ compactness. Uniqueness of the narrow limit identifies every subsequential strong limit and yields convergence of the entire sequence. [Gressman–Strain, (6), (9), (11) and (13)](https://arxiv.org/pdf/1007.1276)

**Global integrability from a moment.** With $p=3/(3-2s)$, Sobolev embedding gives $\|g_j\|_{L^p(B_L)}\le C(1+L)^m$. Summing over dyadic shells yields $\int\langle v\rangle^{-N}g_j^p\le C_N$ for $N>mp$, where $\langle v\rangle=(1+|v|^2)^{1/2}$. Given a uniform moment of order $\ell>0$, take $\beta=\ell/(\ell+N)$. Hölder's inequality with weights $-N$ and $\ell$ gives a bound on $\int g_j^{1+\beta(p-1)}$ and hence on $\int g_j\log^+g_j$. This concludes the proof.

Isotropic Maxwellians with temperature tending to zero have zero production by conservation of pair energy and momentum. They converge narrowly to a point mass and have no strongly convergent $L^1$ subsequence.

**Consequence for classical estimates.** In the periodic strong-solution setting of Imbert–Silvestre, suppose $-3<\gamma\le1$, $0\le\gamma+2s\le2$, and the kernel satisfies both sets of assumptions. Uniform positive lower and finite upper mass bounds, an energy upper bound, a fixed velocity ball and scale with uniform pair separation probability, and a pointwise upper bound on $D_B(f(t,x,\cdot))$ give their hydrodynamic entropy bound. The entropy production is invariant under folding the angular kernel onto the forward hemisphere, since replacing $\sigma$ by $-\sigma$ interchanges $v'$ and $w'$. The uniform estimate in Theorem 4 and its moment interpolation apply to $f/\rho$ with the same constants at every point, and $\int f\log f=\rho\log\rho+\rho\int g\log g$. Their Theorem 1.2 then supplies its positive-time weighted derivative estimates, with its initial-decay dependence for $\gamma\le0$. This implication requires pointwise production control. The estimate (3) gives only an integral. [Imbert–Silvestre, Assumption 1.1 and Theorem 1.2](https://arxiv.org/pdf/1909.12729)

## A space-time compactness consequence

**Corollary 5.** Let $Z$ be a finite-measure space-time region. Suppose the jointly measurable functions $f_j(z,v)\ge0$ have uniformly integrable mass densities $\rho_j(z)=\int f_j(z,v)\,dv$ on $Z$, and $\sup_j\int_Z D_B(f_j(z,\cdot))\,dz\le\mathcal H<\infty$ for a collision kernel as in Theorem 4. Suppose the finite measures $f_j(z,\cdot)\,dv$ converge in measure in $z$ to a measurable family $\mu_z$ of finite nonnegative Borel measures in the narrow topology (metrized by the bounded-Lipschitz distance, including the constant test function). Let $E$ consist of the $z$ where $\mu_z$ is zero or is not a positive multiple of one Dirac mass. Then $\mu_z=f(z,v)\,dv$ almost everywhere on $E$ and
\[
 \int_E\int_{\mathbb R^3}|f_j(z,v)-f(z,v)|\,dv\,dz\ \longrightarrow\ 0 .
\]
On any positive-measure set where the limit is a nonzero point mass, convergence in this norm to a velocity density is impossible. Thus loss of strong convergence under these hypotheses is confined to the monokinetic part of the limit.

**Proof.** The set $E$ is the union of $\{\rho=0\}$, where $\rho(z)=\mu_z(\mathbb R^3)$, and the countable union over disjoint rational open balls $B_1,B_2$ of the sets where both $\mu_z(B_i)$ are positive. Define $f$ on $E$ by the limsup of $\mu_z(B(v,1/k))/|B(v,1/k)|$, assigning zero to infinite values. Integrating the Borel function $\mathbf1_{|v-w|<1/k}$ against the measure kernel in $w$ gives a jointly measurable function of $(z,v)$. Thus $f$ is measurable and depends only on $\mu$.

From any subsequence extract a further one with narrow convergence almost everywhere. Along it $\rho_j\to\rho$ almost everywhere, and $\rho$ is integrable by uniform integrability and Fatou. Fatou also gives $\liminf_jD_B(f_j(z,\cdot))<\infty$ almost everywhere. At each such point with $\rho>0$ in $E$, choose a point-dependent subsequence of bounded production. On a tail $\rho_j\ge\rho/2>0$. Since $D_B(f_j/\rho_j)=\rho_j^{-2}D_B(f_j)$, the normalized laws have bounded production and non-Dirac narrow limit $\mu_z/\rho$. Theorem 4 gives absolute continuity of $\mu_z$. At $\rho=0$ this is immediate. Lebesgue differentiation therefore identifies $f$ as the density almost everywhere on $E$.

Fix $0<M<\infty$. At each of the same points with positive mass, the indices with $D_B(f_j(z,\cdot))\le M$ either stop or form a subsequence along which the normalized laws converge in $L^1_v$ to $f(z,\cdot)/\rho$. Multiplying by $\rho_j$ gives convergence to $f(z,\cdot)$. At $\rho=0$ the full norm tends to zero. Consequently the error multiplied by the indicator of $D_B\le M$ tends to zero almost everywhere on $E$. The full norm error is bounded by $\rho_j+\rho$ and is uniformly integrable. Vitali's theorem gives convergence of the truncated error in $L^1(E)$. The complementary set has measure at most $\mathcal H/M$, so its contribution vanishes uniformly as $M\to\infty$. This proves the assertion along the extracted sequence, hence along the full sequence. On any positive-measure subset of the monokinetic set, strong convergence to a density would give a further subsequence with that density as its narrow limit almost everywhere there, contradicting uniqueness.

This corollary uses no bound on the entropy, energy, or production of individual velocity slices. Obtaining the assumed narrow convergence in measure from a particular evolution requires a separate argument for the velocity averages.

## Sources and checks

The primary-source comparisons, novelty search and independent mathematical review are in [the audit](audit.md). The two raw live searches are [the topic search](prior-work.md) and [the focused search](prior-concentration.md). The [exact verifier](verify.py) checks collision geometry on rational configurations and includes negative controls. A [radial integral check](check_cancellation.py) tests the Jacobian and dilation in (4) by exact polynomial quadrature. The continuum estimates and the compactness argument are proved above.
