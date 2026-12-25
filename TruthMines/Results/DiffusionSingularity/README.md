# Finite-time blowup for detailed-balanced reaction diffusion

[The Lean theorem](Solution.lean) `detailed_balance_blowup` (specified as `Claim.detailed_balance_blowup` in [Statement.lean](Statement.lean)) gives a negative answer to the unrestricted deterministic global classical existence question for complex-balanced mass-action systems. A finite system on the interval $(-\pi,\pi)$ has 14 species, positive constant diffusivities varying across species, reversible reactions of one finite order and a common strictly positive detailed-balance point. The initial functions are smooth, strictly positive, and compatible with the zero-flux conditions. A smooth positive solution blows up at the center at time $1/16$. **No classical solution with those initial data exists on a longer time interval**, even if the competitor can change sign.

## Question and scope

[Agresti, Kniely and Tang, introduction](https://arxiv.org/abs/2608.13332) describe the deterministic high-growth problem and distinguish mass dissipation alone from genuine reaction kinetics. Their regularization theorem uses transport noise and further hypotheses. [Pierre and Schmitt](https://doi.org/10.3934/dcds.2022039) construct blowup for mass-dissipative nonlinearities. The issue here is to realize the singular profile using *positive constant mass-action rates* with a common detailed-balance point.

In one dimension [Tang](https://arxiv.org/abs/1702.07003) proves a global result with entropy dissipation through cubic growth, and [Yang, Kostianko, Sun, Tang and Zelik](https://arxiv.org/abs/2205.02498) treat growth slightly above cubic with mass dissipation. The construction uses very high order. The proof gives existence with no attempt to minimize it. It makes no exclusion of boundary equilibria. [Classwise permanence](https://github.com/openai/math/blob/main/lean/docs/149.md) concerns spatially homogeneous dynamics. [A boundary barrier for conservative complex-balanced reaction-diffusion systems](https://hexagonmath.org/pdf/2612.01565v1) concerns convergence of renormalized solutions. Finite-time loss of classical regularity is compatible with those results.

## What is checked

* [Kinetics](Kinetics.lean) represents a complex by a list of indices, with multiplicity equal to the count of each index. A reversible pair with lists $l,r$ contributes $(k_+u^l-k_-u^r)(r-l)$. The monomial is a product over the list. Repeated pairs simply add their contributions. Source and target have the same length, so every pair conserves total mass.
* [Balance](Balance.lean) sums incoming and outgoing fluxes at each multiplicity vector. Detailed balance at $e>0$ means $k_+e^l=k_-e^r$ separately for each pair. The theorem includes complex balance, strict positivity of both rates and removal of any zero stoichiometric vector.
* [Statement](Statement.lean) imposes joint continuity up to the initial time and spatial endpoints, one-sided zero Neumann derivatives for positive times and the component equations $\partial_t u_i=d_i\partial_{xx}u_i+R_i(u)$ in the interior. All required derivatives must exist. The constructed solution has joint smoothness on an open neighborhood of every point before the singular time. Its initial functions are positive on a compact interval and hence bounded away from zero.

## The singular profile

Put $s=1/16-t$, $D=s+1-\cos x$, $Z=s/D$, $k=n+10^6$, $a=1/k$, $T=D^a$, and $Y=1/T$. Write $u_i=Y P_i(Z,D,T)$, with coefficients allowed to depend on $n$. The residual
$$
S_i=\frac{D}{Y}(\partial_t-d_i\partial_{xx})(Y P_i)
$$
is polynomial. [Calculus](Calculus.lean) uses two derivations, $D\partial_D$ at fixed $s$ and $D\partial_s$ at fixed $D$. [Differentiate](Differentiate.lean) proves their interpretation by the chain rule. If a homogeneous field $R$ of degree $k+1$ agrees with $S$ on $P$, then $R(YP)=Y^{k+1}S=(Y/D)S$ as required.

The key constraint is $\sum_i S_i=0$. Take $\theta=D^{1-a}(1-2Z)$ and prescribe
$$
\sum_i u_i=10^5(\theta_{xx}+8),\qquad
\sum_i d_i u_i=10^5(\theta_t+8).
$$
Writing $h=D(1-Z)$, $c=1-h$ and $b=(1-Z)(2-h)$, these two right sides divided by $10^5Y$ are
$$
c(1-a+2aZ)-ab(1-a+2(1+a)Z)+8T,\qquad 1+a-2aZ+8T.
$$
[Identities](Identities.lean) proves the corresponding compatibility identity with the variables still independent. After the other profiles are prescribed, [Fill](Fill.lean) solves these two linear equations for two profiles with diffusivities $1/100$ and $100$.

## Polynomial elimination with a uniform degree bound

Choosing $k$ first would leave a circular degree constraint. The needed polynomial multipliers depend on $a=1/k$, but the entire field has to fit in degree $k+1$. The argument constructs a **single finite expression tree** before specializing $n$.

This step adapts support control and the homogeneous lift in the [Alpöge–Anonymous–Claude proof suite](https://math.mit.edu/~drew/alpoge-anon-claude/). The relevant checked Lean arguments in the reading edition are [linearChangeWeights](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryPolynomials/W/WittFrameSubstitutionSupportBounds.lean) and [eliminationToCertificates](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryPolynomials/A/AuxiliaryPolynomialLevelReduction.lean). The adaptation uses ordinary total multiplicity as the weight, and a cone in place of linear span. Positivity of every multiplier has to survive elimination. The new ordered argument is proved here and uses no imported number-theoretic result.

[Certificates](Certificates.lean) assigns weight zero to nonnegative functions of the level $n$ and weight one to each profile. Adding expressions takes the maximum degree bound. Multiplication adds bounds. A monomial multiplier is realized by attaching the same list to both sides of an exchange. This preserves its stoichiometric vector and detailed balance. An anchor with profile one pads smaller degrees to any common larger degree. The predicate `Can` places the degree threshold *before* the quantifiers over the level and the final order. [Realization](Realization.lean) specializes the level only once that threshold is available.

## Obtaining positive multipliers

Partition the species into two groups with respective equilibrium entries $1$ and $1/\varepsilon$. Each group has an anchor of profile one and diffusivity one, denoted $A,B$ respectively. The second group also has two driving profiles, $2+Z$ and $16-11Z$, with diffusivities $12$ and $1$. Its net residual has a positive leading term

$$
1+(1-Z)(9-4Z-DZ(2Z-1))
$$

at $a=0$. [Totals](Totals.lean) certifies a lower bound of $1/2$ throughout a slightly enlarged region for every $n$. This leaves a transfer from $A$ to $B$ of $1/100$ for each of the twelve other species, plus a nonnegative remainder.

For a profile $X$ bounded above and strictly away from zero in the cone, let $H$ be its group's anchor and $j$ its index. Use the two exchanges

$$
A+M H \rightleftarrows B+M j,\qquad A+M j \rightleftarrows B+M H
$$

with forward rate one and reverse rate $\varepsilon$. The normalized fluxes are $U=1-\varepsilon X^M$ and $V=X^M-\varepsilon$, so $U+\varepsilon V=1-\varepsilon^2$. For fixed $M$ and sufficiently small $\varepsilon>0$, a geometric truncation supplies a nonnegative polynomial $q$ with $1\le qV\le2$. For $s=\pm1$ the multipliers
$$
p=(qV+s)/(1-\varepsilon^2),\qquad r=(qU-s\varepsilon)/(1-\varepsilon^2)
$$
are certified nonnegative and satisfy $pU-rV=s$, $pU+rV\le6$. Thus one can prescribe either sign of motion from $H$ to $j$ with anchor transfer at most $6/M$ per unit. Split the desired polynomial into a difference of bounded positive expressions and choose $M$ large. [Coupling](Coupling.lean) and [Budget](Budget.lean) check these steps. The remaining transfer uses the single exchange $A\rightleftarrows B$.

Eight more profiles, all in the first group, generate the inequalities used in the certificates. They have a common factor $10^{-12}$. With $u=65/64-Z$ their unscaled values are

$$
Z+1/64,\quad u,\quad u^2-10^{-12},\quad D+1/16,\quad 9/4-D,
\quad T+1/128,\quad 2-T,\quad T+1/64-D/4.
$$

These generators also need their own equations. [Selectors](Selectors.lean) treats profiles that can vanish at an artificial boundary by realizing a source minus a bounded multiple of the profile. For the first coordinate use diffusivity $512$ so that the extended drift points inward at $Z=-1/64$. For the quadratic guard the curvature term supplies a strictly positive intercept. To dominate the error, [Young](Young.lean) proves $100u\le 200/100001+5000000u^2$ for $0\le u\le2$ by finite geometric sums inside the cone. Completing a square would require positivity of the square of a signed expression, which the cone need not provide. [Guard](Guard.lean) collects all eight checks. [Synthesis](Synthesis.lean) combines the exchanges and verifies all components, including the two anchors.

## The endpoint

[Blowup](Blowup.lean) checks the classical solution with both Neumann conditions. At $x=0$ an anchor equals $(1/16-t)^{-1/k}$, which tends to infinity. To exclude a different solution with the same initial functions, [Unique](Unique.lean) takes the maximum of the componentwise sup norm of the difference divided by $e^{\lambda t}(1+x^2)$ on each compact time slab. A positive maximum gives a signed component in contact with a multiple of that barrier. The spatial derivative excludes both endpoints. In the interior the derivative inequalities contradict the PDE when $\lambda$ exceeds the Lipschitz bound along the solutions plus twice the largest diffusivity. This also covers contact at the final time of a slab. Uniqueness forces any longer solution to diverge at the same interior point, contradicting continuity.
