# The minimax cost in power of choosing the significance level post hoc

Consider a fixed-sample test between known, mutually absolutely continuous laws $P$ and $Q$. An analyst reports one e-value and allows a subsequent user to choose a significance level from a menu $A$. How closely can the resulting randomized tests match a Neyman–Pearson test tuned in advance to each level? In worst-case absolute power the exact cost is

$$
\frac14\left(1-\frac{\inf A}{\sup A}\right).
$$

For example, offering just the two levels $0.01$ and $0.05$ costs up to $0.20$ in rejection probability. Offering every intermediate level costs precisely the same in this minimax comparison. Menus with levels tending to zero cost exactly $1/4$.

## Reusable core & next barrier

Condition the alternative on the strongest $\sup A$ fraction of the null likelihood-ratio ranks. Pool its density over the strongest $\inf A$ fraction of the original ranks. The resulting score has null mean one. If the uncapped rejection probability is at most one almost everywhere, completing a square bounds the loss. If the uncapped probability exceeds one on a set of positive measure, the pooled interval contributes zero to the loss integral. Two levels approaching the endpoints give a matching lower bound on at most three observations. Composite nulls and alternatives present a further question because the likelihood-ratio ordering can depend on the pair of laws.

## The comparison

Let $A$ be any nonempty subset of $(0,1]$. For probability laws $P\sim Q$ on a common measurable space, write
$$
\beta(\alpha)=\sup_{0\leq\phi\leq1,\ \mathbb E_P\phi\leq\alpha}\mathbb E_Q\phi,\qquad
\pi_E(\alpha)=\mathbb E_Q\min(1,\alpha E).
$$
Here $\phi$ is a measurable conditional rejection probability. The oracle in $\beta$ may choose a different test for each fixed $\alpha$. The post-hoc procedure chooses one measurable $E\geq0$ with $\mathbb E_P E\leq1$, having seen the experiment and the menu but before observing the sample. Its conditional rejection probability is $\min(1,\alpha E)$. The reported *value* of $E$ depends on the observation.

This is the randomized post-hoc loss model with false-rejection loss $1/\alpha$. Indeed, whenever a family's measurable envelope $\sup_{\alpha\in A}\phi_\alpha/\alpha$ has null mean at most one, taking this envelope as $E$ weakly increases its power at every level. Conversely the canonical family of any e-variable obeys the envelope bound, including for a measurable level selected from the observation before drawing the rejection coin. The power comparison itself is at fixed levels. This uses the safety and representation framework of Chugg, Lardy, Ramdas and Grünwald, §§2–5. [Primary paper](https://arxiv.org/abs/2508.00770v3).

**Theorem.** Put $a=\inf A$, $b=\sup A$, $r=a/b$. Then
$$
\sup_{P\sim Q}\ \inf_{E\geq0,\ \mathbb E_PE\leq1}\
\sup_{\alpha\in A}\{\beta(\alpha)-\pi_E(\alpha)\}=\frac{1-r}{4}.
\tag{1}
$$
The outer supremum ranges over simple experiments. Restricting it to experiments on at most three observations, or instead to uniform nulls on $[0,1]$ with smooth strictly decreasing positive alternative densities, gives the same value. For each experiment the construction below gives one $E$ satisfying, simultaneously for $a\leq\alpha\leq b$, $\alpha>0$,
$$
0\leq \beta(\alpha)-\pi_E(\alpha)
\leq \frac{\beta(b)}4\max\{1-\alpha/b,\ 1-a/\alpha\}.
\tag{2}
$$
Whenever $a=0,b=1$, the construction gives $E=dQ/dP$ almost surely.

### Likelihood-ratio ranks

Write $R=dQ/dP$. Break ties with an auxiliary uniform $V$ on $(0,1)$ independent of the observation under both laws. Set
$$
U(x,w)=P(R>R(x))+w P(R=R(x)),\qquad U=U(X,V).
$$
For $0<t<1$ define $\lambda(t)=\inf\{z\ge0:P(R>z)\le t\}$. Then $c=\lambda(t)\ge0$ satisfies $P(R>c)\le t\le P(R\ge c)$. Under the product null law, $R>c$ implies $U\le t$ and $R<c$ implies $U\ge t$. On $R=c$ the tie-breaker spreads the mass uniformly between the two tails. Thus $P(U<t)\le t\le P(U\le t)$, also when $P(R=c)=0$. Using the first inequality at levels decreasing to $t$ shows $P(U\le t)=t$. In particular $U$ has no atoms. For each rational $z\ge0$, $R>z$ implies $U\le P(R>z)$ and $R\le z$ implies $U\ge P(R>z)$. Since $\lambda(u)>z$ exactly when $u<P(R>z)$, we have $R=\lambda(U)$ almost surely. Under the product alternative law, $U$ consequently has density $\lambda$. The prefix $U\leq t$ attains the oracle because for any competing rejection probability $\phi$ of null mean at most $t$,
$$
\mathbb E_P[(R-c)({\bf1}_{U\leq t}-\phi)]\geq0,\qquad
c(t-\mathbb E_P\phi)\geq0 .
$$
Averaging the prefix indicator over $V$ gives a test on the original experiment. In particular $\beta(t)=\int_0^t\lambda(u)\,du$, also at $0,1$.

### One score for the entire menu

Write $B=\beta(b)>0$. In the scaled rank $v=u/b$ the alternative conditional on the top $b$ ranks has nonincreasing density
$$
h(v)=b\,\lambda(bv)/B,\qquad 0<v<1 .
$$
For $r>0$, replace $h$ on $(0,r)$ by its average there, leaving it unchanged elsewhere. Call the resulting nonincreasing probability density $f$. For $r=0$ put $f=h$. On augmented ranks take the score $D(u)=f(u/b)/b$ for $0<u<b$ and zero elsewhere (endpoints are null). Its null mean is one. On the original experiment take $E(x)=\int_0^1 D(U(x,w))\,dw$. This averages only the auxiliary tie-breaker. The null mean stays one and concavity of $z\mapsto\min(1,\alpha z)$ ensures that the power weakly increases at every level. Thus (2) concerns a single score on the original observations, including when $R$ has atoms. For $a=0,b=1$ we have $B=1$ and $D=f=h=\lambda$ on $(0,1)$. Since $D(U)=R$ almost surely on the product space, Fubini gives $E=R$ $P$-almost surely.

Set $s=\alpha/b$. For $s\geq r$ the prefix integral of $h$ through $s$ is unchanged by pooling. Also $\int h\min(1,sf)=\int f\min(1,sf)$ since the multiplier is constant on the pooled interval. The regret on the augmented ranks divided by $B$ therefore equals
$$
J_s(f)=\int_0^s f(v)\,dv-\int_0^1 f(v)\min(1,sf(v))\,dv .
$$
If $sf\leq1$ almost everywhere, let $g=f-1$ and $v_s={\bf1}_{(0,s)}-s$. With Lebesgue inner product on $(0,1)$,
$$
J_s(f)=\langle v_s,g\rangle-s\|g\|_2^2
       \leq \|v_s\|_2^2/(4s)=(1-s)/4 .
$$
Here $f$ is bounded. In the other case the set $sf>1$ has positive measure. By decrease and pooling, $sf>1$ throughout $(0,r)$ up to a null set when $r>0$. On that interval the two integrands in $J_s$ cancel. Drop the nonpositive contribution from $(s,1)$ and use $y(1-sy)_+\leq1/(4s)$ for $y\geq0$ on $(r,s)$. This yields $J_s(f)\leq(1-r/s)/4$, also for $r=0$. The oracle bounds any level-$\alpha$ test from above, giving the other side of (2). Throughout $r\leq s\leq1$ the maximum of these two bounds is at most $(1-r)/4$. This proves the upper bound in (1), including singletons.

### Why two levels force the bound

Fix $\ell<h$ in $A$ and put $t=\ell/h$, $u=(1+t)/2$, $v=(1-t)/2$. Use null masses $(\ell,h-\ell,1-h)$ and alternative masses $(u,v,0)$, omitting the last observation for $h=1$. Denote this initial alternative by $Q_0$. Its likelihood ratios are in decreasing order. The level-$\ell$ and level-$h$ oracles have powers $u$ and $1$ respectively. For any score put $z_i=h E(i)$, so that $tz_1+(1-t)z_2\leq1$. Adding the powers of the two tests gives
$$
\begin{aligned}
\pi_E(\ell;Q_0)+\pi_E(h;Q_0)
&=u\{\min(1,tz_1)+\min(1,z_1)\}
  +v\{\min(1,tz_2)+\min(1,z_2)\}\\
&\leq u(1+tz_1)+v(1+t)z_2\\
&=u\{1+tz_1+(1-t)z_2\}\leq2u .
\end{aligned}
$$
The two regrets sum to at least $1-u$. Their maximum is at least $(1-t)/4$.

To retain equivalence even for $h<1$, put $Q_\eta=(1-\eta)Q_0+\eta P$, $0<\eta<1$. The same two prefixes attain the respective oracles and have null masses exactly $\ell,h$. For each of the two levels $j$ the oracle power is therefore $(1-\eta)\beta_0(j)+\eta j$, whereas the post-hoc power under $P$ is at most $j$. Each regret under $Q_\eta$ is at least $1-\eta$ times its counterpart under $Q_0$, uniformly over all admissible scores. Send $\eta$ to zero. For any menu containing at least two levels, take pairs whose lower level tends to $a$ and whose upper level tends to $b$. This proves (1) even if either endpoint is absent. A singleton has zero regret by (2). If $0<a<b=1$ and both endpoints belong to $A$, the original two-observation example already attains the supremum. For $0<a<b<1$ the value is a supremum over experiments: equivalence gives $B<1$ in (2), so every fixed experiment has strictly smaller regret. At the illustrative levels $0.01,0.05$, the limiting laws have masses $(0.01,0.04,0.95)$ and $(0.60,0.40,0)$. The score $(60,10,0)$ gives powers $0.40,0.80$ against oracle powers $0.60,1$.

For the smooth version, realize the same masses on consecutive intervals in $[0,1]$ of lengths $\ell,h-\ell,1-h$ under the uniform null. The alternative density is constant on each, so replacing a score by its interval means weakly increases both powers by concavity. Extend the decreasing step density of $Q_\eta$ constantly past both ends, convolve with a compactly supported smooth nonnegative approximate identity, and normalize on $[0,1]$. Mix in a vanishing fraction of the density $3/2-x$ to make the result strictly decreasing. These positive smooth densities converge in total variation to $Q_\eta$. Both oracle and post-hoc powers change by at most that distance uniformly over levels and scores, since every test is $[0,1]$-valued. The lower bound survives the approximation.

### Sharpness of the levelwise guarantee for this score

Even before maximizing over levels, the two branches of (2) are sharp for the displayed construction in the normalized case $b=1$. Take a uniform null on $[0,1]$ and a nonincreasing alternative density already pooled through $r$. For any $r\leq s\leq1$, $s>0$, the density
$$
f=1+({\bf1}_{(0,s)}-s)/(2s)
$$
attains the square-completion bound. For $0<r<s$ take instead height $(s+r)/(2sr)$ on $(0,r)$, height $1/(2s)$ on $(r,s)$, and zero elsewhere. Its mass is one and its regret is exactly $(1-r/s)/4$. For $r=s$ the second bound is zero; the uniform density has zero regret at every level. To impose equivalence on a step example with zero density, first fix its interval lengths and replace its density $f$ by $(1-\eta)f+\eta$ as $\eta\downarrow0$. This leaves the density nonincreasing and already pooled, so it still equals the score. The densities converge in $L^1$ and $y\mapsto y\min(1,sy)$ is globally $2$-Lipschitz for $y\ge0$, giving convergence of both powers. For $r=0$ apply this argument with first interval length $0<\delta<s$ in place of $r$ in the three-height example. After taking $\eta\downarrow0$, let $\delta\downarrow0$; its limiting regret is $1/4$. The resulting levelwise supremum concerns this score. If a score could be chosen afresh for each level the gap would always be zero.

## Relation to previous work

Chugg, Lardy, Ramdas and Grünwald develop post-hoc Neyman–Pearson families, and compare randomized families by power at each fixed scenario in §5.3. Their Eq. (5.2) concerns admissibility of mixtures, and §6 asks for admissibility classifications. The associated EDGE public manuscript gives classification and ordered-mixture results; its supplement distinguishes its baseline-constrained dominance defect from a coordinatewise oracle comparison. Koning optimizes one specified utility, recovering the level-specific oracle with capped linear utility in §7.1. Conditioning out the tie-breaker above is the concave-utility Rao–Blackwell principle studied by de Roos, Chugg, Grünwald and Ramdas. Formula (1) evaluates the uniform additive loss relative to the whole fixed-level oracle curve, optimizing one safe randomized family after the experiment is specified. It leaves composite hypotheses and binary-only families open in this comparison. [Chugg et al.](https://doi.org/10.1016/j.ijar.2026.109634) · [EDGE manuscript](https://github.com/LUOLINGc325/EDGE-Public/blob/a2c6b6218c09defa05db9e7890bd56fbadce4b38/papers/posthoc-randomized-admissibility/paper.en.md) · [EDGE supplement, Part U](https://github.com/LUOLINGc325/EDGE-Public/blob/a2c6b6218c09defa05db9e7890bd56fbadce4b38/papers/posthoc-randomized-admissibility/supplement.research-extension.md) · [Koning, §§4.1, 5 and 7.1](https://arxiv.org/html/2409.05654v10) · [de Roos et al.](https://doi.org/10.1093/biomet/asag061).

## Exact replay

Run `python3 -E -B -O verify.py` from this directory. The verifier compares the oracle to a vertex enumeration of the finite test polytope, evaluates the pooled score with ties, solves the two-observation minimax problem by enumerating knots and line intersections, maximizes the sum of the endpoint powers on the entire three-observation budget simplex, and checks extremizers and negative controls with rational arithmetic. The proof above covers arbitrary measurable experiments and menus.
