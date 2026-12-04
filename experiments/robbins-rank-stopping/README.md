# A balance equation and a quantitative separation for Robbins' expected-rank problem

Robbins' stochastic selection problem asks for the minimum expected final rank when one must choose, on arrival, one of several independent observations from a known continuous law. Rank one is best. Write $W_n$ for the infimum over deterministic memoryless thresholds and $V_n$ for the infimum over all adapted rules. Write $W,V$ for their respective limits.

**Theorem.** The optimal deterministic memoryless rule in the limiting Poisson model is unique up to planar null sets of its acceptance region. A positive kernel on the unit interval determines it by an iteration contracting log-ratios by a factor of at most one third. The certificates below also work with the elementary factor one half. In particular
$$
  2.32659907653<W<2.32659907659.
$$
The circulation certificate below further gives $2.3265990765773<W<2.3265990765810$. An explicit rule using two counts at its first candidate and at most one veto gives $V_n\le V<2.317845$ for every $n$ in two implementations. The finer of their bounds is $V<2.317776$, so $W-V>0.0088230765773$. The intervals in this theorem use outward error bounds. The strict ordering $V<W$ was proved by Gnedin. The value of $V$ is open.

## Which memoryless rules are covered

Use a unit-intensity Poisson process on $(0,1)\times(0,\infty)$ with time first and mark second. Rank equals one plus the total number of smaller marks. A measurable threshold $f\ge0$ selects the first point below its graph. A failure to select an actual first point has infinite loss. After an almost sure stop before some deterministic deadline, the boundary may be set to zero beyond that deadline. A finite-risk rule thus has a representative finite almost everywhere. Indeed its cumulative area must be finite up to every time strictly before the first divergence time. If divergence occurs from the right at a time with finite preceding area, there is a positive probability of no first point.

Here is a measure-preserving coupling for sorting arbitrary measurable thresholds. At height $x$, let $E_x=\{t:f(t)>x\}$. For $t\in E_x$, send $t$ to $1-|E_x\cap(t,1)|$. For $t\notin E_x$, send it to $|(0,t)\setminus E_x|$. The cumulative-measure transform on each part preserves Lebesgue measure into its image, including for disconnected measurable sets. The images are complementary intervals and the full transform preserves planar intensity. Marks and all their ranks stay fixed. The image acceptance region is the subgraph of the increasing rearrangement, up to planar null sets. If the original winning mark is $x$ at time $t$, every other accepted point at time $u\ge t$ and height $y\ge x$ maps to time at least that of the winner since $E_y\subseteq E_x$. The sorted winner is thus at least as good on every realization outside a null set. The sorted threshold is finite locally before time one and has infinite total area.

For completeness, deterministic memoryless acceptance sets give the same infimum. In a time section of finite width $a$, send an accepted height to the measure of the accepted set below it and send a rejected height to $a$ plus the measure of the rejected set below it. These two transforms preserve intensity, lower the accepted mark and raise the earlier rejected marks. The expected number of future smaller marks, conditional on the stop, is the remaining time times the selected height. Thus vertical compression cannot increase risk. Sections with infinite width on a set of positive time measure cause the same first-arrival issue as an infinite threshold and may be discarded after an almost sure earlier stop. If the original acceptance set attains the minimum, its compressed threshold is optimal and therefore agrees with the positive continuous optimizer proved below. In particular the probability of reaching any time strictly before one is positive. If the original time sections differ from initial intervals on a set of positive planar measure, then a positive measure of accepted heights have a positive measure of rejected heights below them. (For a section of width $a$, every accepted height $x>a$ has this property.) The stop has positive probability to fall on those heights, where compression strictly lowers the conditional future rank contribution by the remaining time times the drop in height. Its earlier rank contribution can only decrease. This proves uniqueness for general deterministic acceptance sets as well. Gnedin gives the reduction to increasing thresholds in section 2, following equation (5). [Gnedin (2007)](https://arxiv.org/pdf/0705.2976)

## From the Poisson risk to a positive kernel

For a nondecreasing threshold put $F(t)=\int_0^t f(v)\,dv$. The first-candidate density on the subgraph is $e^{-F(t)}\,dt\,dy$. Before that time the rejected region remains an independent Poisson process. Integrating its contribution $\int_0^t(y-f(v))_+\,dv$ and the future contribution $(1-t)y$ gives
$$
 R(f)=1+\tfrac12\int_0^1 e^{-F(t)}
 \left((1-t)f(t)^2+\int_0^t(f(t)-f(v))^2\,dv\right)dt.
$$
Put $x=F(t)$, $g(x)=dt/dx$ on the positive part of $f$, $s=e^{-x/2}$, $g(x)=s u(s)$. A possible initial zero interval leaves active length $m=2\int_0^1u\le1$. The inverse substitution is absolutely continuous on compact interiors of the positive range. Expanding the square leaves a cross term $-\int_0^\infty xe^{-x}dx=-1$, cancelling the initial unit. Tonelli's theorem applies to the two remaining nonnegative terms. Consequently, with $A=\int u$, $C=\int 1/u$,
$$
 R(f)=2AC/m+2\int_{0<t<s<1}(t/s)^2u(t)/u(s)\,dt\,ds.
$$
Consider the homogeneous objective $J(u)=2\iint K(s,t)u(t)/u(s)\,dt\,ds$ where
$K(s,t)=1+\mathbf1_{t<s}(t/s)^2$.
Then $R(f)\ge J(u)$ with equality precisely when $m=1$. We minimize $J$ first over all positive measurable functions, including functions which do not correspond to admissible thresholds.

Let $T(u)=\sqrt{Ku/[K^\mathsf{T}(1/u)]}$ pointwise. On continuous functions modulo additive constants use the complete norm $\operatorname{osc}(h)=\max h-\min h$. For a path $v=e^{h+\theta d}$, the derivative of $\log(Kv)(s)$ is the mean of $d$ under the row distribution proportional to $K(s,t)v(t)\,dt$. Every row contains at least half of the common distribution $v(t)dt/\int v$ since $1\le K\le2$. The oscillation of these means is at most half that of $d$. The transpose gives the same estimate, with $v^{-1}$ and direction $-d$. Integrating in $\theta$ gives
$$
 \operatorname{osc}\log[T(v)/T(w)]\le\tfrac12\operatorname{osc}\log(v/w).
$$
A sharper comparison gives $1/3$ in place of $1/2$. Under the normalized row at $r$, write $X(t)=K(s,t)/K(r,t)$ and $q=\mathbb E X$. The normalized row at $s$ has density $X/q$ relative to that at $r$. For $m=1/2\le X\le M=2$, the chord bound for the convex function $(X-q)_+$ gives
$$
  \frac{\mathbb E(X-q)_+}{q}
  \le\frac{(M-q)(q-m)}{q(M-m)}
  \le\frac{\sqrt M-\sqrt m}{\sqrt M+\sqrt m}=\tfrac13 .
$$
The second inequality follows from $q+Mm/q\ge2\sqrt{Mm}$. The left side is total variation, so the row means of $d$ differ by at most $\operatorname{osc}(d)/3$. The transpose obeys the same estimate. The log derivative of $T$ is the half-sum of the two row and column means of $d$, so its oscillation is also at most $\operatorname{osc}(d)/3$. This is the projective contraction estimate for a positive kernel in this setting. The certificate below retains the weaker factor. [Birkhoff (1957), Theorem 1](https://doi.org/10.1090/S0002-9947-1957-0087058-6)

This holds also for bounded measurable log-inputs with essential oscillation. Both kernel transforms preserve continuity with their integral limits at zero. The fixed-point theorem gives a unique continuous positive projective fixed point. If $T(u)=cu$, the row mass $Ku/u$ equals $c^2$ times the column mass $uK^\mathsf T(1/u)$. Their integrals agree by Fubini, so $c=1$.

Take any competitor $v$ of finite objective. Positivity of $K\ge1$ implies integrability of $v,1/v$ and hence of $h=\log(v/u)$. The two marginals of the bounded density $K(s,t)u(t)/u(s)$ coincide. The integral of $h(t)-h(s)$ under that density is zero. The tangent inequality $e^d\ge1+d$ therefore gives $J(v)\ge J(u)$, with equality only for almost everywhere constant $h$.

To check admissibility let
$$
 B(s)=s^{-2}\int_0^s t^2u(t)dt,\qquad
 D(s)=s^2\int_s^1 dt/[t^2u(t)].
$$
The two transforms are $A+B,C+D$. Since $sB'\ge-2B, sD'\le2D, B<A, D<C$,
$$
  s(\log[sT(u)])'\ge1-B/(A+B)-D/(C+D)>0.
$$
Normalize $2\int u=1$. Then $t(x)=\int_0^x g$ ranges from zero to one and $f(t(x))=1/g(x)$ is strictly increasing, continuous and positive up to time one. It attains $J(u)$. This also proves uniqueness among nondecreasing representatives.

In fact every optimal measurable threshold agrees almost everywhere with this representative. Its sorted version must equal the unique optimizer, so its essential infimum is positive. A representative set to zero after an earlier sure deadline cannot have this distribution. Its area on each initial compact time interval is therefore finite. If it is not essentially nondecreasing, there exist separated earlier and later time sets of positive measure with $f>Y$ earlier and $f<L<Y$ later. Choose a band of high marks strictly between $L,Y$ and a band of lower marks below both the high band and the essential infimum. The later time set has measure $\delta>0$. In an earlier interval of length less than $\delta$ choose two successive sets of positive measure where $f>Y$ (split near a density point). With positive probability the only accepted atoms up to the end of this interval are one high mark in the first set and one low mark in the second. Local finiteness justifies this Poisson event. After sorting, the low mark precedes the high one because its eligible tail gains at least $\delta$ in the later set and loses less than $\delta$ between the two times. Every accepted mark at least as high as the original winner maps at or after that winner. Thus the sorted rank strictly improves on this event. The separated sets used here exist whenever a measurable function has no monotone representative, by considering rational levels and density points.

## Certifying the value

For a positive step witness $v$, put $Q=(Kv)/(v^2K^\mathsf{T}(1/v))$ and $z=\sup Q/\inf Q$, using essential extrema. Contraction and the triangle inequality imply $\operatorname{osc}\log(v/u)\le2\operatorname{osc}\log(T(v)/v)=\log z$. Under the balanced density the linear term again integrates to zero. For $|d|\le\log z$, Taylor's formula and $\log z\le z-1$ give $e^d\le1+d+z(z-1)^2/2$. Hence
$$
 J(v)/(1+z(z-1)^2/2)\le W\le J(v).
$$
The upper bound holds even for discontinuous trials whose reconstructed threshold might fail monotonicity, because the unconstrained minimum itself is admissible.

The code in `memoryless.py` proposes a step profile numerically and rounds each weight to an integer in units of $10^{-12}$. It then integrates $J(v)$ cell by cell in Arb. Prefix integrals of $t^2v(t)$ and suffix integrals of $1/(t^2v(t))$ evaluate both transforms in linear time. A midpoint error pad of half a cell width times the appropriate Lipschitz bound encloses both transforms on each full cell. Indeed $|B'|\le\sup v$ and $|D'|\le2\sup(1/v)$ follow from the integral definitions. Decisions made while proposing a trial affect only tightness. The constant trial has $J(1)=7/3$. The smaller `gate.py` implements the certificate with exact rational arithmetic.

### A second lower certificate from a circulation

An independent derivation gives a narrower enclosure. For a trial $v$ write $M(s,t)=K(s,t)v(t)/v(s)$, and let $\eta$ be its column marginal minus its row marginal. With $\eta_+,\eta_-$ denoting the positive and negative parts, set $E=\int\eta_+=\int\eta_-$. When $E>0$ add the density $\Delta(s,t)=\eta_+(s)\eta_-(t)/E$ to $M$. The sum $F=M+\Delta$ has equal marginals. When $E=0$ take $\Delta=0$.

For any positive competitor $w$ of finite risk put $Y=K(s,t)w(t)/w(s)$. Pointwise $Y\ge F[1+\log(Y/F)]$. Under $F$ the integral of $\log(Y/M)$ is zero by equality of marginals. For a bounded positive step trial with bounded reciprocal the marginals of $F$ are bounded, justifying cancellation as above. Using $\log(1+\Delta/M)\le\Delta/M$ gives
$$
 W\ge J(v)-2\iint\Delta^2/M
 \ge J(v)-2\sup(\eta_+ v)\sup(\eta_-/v).
$$
The last estimate uses $K\ge1$ and the two one-dimensional mass identities defining $E$.

The independent verifier integrates the imbalance along each cell. There it has the form $a+2s/3+\beta s^2-\alpha/s^2$ with $\alpha=0$ on the first cell. It bounds the endpoints and adds the interpolation error $h^2\sup|\eta''|/8$ for cell width $h$. The original binary64 interval implementation rounds arithmetic outward with nextafter. The Arb replay of that derivation on 524288 cells gives
$$
  2.3265990765773 < W < 2.3265990765810 .
$$
Both implementations use the independent author's cell-averaged trial generator. No trial coefficient is assumed optimal.

## A rule with one veto

Start with boundary $b/(1-t)$, where $b=11/5$. At its first candidate of height $x$ use remaining time $r=1-t$ and scaled height $y=rx$. Count the previous scaled heights $z=r x_{\rm past}$ in $(0,y)$ and $(y,4)$, obtaining $K$ and $L$. Compare the conditional risks of stopping immediately and rejecting this candidate. Upon rejection, commit to the first subsequent point below $2/(1-t)$. Both counts are finite almost surely and the comparison uses only observations available at that time.

The density of the first candidate is $r^{b-1}dr\,dy$ on $0<r<1$, $0<y<b$. The past outside the empty acceptance region remains Poisson. Projecting its scaled heights gives the intensity
$$
 m_r(z)=\begin{cases}(1/r-b/z)_+,&0<z\le b,\\
                        1/r-1,&z>b.\end{cases}
$$
This follows by integrating the eligible past times for a given rejected height. Positive marks have no tie probability. For a fresh hyperbolic rule with coefficient $b>1$ the expected rank is $A_b=1+b/2+1/(b^2-1)$. For instance, in the earlier risk formula put $F(t)=-b\log(1-t)$ and integrate, or integrate $1+y+\int_0^y m_r(z)\,dz$ against the first-candidate density.

The area-preserving time and height rescaling of the remaining strip gives a fresh unit problem. With fallback coefficient 2, its expected rank among *future* points is $7/3$. The probability its selected mark exceeds a scaled value $z$ is
$$
 h(z)=\int_0^1 q(2-zq)_+\,dq=
 \begin{cases}1-z/3,&z\le2,\\4/(3z^2),&z\ge2.\end{cases}
$$
Here $q$ is the fraction of the remaining horizon still available at the fallback stop. The rejected candidate adds $h(y)$ to the conditional continuation risk. The expected contribution of earlier marks beyond 4 is $H_4=(1/r-1)\int_4^\infty h(z)dz=(1/r-1)/3$.

Let $\mu,\nu$ be the integrals of $m_r$ on the lower and upper bands respectively. Let $d$ be the $m_r$-average of $1-h$ on the lower band and $e$ the $m_r$-average of $h$ on the upper band. Both coefficients lie in $[0,1]$ since $h$ is a probability. For an empty band its count is zero. Conditionally on $(r,y)$ the two counts are independent Poisson variables of means $\mu,\nu$ and, given the counts, locations are independently sampled from the normalized densities in their bands. Stopping now has risk $1+y+K$. Its excess over continuing, given $(r,y,K,L)$, is
$$
 D=1+y-7/3-h(y)-H_4+dK-eL.
$$
Veto exactly when $D>0$. The expected risk is $A_b-\int r^{b-1}\mathbb E[D_+]\,dr\,dy$. This comparison uses conditional expectations over the two observed counts. It permits the fallback to select a mark better than multiple observed marks without counting the candidate twice.

### A certified lower sum for the gain

On a rectangle $[a,a']\times[c,c']$, the constant part of $D$ is bounded below by its value at $(a,c)$. The coefficient $d$ is bounded below at $(a,c)$ and $e$ is bounded above there. To see the dependence on $r$, the likelihood ratio $m_{r'}/m_r$ for $r'>r$ vanishes below the new support, increases on the shared support up to $b$ as a positive multiple of $(z-br')/(z-br)$, and stays constant above $b$. The limits from both sides at $b$ equal $(1/r'-1)/(1/r-1)$ for $r<r'<1$. Thus either conditional mark distribution shifts upward with $r$. Increasing $y$ shifts either band distribution upward by endpoint truncation or extension. The functions $1-h,h$ are increasing and decreasing respectively. Moreover, $\mu\ge\mu(a',c)$ and $\nu\le\nu(a,c)$ by pointwise ordering of intensities and inclusion. If the upper time endpoint is one, the minimum lower-band mean is zero. Couple ordered Poisson counts by adding independent increments in each band. The gain is bounded below by the expectation of the positive part with these extremal coefficients and means. Where the lower mean vanishes one can drop its whole contribution.

The verifier integrates only $r\ge1/16$, $y\ge b/2$. It uses the left endpoint bound on $r^{b-1}$ and drops lower-count terms $k\ge40$. For each retained $k$ set $A=1+c-7/3-h(c)-H_4(a)+dk$. For any integer $j\ge0$ and $\ell\sim{\rm Pois}(\nu)$,
$$
 \mathbb E[(A-e\ell)_+]\ \ge\
 \max(0,A\,\Pr(\ell\le j)-e\nu\,\Pr(\ell\le j-1)).
$$
This permits a floating-point proposal for $j$. Every candidate index certifies a lower bound. The verifier integrates $m_r$ and $h m_r$ by elementary antiderivatives, splitting at $br,b,2$ as applicable, and encloses the finite Poisson sums with Arb. Unresolved positive signs earn zero saving. The second implementation sums the upper count’s truncated mass and first moment separately. With the same rectangular minorant it integrates the time density exactly, using cell weight $(c'-c)(a'^b-a^b)/b$. This tightens the bound on the same risk to 2.318325.

For the strongest certificate one can average the entire deterministic term $A(r,y)=y-h(y)-1-1/(3r)$ over each cell. After the Poisson coupling the two auxiliary counts have the same joint distribution at every point of that cell. For each fixed pair of counts, Jensen's inequality for the positive part permits replacing $A$ by its mean under the candidate density. Equivalently, integrate the signed gain on any selected finite set of count pairs and take the positive part afterwards. The primitive of $y-h(y)$ is $2y^2/3-y$ up to 2 and $y^2/2+4/(3y)-2$ above 2. The integrals of $r^{b-1}$ and $r^{b-2}$ are elementary. A separate blind implementation uses 768 cells along each axis on $[1/80,1]\times[1,11/5]$, chooses finite count windows, and accumulates a rigorous gain of at least 0.042549462250045. It gives $V\le2.317867204416622$. With 1,024 cells on each axis the independently written implementation gives $V\le2.317775175058029$. The alternate implementation with a uniform 1,024-cell grid gives $V<2.317844920$.

## Finite samples

Gnedin, section 4, gives the identities $V_\infty(\mathcal M)=V(\mathcal M)$ and $V_\infty(\mathcal F)=V(\mathcal F)$ in the unnumbered display immediately before Lemma 11. Lemma 11 gives monotonicity in sample size. Its setting includes the linear loss $q(j)=j$. We give the transfer needed for both bounds below. [Gnedin (2007), section 4](https://arxiv.org/pdf/0705.2976)

Divide the Poisson strip into $n$ equal time intervals. Their lowest marks are independent exponentials of rate $1/n$, equivalent by quantile transformation to the original continuous observations. Given each minimum, simulate its uniform location and add a fresh translated Poisson strip above it. Implement a Poisson policy on the resulting strips in order and select the minimum of the strip in which it stops. The rank among the $n$ minima is at most the rank of the original selected point. Independent auxiliary randomness can be fixed at the outset, or averaged over deterministic admissible rules. This proves $V_n\le R$ for every Poisson policy of risk $R$. For a deterministic time-dependent boundary the hit event in a strip is downward closed in its minimum when the other points are generated by the same vertical translations. Fixing the auxiliary randomness gives deterministic per-strip thresholds, with forced acceptance in the final strip. Hence $W_n\le W$ as well.

Here is also a compactness proof of the reverse limiting inequality for memoryless rules. Finite thresholds may be sorted. Couple an adjacent descending pair $a>b$ with its sorted pair by interchanging the two observations. When just one qualifies or neither qualifies, the selected point is identical. When both qualify and the pair is reached, the original selection is drawn from the distribution truncated at $a$ and the sorted selection from that truncated at $b$, independently. Against each of the outside observations the former has at least the latter's expected rank contribution. The mutual contribution likewise satisfies $\Pr(X_a>X_b)\ge\Pr(X_b>X_a)$. This proves the exchange step in expectation. Sorting preserves the final compulsory infinite threshold.

Take a subsequence realizing $\liminf W_n$ and nondecreasing exponential-scale step thresholds within $1/n$ of optimal. Compactness of monotone functions (apply diagonal extraction at rational times after compactifying the height axis) gives a further subsequence converging at continuity points to an extended nondecreasing $f$. On one underlying Poisson strip, write $Y_n$ for the selected strip minimum. If $Y_n>B$ then either its rank exceeds $k$ or fewer than $k+1$ minima are at most $B$. Their number has law $\mathrm{Bin}(n,1-e^{-B/n})$. Markov's inequality and the Poisson limit show that $\limsup_n\Pr(Y_n>B)\le\epsilon_B$ with $\epsilon_B\to0$, taking $k=\lfloor\sqrt B\rfloor$ and using the uniform risk bound.

For each integer cutoff $B$, almost surely all points below it eventually lie in distinct strips. Their acceptance statuses stabilize because their times avoid discontinuities and their marks avoid the graph of $f$. Thus the first eligible point under cutoff $B$, with a cemetery symbol when absent, and its rank when present, stabilize to their Poisson counterparts. For every larger integer $C$, the limiting first point under cutoff $B$ is absent or differs from the first under $C$ with probability at most $\epsilon_B$, by the coupling with $Y_n$. For fixed $B$ these bad events increase with $C$. Hence with probability at least $1-\epsilon_B$ the winner under $B$ exists and remains first under every larger cutoff. Letting $B\to\infty$ gives an actual finite first point almost surely. Bounded truncated ranks of the full discrete winners converge in expectation to those of this rule by first fixing $B$ and then taking it to infinity. Finally truncate rank at a level tending to infinity to get $W\le R(f)\le\liminf W_n$. This proves the asserted memoryless identification for the infimum over all measurable thresholds.

## Prior values

Bruss and Ferguson numerically estimated the memoryless value at about 2.3266. Assaf and Samuel-Cahn obtained the lower bound 2.29558. Gnedin proved qualitative strict improvement with history and wrote the first-variation equation (8) for a memoryless optimizer. Our characterization supplies a globally convergent iteration, proves its solution admissible and certifies the value. [Bruss and Ferguson (1993)](https://www.math.ucla.edu/~tom/papers/exprank.pdf) · [Assaf and Samuel-Cahn (1996)](https://doi.org/10.2307/1428183) · [Gnedin (2007)](https://arxiv.org/abs/0705.2976)

Meier and Sögner report 2.32614 for a hybrid rule in their later paper. Dendievel and Swan cite 2.31301 from an earlier working version. Meng questions the numerical evaluation of their rule. Meng and Mazzella give smaller estimates around 2.307 from simulation. Mazzella also analyzes the additive past-point cost of continuation. The upper bounds here apply to every sample size through the strip coupling. The lower bound for $W$ concerns the limiting memoryless value. [Meier and Sögner](https://arxiv.org/abs/1606.03348) · [Dendievel and Swan, section 1](https://arxiv.org/abs/1601.07949) · [Meng](https://hexagonmath.org/2611.01462v1) · [Mazzella](https://doi.org/10.5281/zenodo.24750111)

Goldenshluger and Malinovsky characterize finite-horizon optimal rules by dynamic programming. Brice et al. give finite-state abstractions for fixed sample sizes. Gnedin and Carreira solve low-dimensional truncated-loss problems. [Goldenshluger and Malinovsky](https://arxiv.org/abs/2610.33701) · [Brice et al.](https://arxiv.org/abs/2608.27419) · [Gnedin and Carreira](https://arxiv.org/abs/2611.24713)

The raw eight-venue report is in [prior-work.md](prior-work.md). Hu treats the approximation of unrestricted rules as a positive memory budget grows. Gnedin and Carreira's objective is the probability of selecting the best point. [Hu](https://doi.org/10.5281/zenodo.24362663) · [Gnedin and Carreira](https://arxiv.org/abs/2607.16145)

## Reproduction

Use Python 3.12, python-flint 0.8.0 and NumPy 2.5.5. Run the following in this directory. All comparisons used for certification remain active under optimized Python.

```sh
python3 -E -B -O gate.py
python3 -E -B -O check_controls.py
python3 -E -B -O one_veto.py
python3 -E -B -O memoryless.py
python3 -E -B -O history.py
python3 -E -B -O independent/memoryless_dual.py
python3 -E -B -O independent/dual_arb.py
python3 -E -B -O independent/history_replay.py
python3 -E -B -O independent/history_replay.py --cells 1024 --average
python3 -E -B -O independent/history_arb.py
```

The 512-by-512 history grid gives 2.319192542 as an outward upper bound. The default 2048-by-2048 grid gives 2.318348741. One can reproduce the smaller computation with `history.py --cells 512`. The one-count comparison in `one_veto.py` uses coefficient 2 before and after its first candidate and gives 2.324885535.

The [audit record](audit.md) describes the independent derivations and replays.
