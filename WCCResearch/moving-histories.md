# Compactness under an eventwise metric variation bound

**Research proof for audit, 30 December 2026.** Consider the event cost $\mathcal V_\Sigma$ defined in [event variation, (1)](event-variation.md). The competitor is chosen separately for each event and each development. We prove a uniform escape criterion under changes of marked vacuum data. Compactness is in the smooth comparisons with the background development. This part works even at exceptional data.

## 1. Result

Write $M_d$ for the smooth maximal globally hyperbolic vacuum development of one of the marked data $d$, with marked initial slice $\Sigma\simeq\mathbb R^3$ and future orientation. Use the compact comparison for the smooth vacuum Cauchy problem as in [minimal limits, §2](minimal-limits.md). A compact set in the background, with its compact history back to the slice if it is to the future, can be compared on a slightly larger open region with nearby developments. The marking is respected, with smooth convergence on compact subsets. One can use increasing comparisons and diagonal subsequences. These are ordinary finite evolution comparisons. They do not identify spacetimes beyond the common regions.

Here is the escape criterion. Suppose $d_i\to d$ in the critical smooth topology or just with smooth convergence on compact sets and the indicated comparisons. Take $y_i\in J^+_{M_{d_i}}(\Sigma)$ with initial shadows in a common **compact** set $K$. Then
$$
 \begin{split}
     &y_i\ \text{escape every compact comparison}\\
     &\hspace{35mm}\Longleftrightarrow\quad
               \mathcal V_\Sigma^{\,i}(y_i)\longrightarrow\infty .  \tag{1}
 \end{split}
$$
The forward implication means, in particular, that for each finite bound there is a neighborhood of the background datum and a compact comparison containing every such event with that bound for all data in the neighborhood. Use a compatible exhaustion by finite background comparisons with margins from $K$ and the countable local base of the data space. No regularity or comparability of the minimizing coordinates across events is an input.

For clarity, fix a smooth Cauchy time on $M_d$ with $\Sigma$ at zero. The future up to any fixed level from $K$ and the past down to $\Sigma$ from any compact future set are compact. This follows by the limit curve argument and the Cauchy property. Choose comparisons with spacelike caps at slightly higher or lower levels as needed, and lateral margins outside the corresponding compact causal sets. A future curve from $K$ cannot exit such a comparison except across the high cap, and a past curve from the indicated future compact set stays in the enlarged backward comparison down to the slice. For the lateral assertion, any contrary first exits have a limit producing a background causal curve to the lateral margin, by the uniform speed bound in temporal parametrization on the enlarged compact. Thus the full finite history of a compared compact set is available and all fixed compact forward prefixes from $K$ are available. One can increase the high caps in the diagonal choice. These facts specify the comparisons used in (1).

First we record a local property,
$$
   y_i\to y\text{ in a compact comparison}
      \quad\Longrightarrow\quad
          \limsup_i\mathcal V_\Sigma^{\,i}(y_i)\le\mathcal V_\Sigma(y).
                                                                    \tag{2}
$$
For $y$ strictly to the future of $\Sigma$, take any competitor on a neighborhood of $H_y=J^-(y)\cap J^+(\Sigma)$. The compared histories are eventually contained in any fixed open enlargement of this compact history, by compactness of the backward comparison and the limit curve argument. On a slightly smaller chart neighborhood keep its function $t$, which remains temporal. Transport the same initial spatial labels by the new normal flow with $t$ as parameter. This defines smooth converging charts on a neighborhood of $H_y$. Indeed all backward flow segments from the history stay there down to the initial slice, so by compactness they have a common margin in the old domain. Ordinary smooth dependence gives the same construction on a slightly enlarged set for nearby metrics. The map is a chart by uniqueness of flow and transversality to the initial slice. Its $t$-level maxima of the variation density have pointwise limsup at most the old maxima, using compactness and the upper containment for the histories. Extend these nonnegative functions by zero beyond the time of their respective targets. They are uniformly bounded on a common finite interval, so reverse Fatou gives the integral comparison. Now take the infimum. At a point of $\Sigma$ a single regular chart of this kind over a short neighborhood suffices and the time length tends to zero. This proves (2), hence the reverse implication of (1).

## 2. A common causal exponential radius

We give a consequence of a uniform cost bound before taking a limit. Write $\tau=d(\Sigma,\cdot)$. At any event $p$ with $\tau(p)\ge h>0$, $\mathcal V_\Sigma(p)\le L$ and shadow in $K$, choose any unit future arrival $U$ as in [event variation](event-variation.md), and complete it to an orthonormal frame $E$. There exists $\rho>0$ depending only on $h,L$ and finitely many initial bounds on $K$ such that the following hold. For
$$
          \gamma_\xi(\sigma)=\exp_p\big(\sigma(-E_0+\xi^a E_a)\big),
             \quad |\xi|\le1,\quad 0\le\sigma\le 4\rho ,           \tag{3}
$$
the segments exist in $J^+(\Sigma)$ and maximize the separation from their hits to $p$. The null segments generate the actual causal boundary. In the variables $(T,X)=(-\sigma,\sigma\xi)$ the exponential differential, measured by parallel transport of $E$ along the radial geodesic, differs from the identity by at most $C_*\sigma^2$. The covariant derivatives of every positive order are uniformly bounded with constants using also the corresponding higher initial bounds. All these statements are independent of the competitor chosen in the proof.

Take a competitor with cost at most $L+1$, normalized as in [event variation, §2](event-variation.md) at $p$. Its chart time from the initial surface is bounded below by $h e^{-C(L+1)}$. Denote the chart time measured backwards from $p$ by $r$. Put
$$
          B(r)=\int_0^r A(t(p)-u)\,du,\qquad 0\le B\le L+1 .
$$
Along any of the geodesics (3) up to the initial slice we have
$$
                 c_L\le d\sigma/dr\le C_L                         \tag{4}
$$
because the boost of $N$ from the parallel transport of $E_0$ is bounded at the vertex and has bounded total increase, and the lapse is between $e^{-C(L+1)}$ and $e^{C(L+1)}$. The Cauchy property, or the same energy bound on the compact history, gives existence down to every intervening level. The curvature and all its covariant derivatives in these parallel frames are uniformly bounded from [event variation, Theorem 1](event-variation.md) and the boost comparison. At a radial point use, for instance, an arrival there and continue its defining path along the segment to $p$, to compare with $E_0$ at $p$.

Choose a small $a_0>0$ uniformly below the lower chart-time bound and small enough for the Jacobi estimates of [past log threshold, §3](past-log-threshold.md) on all these geodesics for $0\le r\le a_0$. Thus the asserted estimate on the exponential differential holds, with error well below one, and the higher covariant estimates hold by differentiation of the Jacobi equation. To exclude crossings, choose a base
$$
      a_0 e^{-(L+1)/\eta}\le a\le a_0,\qquad
       B(a)-B(v)\le\eta\log(a/v)\quad(0<v\le a)                      \tag{5}
$$
with a sufficiently small universal $\eta>0$. Minimize $B(a)-\eta\log a$ on $(0,a_0]$ and compare to $a_0$. The quantitative selection is formalized in [PastRecords.lean](PastRecords.lean).

The sign and the choice of scale in (5) matter. We compare the null velocity at $v$ to that at the **base** $a$, in the constant spatial norm given by $h/n^2$ at its own base hit. The calculation in [past log threshold, §4](past-log-threshold.md) now gives
$$
       |w(v)-w(a)|_a\le C\big((a/v)^{C\eta}-1\big),\qquad
       |x(p)-x(a)-a w(a)|_a\le C'\eta a ,
$$
where $w$ is spatial velocity in future chart time and $|w(a)|_a=1$. This uses the nonaffine geodesic equation and (5) only between $v$ and $a$. The radial vector from the center to the null hit is transverse to the immersed sky by the null Gauss lemma, if $C'\eta<1/2$. The radial projection is a local diffeomorphism of $S^2$ onto $S^2$, hence a diffeomorphism.

This argument still works with charts only around the history. On the base the coordinate image of the causal past is compact, and its boundary in $\mathbb R^3$ lies on the null sky because every chronological point has a neighborhood on that slice. It contains the center by vertical descent. The radial sphere argument therefore identifies the whole boundary. All null segments generate down to this base. On every intervening slice the full direction ball maps onto the causal past by maximizing segments. The geodesic hit map is a local diffeomorphism up to the sphere, the sphere is one-to-one by generation up to the base and the base test, and the open ball maps properly to the chronological region. The covering has one sheet by local inversion at a boundary point, as in [past log threshold, §5](past-log-threshold.md). A timelike segment therefore maximizes too. Choosing $4\rho<c_L a_0 e^{-(L+1)/\eta}$ proves the assertions. In particular $\rho$ can be taken of size $c_* e^{-C L}$ for fixed $h$ and initial bounds, by the exponential bounds on curvature in the transported frames and (4).

## 3. Passing to a limiting past

Suppose now that $y_i$ escape, with $\mathcal V_\Sigma^{\,i}(y_i)\le L$ along a subsequence. Equation (2) of [event variation](event-variation.md) gives a common bound on $\tau_i(y_i)$ since the initial volumes of $K$ are bounded. From each $y_i$ take a causal segment back to $\Sigma$. A subsequential limit from $K$ is future endless in $M_d$ by the upper-cap and first-exit argument in §1. Call this limit curve $\alpha$. Every compact subset of $I^-(\alpha)$ eventually lies in $I_i^-(y_i)$ under comparison, since each point has a strict comparison with some fixed point of $\alpha$. Thus the terminal indecomposable past $I^-(\alpha)$ has initial trace in $K$ and finite height $\sup\tau$ above the slice. For the height, use persistence of timelike competitors of strictly smaller length. Nothing requires that the full pasts converge to this indecomposable past.

Take a minimal terminal indecomposable past $Q\subset I^-(\alpha)$, using [minimal limits, Lemma 2 and the nested-chain argument](minimal-limits.md). Put
$$
               H=\sup_{Q^+}\tau,\qquad Q^+=Q\cap J^+(\Sigma).
$$
Then $0<H<\infty$. On $\overline Q\cap J^+(\Sigma)$ we have
$$
  \tau<H,\qquad
  \{p\in\overline Q\cap J^+(\Sigma):\tau(p)\le H-\delta\}
        \ \text{compact for every }\delta>0.                         \tag{6}
$$
Indeed the height bound extends to the closure by continuity. Each side point advances along a future null generator there. $\tau$ increases strictly even on a null segment above $\Sigma$ by the corner with an incoming timelike maximizer from $\Sigma$. Interior points advance timelike. Compactness of the sublevels is the cofinality lemma of the cited note. A direct proof takes a limit of past segments from any escaping sequence in the closure, starting in $K$. The resulting endless curve in $\overline Q$ has past contained in $Q$, hence equal to $Q$ by minimality. Points of $Q$ with heights arbitrarily close to $H$ then chronologically precede all sufficiently late terms on this subsequence.

For **every** $p\in Q\cap I^+(\Sigma)$, the following bounds pass to $M_d$ with common constants.

* All arrivals at $p$ have pairwise rapidities bounded by $CL$, and all curvature derivatives in any such frame are bounded by constants independent of $p$. To see this, use the corresponding approximating points $p_i\ll y_i$. Any finite number of the defining causal paths to $p$ may be approximated with the same terminal point $p_i$, by following them backwards. In a finite cover by orthonormal frame patches with converging frames, parametrize by a fixed smooth temporal coordinate and keep the spatial velocity ratios in the unit ball of each frame. Solve the resulting controlled ODE backward over the corresponding time intervals. The speed denominator stays strictly positive on the compact patches, after orienting the parameter, and the right sides are uniformly Lipschitz in position with bounded measurable time controls. Use a temporal parameter with zero level $\Sigma$. This gives convergence of the paths and of parallel transports, also for null paths, all the way to $\Sigma$. Equivalently one can first approximate by piecewise smooth paths via step controls. Apply Theorem 1 of event variation and pass to the limit.
* For $\tau(p)\ge H/2$ the exponential bounds of §2 and the maximizing properties in (3) pass to this spacetime, with one $\rho>0$ for all $p$. Apply §2 with $h=H/3$, using $\liminf \tau_i(p_i)\ge\tau(p)$ and $\mathcal V_\Sigma^{\,i}(p_i)\le L$. Use a strict radius margin, for example halve $\rho$ from that argument. For each fixed $p$ all causal geodesics backwards reach $\Sigma$ in a compact comparison. Their affine times to $\Sigma$ depend continuously on the data and initial velocities by smooth dependence and transversality, so the uniform range of (3) persists. Any strictly better timelike competitor would persist by shortening its length by an arbitrarily small amount. Thus all the radial segments maximize, including in the null case. The derivative estimates follow by smooth convergence at fixed segments or directly from the Jacobi equations.

Here are some useful consequences of these bounds. With $U$ any arrival at $p$, parallel transport $U$ down a radial geodesic to $z$. Its boost relative to any arrival at $z$ is bounded by $CL$, since that arrival can be continued to one at $p$. At any positive point, along an absolutely continuous future causal path $z(u)$,
$$
       \frac{d}{du}\tau(z(u))=-g(W,z'(u))                          \tag{7}
$$
almost everywhere, where $W$ is the final unit velocity of **any** maximizer from $\Sigma$. Indeed $\tau$ is locally Lipschitz there, by the short last-segment supports and local bounds for maximizing terminal velocities. For these local bounds work in the compact past comparison and use smooth temporal parametrization. The ratio of temporal speeds of a geodesic at any two times there is bounded by the geodesic equation. Maximizers have proper lengths bounded below on a compact positive neighborhood. Taking a uniform short proper length back along each maximizer now gives smooth lower supports on small neighborhoods with bounded derivatives, which prove local Lipschitz continuity by testing at both points. At a differentiability time of the path and of its composition with $\tau$, any such support gives (7). The normality of maximizers makes $W$ an arrival.

In particular, for geodesics from $p$ normalized as in (3),
$$
     c\sigma\le\tau(p)-\tau(\gamma_\xi(\sigma))\le C\sigma           \tag{8}
$$
up to the initial slice, with uniform positive constants. Apply (7) and the bound on the boost of $W$ relative to transported $U$, since the past radial velocity has fixed unit absolute time component in that frame. Two distinct nonzero parameters $(T,X)$ with $-T<4\rho$ cannot map to one event. Both geodesics maximize, and continuing one slightly farther back and then taking the other would make a corner and improve the maximum. If tangent, their normalizations at $p$ make them identical and causal order fixes the parameter. This proves injectivity on the causal cone below that radius.

Moreover every $z\le p$ sufficiently close in $\tau$, say with $\tau(p)-\tau(z)<c\rho$, $\tau(z)>0$, is in the exponential cone of radius $\rho$. Take a maximizing causal segment, use (8) on it, and note that all points of the segment are in $Q$. The same is true throughout any causal comparison within that band below $p$. Calling the exponential time $T_p$, from (7), the boost bound and the uniform differential estimates of §2 we have on these causal paths
$$
        c'\,\frac{d}{du}\tau(z(u))\le
           \frac{d}{du}T_p(z(u))\le C'\,\frac{d}{du}\tau(z(u)).     \tag{9}
$$
Indeed in the transported frame every future causal vector has norm comparable to its energy under $W$, and the inverse differential is close to the identity. The inverse coordinates are smooth up to the null edge by the local inverse function theorem and injectivity on a larger compact cone.

## 4. Excluding the limiting end

Take $p_j\in Q^+$ with $\tau(p_j)\to H$ and choose oriented frames there starting with arrivals. For a sufficiently small fixed $R>0$ use the maps
$$
             \Phi_j(T,X)=\exp_{p_j}(T E_0+X^a E_a),
                \qquad -2R\le T<0,\quad |X|\le -T .
$$
Discard finitely many indices. We require $2R<\rho$, $2CR<c\rho/2$ in the notation of (8), and take $R$ small enough that all images have $\tau>H/2$. On every compact parameter band bounded away from $T=0$, the images stay in a common compact set of $M_d$ by (6) and (8). There the frames parallel from the vertices along the radial geodesics are uniformly bounded in smooth background coordinates. Indeed at each image compare to a maximizing arrival by the boost estimate, and use the compact positive-region velocity bound above. Bounds for every ordinary derivative of $\Phi_j$ on the band follow from the covariant bounds and the smooth background connection. Diagonal extraction gives a smooth limit $\Phi$ with all derivatives, up to the side on each such band.

The pullback metrics are uniformly close to Minkowski with errors $O(T^2)$ and have uniform derivative bounds of all orders, independently of the band, by the covariant estimates in parallel frames. These properties persist at the limit. In addition
$$
         c(-T)\le H-\tau(\Phi(T,X))\le C(-T) .                     \tag{10}
$$
The images lie in $\overline Q$. Thus the map on any closed truncated cone with bottom strictly inside the lower cutoff is proper into $M_d$, and the images escape every compact set uniformly as $T\uparrow0$ by (6). Equation (10) alone without strict inequality on the closure in (6) would not suffice.

We verify the chart conditions of [PR 1796](https://github.com/autonomy414941/truth-mines/tree/4be46f3b1/TruthMines/Results/VacuumCumulativeContinuation). The differential of $\Phi$ is nonsingular. Two distinct interior preimages of the same point are impossible, since small disjoint neighborhoods would map over a common open set for large $j$ by smooth convergence and local inversion. This also excludes one interior and one boundary preimage by applying that argument to the interior point and using convergence at the other. At a side point the Gauss lemma gives
$$
          (\Phi^*g)((T,X),V)=(-T)d(T+|X|)(V) ,
$$
and the radial vector maps to a past null vector. Thus all future timelike directions are strictly outgoing, and all future causal directions are outgoing or tangent. If two side points map to the same event, local inverses extended across the smooth side map every sufficiently short displacement along a fixed **past timelike** curve from that event to interior points in both disjoint neighborhoods. This contradicts the interior assertion. Work away from $-2R$ throughout this argument, so the only boundary is the smooth side.

Use any smooth global splitting of $M_d$ as target coordinates to extend $\Phi$ across the side locally and patch by a partition of unity. This is legitimate by smooth convergence with all derivatives on compact pieces, using smooth extension from a half-space. Shrink to local diffeomorphism neighborhoods of the closed cone with bottom $-R$. Properness and injectivity on that cone give a further open shrinking on which the extension is injective. Explicitly, cover the target by a locally finite family of compact sets with slightly larger compact neighborhoods. For the compact part of the cone mapping into each larger set choose a common injective open neighborhood, possible by compactness, injectivity on the cone and local invertibility. Remove points over the smaller closed set outside this open neighborhood. These removals are relatively closed and locally finite, preserve the cone and exclude any double point.

It remains to check acausality of the bottom in the full development. If distinct bottom images $z,w$ satisfy $z\le w$, then $\tau(z)<\tau(w)$ by the strict increase used in (6). Write $z_j,w_j$ for their approximants. Take $z'\ll z$ sufficiently close. For large $j$,
$$
       z'\ll z_j,\quad z'\ll w_j,\qquad
                  \tau(p_j)-\tau(z')<c\rho .
$$
All connectors are in the band of (9), since they precede $p_j$ and $\tau$ is increasing. Therefore
$$
       c'(\tau(w_j)-\tau(z'))\le -R-T_{p_j}(z')
                                  \le C'(\tau(z_j)-\tau(z')).
$$
Taking $j\to\infty$ and then $z'\to z$ gives a contradiction. The compact spacelike acausal disk stays acausal after slight enlargement in its smooth spacelike chart slice. Otherwise a limiting pair would violate closedness of causal order and acausality, or a coinciding pair would contradict local acausality in a causally convex neighborhood. The enlargement may be kept strictly above $\Sigma$.

The pullback estimates give uniform bounds for lapse, inverse lapse, shift, spatial metric and inverse, and bounded normal deformation by the first derivative bounds. The side sign was checked above. The merged cumulative continuation theorem now gives an endpoint in $M_d$, contradicting (6) and (10). This finishes (1). $\square$

## 5. Consequences for the initial-data tests

On the fixed development, $\mathcal V_\Sigma$ has relatively compact sublevels on every $D^+(K)$ with $K$ compact. The assertion is relative compactness and does not require closed sublevels. The local upper semicontinuity (2) runs in the opposite direction from lower semicontinuity. For varying data, the following two finite tests follow.

* For fixed compact targets and a strict upper budget, (2) gives an open test, including continuous compact families of targets. One may use finitely many local competitor charts transported to nearby data, with no agreement required on overlaps.
* At a datum with a terminal indecomposable past of compact trace, every terminal generating curve for that past has costs tending to infinity. The divergence on escaping sequences from a common compact shadow is uniform under arbitrary small perturbations in the sense of (1). For a compact initial shadow one therefore obtains a finite regular region containing all points with a given budget, including their complete histories, uniformly for nearby data.

There is also a characterization at **one** fixed datum. The upper bound
$$
                 \sup_{y\in D^+(K)}\mathcal V_\Sigma(y)<\infty
$$
holds exactly when $D^+(K)$ is relatively compact, or equivalently when no terminal indecomposable past has initial trace contained in $K$ for closed compact $K$. For the last statement, an escaping sequence gives a limiting curve as in §3. Conversely from such a terminal past take points inside it advancing to arbitrarily high Cauchy levels. By advancing once inside the past, every causal initial predecessor belongs to $K$. This proves the characterization. It does not give an upper bound on the cost at compactly shadowed singularities, or an estimate on the **expanding** shadows needed for [the exterior test](event-exterior.md).
