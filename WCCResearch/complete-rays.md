# Complete maximizing observers characterized by proper-time excess

**Paper proof for audit, 30 December 2026.** The result below strengthens the infinite-height conclusion of [excess limits](excess-limits.md). In the smooth globally hyperbolic four-dimensional setting with timelike convergence, the following two conditions are equivalent.

* Interior observers can gain unbounded proper time over the boundary of a fixed relatively compact open set on the initial slice.
* A future complete maximizing timelike geodesic can remain in its domain of dependence forever.

There is no assumption of timelike or null completeness elsewhere. A finite-time failure of global continuation or a finite-height terminal past would not imply either condition. The argument gives many complete geodesics at once. In the marked smooth vacuum problem it also applies to sequences of changing developments at a residual set of data.

## 1. Statement

Let $\Sigma$ be the connected noncompact smooth spacelike Cauchy hypersurface, $T_\Sigma$ its future unit normal, $h$ its induced metric and $k(X,Y)=-\mathbf g(\nabla_XT_\Sigma,Y)$. Use time separation $d$ and $\tau=d(\Sigma,\cdot)$ in the actual spacetime, zero outside chronological order. For a subset $A\subset\Sigma$, let
$$
           D^+(A)=\{p\in J^+(\Sigma):J^-(p)\cap\Sigma\subset A\}.
$$
Take a nonempty relatively compact open $B\subset\Sigma$. Write
$$
         E(B)=\sup_y\left(\max_{\overline B}d(\cdot,y)
                                     -\max_{\partial B}d(\cdot,y)\right),
   \qquad H(A)=\sup_{y\in D^+(A)}\tau(y).
$$
A timelike ray here is a future unit timelike geodesic each of whose segments realizes time separation between its endpoints. There is **no orthogonality requirement** on its initial velocity.

**Theorem 1.** The following assertions are equivalent.

1. $E(B)=\infty$.
2. $H(B)=\infty$.
3. There exists a future timelike curve of infinite proper time in $D^+(B)$.
4. There is a future complete timelike ray from $\Sigma$ in $D^+(B)$.
5. Some nonempty open $X\subset B$ has, from volume almost every $x\in X$, a future complete timelike ray in $D^+(B)$.

For a nonempty compact $K\subset\Sigma$, assertions 2 through 5 with $K$ in place of $B$ are also equivalent. The open set in 5 is still open in $\Sigma$. For a future-inextendible timelike curve $\gamma$ starting on $\Sigma$, the condition on its domain is equivalent to $I^-(\gamma)\cap\Sigma\subset A$, since one can advance timelike after any causal arrival. In 5 each ray may be taken as a limit of maximizing segments to a given sequence witnessing 1, or to a sequence with $\tau\to\infty$ witnessing 2 for the compact case. Subselection is allowed.

**Theorem 2.** In the topology of the marked constraint data there is one residual set of centers $d_0$ with the following property. Suppose $d_i\to d_0$ are arbitrary marked data. If the excesses for $B$ in their respective maximal developments tend to infinity, all five conclusions hold at $d_0$. If $H(K)\to\infty$ in the varying developments, conclusions 2 through 5 for $K$ hold there at $d_0$. This is simultaneous for all the indicated initial regions. In particular, **absence** of the corresponding complete ray at a generic center implies a finite uniform bound on a full neighborhood of that center for that fixed region. One may use the full space, an open patch or a leading class with its relative topology. The residual set is relative to the chosen space.

More precisely, take a sequence of events witnessing divergence. Pass to the subsequence defining the open past $P$ of [excess limits, §2](excess-limits.md), using an auxiliary $B$ strictly containing $K$ in the compact case. On **any** smooth spacelike Cauchy slice $S=\Sigma$ or strictly to its future, almost every point of $P\cap S$ starts a complete timelike ray in $P$. If the targets belong to one fixed open past $P_*$ in the same spacetime, all these rays remain in $P_*$. Thus the conclusion localizes to subpasts and the initial open set need not be chosen uniformly in the sequence.

## 2. The finite spacetime volume that is needed

For a compact initial set $K_1$ and $R<\infty$ put
$$
        \mathcal V(K_1,R)=D^+(K_1)\cap\{0<\tau\le R\},\qquad
                       \theta=(-\operatorname{tr}_h k)_+ .
$$
Use all maximizing normals $G(x,t)=\exp_x(tT_\Sigma)$ from $K_1$. Up to a null set they parametrize this region on a subset of $K_1\times(0,R]$. Their volume Jacobian satisfies $J(x,t)\le(1+t\theta(x)/3)^3$ up to cut. In particular
$$
    \operatorname{vol}\mathcal V(K_1,R)
       \le \int_{K_1}\int_0^R(1+t\theta(x)/3)^3\,dt\,d\mu_h(x)<\infty .       \tag{1}
$$
This is the ordinary normal comparison, as proved in [the finite comparison, §2](expansion-excess.md). The common property of the whole shadow in $K_1$ is sufficient. Even the existence of a maximizing foot there suffices if the region in (1) is enlarged accordingly.

Here is the **uniform tail statement** used below. Fix a smooth Cauchy time of the background with zero slice $\Sigma$, and use a compact exhausting comparison through each positive level from $K_1$, with spatial and time margins. Outside these sets the volumes in (1) tend to zero. This follows at once from (1) in the fixed spacetime. For varying data at the centers of Theorem 2, after a single subselection we have
$$
   \lim_{A\to\infty}\limsup_{i\to\infty}
      \operatorname{vol}_i\big(\mathcal V_i(K_1,R)
                 \setminus\{\text{comparison through level }A\}\big)=0 .    \tag{2}
$$
One can take the sets inside the comparison to consist of the part reached from $K_1$ in comparison time $\le A$. The assertion holds with any larger compact initial ball in place of $K_1$.

To see this, take the common residual centers in [excess limits, §7](excess-limits.md). The compactified full lifetimes of the future unit normals converge in local $L^1$ of the labels, so we may take convergence almost everywhere on the whole marked slice along the subsequence. The analytic selection is also proved in [DurationLimits.lean](DurationLimits.lean) for a finite measure with a strictly positive integrable density in the marking. The lower semicontinuity needed there comes from comparison on each proper compact prefix, including beyond cuts. Let the full durations be $e_i(x)\to e(x)$. In the integral in (1) keep the parameters that are defined in their respective spacetime and whose events are outside the chosen comparison. For almost every $(x,t)$ with $t>e(x)$ the parameters are eventually undefined. For $t<e(x)$ the proper prefix converges in a sufficiently large compact comparison, hence the parameters are eventually inside one such comparison. Equality $t=e(x)$ costs zero product measure. The upper density bound on $K_1\times(0,R]$ is uniform and integrable. Reverse Fatou followed by dominated convergence in the comparison size proves (2), without any assertion of stability at an individual finite spacetime end.

Throughout use comparisons with the ordinary causal margin from [minimal limits, §2](minimal-limits.md). In particular all causal paths from $K_1$ stay in the comparison until they pass its top, and cannot pass out through a spatial side before this. For the no-return use of this statement one may take compact **initial portions of the paths** instead of the coordinate sets in (2). More precisely count points in the good region if they admit a causal arrival from $K_1$ confined through level $A$. To justify that a different path to such a point does not leave, enlarge the compact comparison to include the full past of its compact target patch down to $\Sigma$ with margins. Backward causal confinement from that patch follows by the same first-exit argument. This enlarged region has a temporal coordinate, so a causal path arriving at the original point from $\Sigma$ stays through level $A$. These choices can be made for every fixed integer $A$ before diagonal passage. Only paths with a predecessor on the initial slice will be used.

## 3. Transport of almost all feet

Write $y_i$ for the targets, $u_i=d_i(\cdot,y_i)$ for time separation in the respective developments (also use this notation for a constant sequence of metrics), and
$$
    L_i=\max_{\overline B}u_i,\qquad D_i=L_i-\max_{\partial B}u_i\to\infty .
$$
In the compact case take $J^-(y_i)\cap\Sigma\subset K\subset B$ and $L_i=D_i=\tau_i(y_i)\to\infty$. We first need a fixed small compact initial patch $X$ with nonempty interior in $B$ and
$$
                      u_i(x)\ge L_i-C\quad(x\in X) .                 \tag{3}
$$
For a direct construction take maximizing feet $x_i\in B$ and their future normal maximizing segments to $y_i$. They have a common short regular prefix and, on subselection, converge there to the normal from a limiting foot in $\overline B$. Choose a fixed small positive proper time on this prefix. All points of a fixed spatial neighborhood of the limiting foot chronologically precede the corresponding events for large $i$. Reverse triangle gives (3), including at the limiting foot, so that foot cannot be on $\partial B$. In the compact case this whole neighborhood lies in $K$.

More generally use any compact patch $X\subset S\cap P$ on a slice as in Theorem 2. It satisfies (3) by the past construction. If $S$ is strictly later, the patch lies in $I^+(B)$ with a strict margin. Use compact comparison images in the varying case. For large $i$ the patches are spacelike and acausal even for global competitors, by compact past confinement down to $\Sigma$.

For almost every $x\in X$ follow the unique maximizing segment $\gamma_{i,x}$ from $x$ to $y_i$, at future proper time $r$ from $x$. Measurability, uniqueness, the negligible critical set on $S$ and the polar change of variables are justified in [the finite comparison, Lemma 2](expansion-excess.md). Work on a common full-measure set in $X$ by deleting the countable union of exceptions, with the limiting spatial volume on $S$ as reference. The starting velocity is
$$
               \nu_i T_{S,i}+D^{S_i}u_i,\qquad
                  \nu_i=(1+|D^{S_i}u_i|^2)^{1/2}.
$$
The important facts on $0\le r\le R$, with $R$ fixed and $i$ sufficiently large, are
$$
\begin{split}
   J_i^-(\gamma_{i,x}(r))\cap\Sigma&\ \subset B,\qquad
            \tau_i(\gamma_{i,x}(r))\le C+r,\\
    d\operatorname{vol}_i(\gamma_{i,x}(r))
       &\ \ge\ (1-R/(L_i-C))^3\,\nu_i(x)\,dr\,d\mu_{S_i}(x).          \tag{4}
\end{split}
$$
In the compact case the initial shadow lies in $K$. Indeed $u_i(\gamma_{i,x}(r))\ge L_i-C-r>\max_{\partial B}u_i$. The connected initial shadow meets $B$ and misses $\partial B$. Hence its maximizing foot is in $B$, and concatenating to the target bounds $\tau_i$ by $L_i-u_i(\gamma_{i,x}(r))$. The density inequality means the pullback on these disjoint segments. It uses the point polar Jacobian viewed backward from $y_i$ and its cube-root concavity. No control of the angular derivative of a chosen endpoint is used.

For every positive integer $n$, let $A$ be a large Cauchy comparison level. If the point at proper time $n$ has already left the comparison through level $A$, the whole piece at $n\le r\le n+1$ stays outside, by the margin in §2. Let $X_{i,n,A}$ be these bad feet. The volume bound (4) with $R=n+1$, smooth convergence of the initial measures and (2) with $K_1=\overline B$ give
$$
                \lim_{A\to\infty}\limsup_i
                      \int_{X_{i,n,A}}\nu_i\,d\mu_S=0 .              \tag{5}
$$
All sets here can be taken measurable by the regular polar pieces. For example the actual condition on the segment may use its first hitting of the closed comparison level, or an increase of that level by one with a compact margin.

For each $\epsilon>0$ choose an increasing sequence of levels $A_n$ with the integrals bounded by $\epsilon 2^{-n}$ for $i\ge i_n$, taking the integers $i_n$ strictly increasing and $i_n\ge n$. At index $i$ exclude all the bad feet for $i_n\le i$. The remaining set has measure at least $|X|_S-\epsilon$ since $\nu_i\ge1$. The set of feet retained at infinitely many indices has measure at least this much. For each such foot the initial velocities along those indices are bounded. Otherwise convergence on a compact comparison through the first proper-time unit would give a null limit with proper length one. More explicitly, on the compact temporal chart the derivative of $\log(dt/dr)$ with respect to chart time $t$ is bounded by the uniform connection and causal slope bounds. A divergent initial time component would force the elapsed proper length through that whole level to tend to zero.

Extract convergent velocities for that foot. For every $n$ the corresponding segments stay in a fixed compact comparison up to proper time $n$, so the limiting unit timelike geodesic exists that long. This uses the same velocity estimate, smooth flow and continuation within the comparison margin. It maximizes on every segment by persistence of any strictly longer competitor. All its future points belong to $\overline P$ by the fixed-prefix bounded-deficit test of [excess limits, §2](excess-limits.md), hence to $P$ by advancing timelike. A timelike initial predecessor of any prefix persists as a predecessor of the corresponding approximating endpoints and must belong to $B$ (to $K$ in the compact case). Advancing once more turns a causal predecessor into a timelike one. This proves confinement to the indicated domain. If all targets belong to a fixed open past $P_*$ each limiting prefix is in $\overline{P_*}$, thus in $P_*$ by the same argument.

Let $\epsilon\downarrow0$ along a countable sequence and exhaust $P\cap S$ by patches. This proves the almost-everywhere claim and the hardest implications of both theorems. For the reverse implications one complete ray gives a curve of infinite length, which implies $H=\infty$. For $y\in D^+(B)$ the boundary maximum is zero and the interior maximum is $\tau(y)$, giving $E(B)\ge H(B)$. The neighborhood statement follows by taking a contradicting sequence in a decreasing countable neighborhood basis, with unbounded choices of targets. $\square$

**A useful strengthening of (5).** On each patch the $\nu_i$ are uniformly integrable in the fixed spatial measure. The whole integral is bounded by (1) and (4) on a unit interval, and on the good feet for $n=1$ the velocities have a common bound depending on $A$ by the temporal argument. Use (5) on the complement and then handle each of the finitely many early indices on its own. By local Lipschitz continuity each early positive distance has bounded derivative on compact positive subpatches. Only the tail where (3) gives positivity on the entire compact patch is relevant here. These conclusions yield strong local gradient compactness as described below.

## 4. Common convergence of the maximizing segments

For a fixed cut $S$, or countably many prescribed cuts, one can use a common subsequence, rather than allowing different subsequences at different feet. On compact subsets of $S\cap P$,
$$
              f_i=L_i-u_i\longrightarrow f
                        \quad\text{strongly in }W^{1,1}_{\rm loc}.       \tag{6}
$$
For almost every foot in $S\cap P$ the segments then converge on **every** proper-time compact interval to the indicated complete ray, and their initial boosts converge in local $L^1$.

Here are details. On compact patches the $f_i$ are uniformly bounded by (3) and nonnegativity from the initial shadow comparison. Their gradients are uniformly integrable by (5). Take a local $L^1$ and almost everywhere converging subsequence by compactness in bounded variation, on a countable exhaustion within slightly larger compact patches. The limit is approximately differentiable almost everywhere. At a point of convergence and approximate differentiability any bounded subsequence of the covectors $D^{S_i} f_i$ (read as differentials on the same chart) has only the approximate differential of $f$ as a possible cluster point. Indeed use the segment from the foot to a fixed short positive proper time and then the rest to $y_i$. The negative local distance to that short-time point, plus a constant, is a smooth upper support. Bounded initial velocities give a common neighborhood and second derivative upper bound. Pass the quadratic support inequality to the limit at almost all comparison points. Approximate differentiability forces equality of the candidate linear part and the approximate differential by testing cones of positive opening in opposite directions.

This implies convergence of the differentials in measure. For a fixed velocity bound the set where the bound holds but the differential differs from the candidate by a fixed tolerance has indicator tending to zero almost everywhere. The rest has uniformly small measure as the bound increases. Uniform integrability and Vitali convergence now give strong $L^1$ convergence, identifying the limit as the weak differential and proving (6). The same holds for the boosts. Pass to one more subsequence with almost everywhere convergence of the initial velocities. The argument of §3 applies on this subsequence, so the unique limiting velocities at almost every foot give complete rays. Smooth dependence on each of their compact prefixes gives the full assertion.

There is also regularity near each **strictly positive** point of one of these limiting rays. Fix a good foot $x$, a time $t>0$ and $q=\gamma_x(t)$. On a small spacetime neighborhood of $q$ the initial velocities of all segments maximizing to $y_i$ are uniformly bounded for large $i$. Otherwise take $q_i\to q$ with unbounded boosts. Timelike comparisons with $\gamma_{i,x}(t-\epsilon)$ and $\gamma_{i,x}(t+\epsilon)$ give $f_i(q_i)-f_i(x)\to t$. Normalize the offending segments by a fixed timelike frame. At a short fixed positive parameter they tend to a point $q'$ a nonzero null step from $q$, with proper length of that step tending to zero. The corner at $q$ gives $d(x,q')>t$. Persistence of a strictly longer competitor contradicts $f_i(q_i)-f_i(x)\to t$ by concatenating at the approximating $q'$ points. The velocity bound gives common local Lipschitz and semiconcavity estimates on a smaller neighborhood from the same short supports. This reasoning does not require an extension of the metric past any finite end of a different geodesic.

## 5. Minimality among pasts of infinite height

Within **any** open past $P_*$ of infinite height and relatively compact initial footprint, there exists an open past $Q\subset P_*$ of infinite height minimal among all such pasts by inclusion. Each such $Q$ is a TIP generated by a complete timelike ray. This does not assert minimality among all TIPs. In particular it does not rule out contained TIPs of finite height.

To see existence, take a decreasing chain of infinite-height pasts in $P_*$. A countable subchain suffices to test open pasts as lower bounds. In fact in a strict inclusion between open pasts some point of a fixed countable dense set in the larger one is outside the closure of the smaller one. Advance a point of the difference slightly to the future inside the larger past, and then use openness. For each dense point excluded from some member choose such a member. Take successive minima in this list, repeating the final one if the list is finite. If an open past belongs to all the selected pasts and has a point outside some chain member, its open difference from that member's closure contains a dense point that should have been excluded by a selected member. This is all the cofinality needed here.

In the $i$th selected past choose $y_i$ with $\tau(y_i)>i$. All initial predecessors of each $y_i$ lie in the compact initial closure of $P_*$, by advancing once inside that open past. The compact case of §3 gives a complete timelike ray lying in every selected past. The past of this ray has infinite height, so by the preceding dense-point argument it is a lower bound for the chain. Zorn gives the claimed minimal $Q$.

For every such $Q$ and every compact $C\subset Q$ there exist $T_C,C_1<\infty$ such that
$$
     y\in\overline Q,\quad \tau(y)>T_C
        \quad\Longrightarrow\quad
      C\subset I^-(y),\qquad
      \sup_{x\in C}(\tau(y)-d(x,y))\le C_1.                           \tag{7}
$$
Indeed otherwise take a sequence violating the conclusion at unbounded $\tau$ and unbounded upper deficit. All chronological initial predecessors are in $Q$, and causal ones are in the compact initial closure by approximation on the spacelike slice, or one may approximate the targets by points of $Q$ with arbitrarily small changes of the clock and the deficits on $C$. Use (3) and the compact-case extraction in §3, with $B$ a fixed neighborhood of that closure. The resulting bounded-deficit past $P$ is contained in $Q$ by chronological comparison with the targets. It contains a complete ray, hence has infinite height and equals $Q$ by minimality. But the construction bounds the deficits on every compact subset of $P$ from above. For a compact before the marked slice, each point of $P$ precedes some point of $P$ on or above the slice, and finitely many such comparisons suffice. This proves (7). Taking the past of the extracted ray gives the asserted TIP identity. Taking (6) on any given initial or later cut gives complete maximizing rays generating that **same** $Q$ from almost all its interior points.

These arguments separate two cases for a compact-trace past in the censorship problem. Finite height makes the timelike distance bounded on all of it. Otherwise there is a subpast satisfying (7) and swept from almost all its initial footprint by complete timelike maximizers. Any exclusion based on signals from trapped surfaces passes downward by inclusion. The conclusion concerns timelike length in the compact-trace domain. It gives neither a complete observer in the asymptotic end nor an estimate of the post-crossing affine lifetimes there.
