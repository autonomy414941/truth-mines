# Finite-height limits of arbitrary escaping events

**Research proof for audit, 30 December 2026.** We prove a compactness statement for events in the dependence domain of a fixed compact set, with a fixed bound on the proper time from the initial slice. It works in one spacetime with timelike convergence, and along arbitrary sequences of marked vacuum data converging to residual centers. All statements are local to the bounded initial shadow. They are independent of the affine existence problem in the exterior.

## 1. Statement

Let $\Sigma$ be the smooth spacelike Cauchy slice of a smooth globally hyperbolic four-dimensional spacetime with $\operatorname{Ric}(U,U)\ge0$ for timelike $U$. Put $\tau=d(\Sigma,\cdot)$, where $d$ is the time separation, zero in the absence of chronological order. Take events $y_i$ escaping every compact set with
$$
          J^-(y_i)\cap\Sigma\subset K,\qquad
                      0<\tau(y_i)\le H                              \tag{1}
$$
for fixed compact $K\subset\Sigma$ and finite $H$. Write $P_i=I^-(y_i)$, $u_i=d(\cdot,y_i)$. A superscript $+$ means intersection with $J^+(\Sigma)$.

Alternatively, the events can be in varying developments $M_i$ with the marked data tending to those of $M$. Use subscripts on metrics and distances in this case. Require the usual smooth compact comparisons with the causal margins and uniform volume tightness in [complete rays, §2](complete-rays.md), after subselection. Escape then means leaving the comparisons through every fixed level. These conditions apply at one residual set of centers in the marked vacuum problem for **every** sequence converging to the center. The residual set may be taken relative to the whole space, an open patch, or one leading class.

**Theorem 1.** Pass to a subsequence on which the open pasts converge in the following sense. For some nonempty open past $P$, every compact subset of $P$ eventually lies in $P_i$, and every compact subset of the exterior of $\overline P$ eventually misses $\overline{P_i}$. Such a subsequence always exists. Every boundary point of $P$ starts a future-inextendible generator on the boundary, and $\overline{P\cap\Sigma}\subset K$. Define
$$
             u(p)=\sup_{q\in P}d(p,q),\qquad
             H(P)=\sup_{q\in P^+}\tau(q).
$$
Then on this subsequence, with the tail tightness retained,

* $H(P)=\lim\tau_i(y_i)>0$, and $\operatorname{vol}_i(P_i^+)\to\operatorname{vol}(P^+)$.
* On $\Sigma$ we have $u_i\to u$ strongly in $W^{1,1}$, with the induced boosts converging in $L^1$ on compact sets. The same holds locally on any fixed smooth spacelike Cauchy slice $Y$ strictly later than $\Sigma$, via comparison, and also locally in spacetime above $\Sigma$.
* On any one such slice, almost every $x\in Y\cap P$ starts a future-inextendible maximizing unit timelike geodesic $\gamma$ with lifetime $\ell=u(x)$ and
$$
                \gamma(t)\in P,\qquad u(\gamma(t))=\ell-t
                                          \quad(0\le t<\ell).       \tag{2}
$$
Here and below $Y$ can be $\Sigma$. Its initial velocity is $\nu T_Y+D^Yu$ where $\nu=(1+|D^Yu|^2)^{1/2}$, with $T_Y$ the future unit normal. On a further subsequence common to almost every such foot, the actual maximizing segments to $y_i$ converge on all compact proper-time prefixes. One subsequence works on countably many prescribed slices.

One may also take $P_i$ to be terminal indecomposable pasts (TIPs) with compact initial closures in $K$ and heights bounded by $H$, and $u_i$ their remaining times defined by the same supremum as for $P$. The geometric conclusions still hold, with heights in place of $\tau_i(y_i)$ and convergence of maximizing segments understood for cofinal approximating events.

We do **not** assume $P$ is indecomposable, minimal, or has a continuous $u$. In [minimal limits](minimal-limits.md) cofinality inside a minimal TIP led to uniform convergence for selected companions. The new point is to recover the time, its gradient and complete proper prefixes almost everywhere in the absence of that cofinality.

## 2. Past convergence and the lower bound

Choose a countable dense set in $M$. On a subsequence the comparison images of each of its points stabilize as to membership in $P_i$. Let $P$ be the union of chronological pasts of the eventually included points. By persistence of timelike relations every compact subset of $P$ is eventually included, using finitely many strict comparisons. If points of $\overline{P_i}$ tended to a point outside $\overline P$, a dense point still outside $\overline P$ just to its timelike past would have been eventually included. This is a contradiction. Every eventually included point itself lies in $\overline P$ by the definition. These observations give the two compact containments. They also show that every subsequential limit of points in $\overline{P_i}$ lies in $\overline P$.

Take causal curves from $K$ to $y_i$. On compact comparisons a limit curve is future inextendible by escape and stays in $\overline P$. Its past lies in $P$, giving nonemptiness and positive height. For each boundary point take approaching points in $P_i$ and follow causal segments to the targets. Their future-endless limit stays in $\overline P$ and cannot enter $P$, by the past property. Since an open past has achronal boundary, this gives the claimed null generator. In these arguments use the compact temporal slabs and their spatial margins, as detailed in [minimal limits, §2](minimal-limits.md). On any fixed slice $Y$ the boundary has zero spatial measure. A short positive generator point has a past cone with a solid interior wedge on the slice at the original point, so no boundary point is a density point of the boundary. In particular $\overline P\cap Y=\overline{P\cap Y}$, and the initial closure is in $K$. The same compact containments imply convergence of initial closures in Hausdorff distance. For the upper inclusion use compactness of $K$ and the preceding characterization of the limiting closure.

The indicators converge almost everywhere on each cut and in spacetime. The latter uses the local achronal graph property. On compact comparisons the metrics converge smoothly. All the positive-time pasts are inside the height and shadow bounds (1), up to the initial slice. The uniform tail bound used throughout is
$$
       \lim_{A\to\infty}\limsup_i\operatorname{vol}_i
       \big(P_i^+\setminus\{\text{comparison through level }A\}\big)=0.   \tag{3}
$$
This follows from normal volume comparison for one spacetime and from [complete rays, (2)](complete-rays.md) in the moving case. It yields the total-volume assertion by exhaustion. In (3) we can count the good region by arrival from $K$ within the compared slab. Any point on a causal path after leaving through the top of that slab is outside the good region, using the larger backwards comparison from the compact target patch before passage to the limit. No global time function common to all developments is assumed.

For $p_i\to p$ in a compact comparison we have
$$
                     \liminf_i u_i(p_i)\ge u(p).                       \tag{4}
$$
Indeed use slightly shortened timelike paths to interior points of $P$. This gives $H(P)\le\liminf_i\tau_i(y_i)$ and $u\le H$ above the initial slice. The function $u$ is lower semicontinuous, by the supremum formula, and its positive set is precisely $P$.

## 3. Recovering the full length

Fix a relatively compact slice patch $X\subset Y$, with a slightly larger comparison. For $Y>\Sigma$ we use the fixed patch itself in the comparison. It is acausal even for global competitors for large $i$, by the backwards causal margin from its closure to $\Sigma$ and smooth convergence of a temporal coordinate adapted to $Y$ on the requisite region. It would suffice to work on small patches. Use the fixed spatial measure on $X$ to compare all integrals. For almost every $x$ with $u_i(x)>0$ there is a unique regular maximizing segment $\gamma_{i,x}$ with initial velocity $\nu_i T_{Y,i}+D^{Y_i}u_i$. For $0<h<1$, over any measurable set $F$ of such feet its last fraction $h$ occupies spacetime volume at least
$$
               \frac{h^4}4\int_F u_i(x)\nu_i(x)\,d\mu_{Y_i}(x).
                                                                       \tag{5}
$$
Indeed in past unit polar coordinates from $y_i$ the volume ratio at radius $b$ to that at $u_i$ on the uncut segment is at least $(b/u_i)^3$ by timelike convergence. The radial flux at the slice is $\nu_i$. The segments are disjoint before the vertex by the maximizing corner argument. For cut and critical points see [expansion excess, §2](expansion-excess.md).

Call a foot bad at $(h,A)$ if at elapsed proper time $(1-h)u_i$ its segment has already left the comparison through $A$. Its whole last fraction is in the tail. From (3) and (5),
$$
        \lim_{A\to\infty}\limsup_i
                   \int_{\mathrm{bad}(h,A)} u_i\nu_i\,d\mu_Y=0.          \tag{6}
$$
On good feet with $u_i\ge a>0$ the initial velocities are uniformly bounded for fixed $h,A,a$. In a compact temporal comparison, $\log(dt/dr)$ along a geodesic has bounded derivative with respect to temporal time $t$, where $r$ is proper time. This follows from the geodesic equation and the bounded coordinate speeds of causal curves in temporal parametrization. The elapsed proper time is at least $(1-h)a$, so the initial temporal speed is bounded. In particular $\nu_i{\bf1}_{\{u_i\ge a\}}$ are uniformly integrable by (6).

For fixed $x$, consider good indices with $u_i(x)\ge a$. Along any subsequence on which $u_i(x)\to l$ extract a converging velocity. The segment through $(1-h)l$ exists in the background by the same compact temporal estimate, the comparison margin and smooth flow. Its endpoint belongs to $\overline P$. Thus $u(x)\ge(1-h)l$ by approximating the endpoint from inside $P$, or by using strict prefixes. For any $\delta>0$ choose $h$ with $hH<\delta$ and $a\le\delta$. It follows that the indicator of $u_i(x)>u(x)+\delta$ on the good indices tends to zero pointwise off the countable union of null exceptions. The bad indices have small measure by (6) as $A\to\infty$. Together with (4) this proves convergence in measure and in $L^1(X)$.

For the reverse height inequality take a subsequence along which $\tau_i(y_i)\to l$ and initial maximizing feet tend to $x_*\in K$. The smooth future normals have a common short prefix. Given any small $0<\delta<l$, at a common proper time $b<\delta$ on this prefix a fixed initial open ball about $x_*$ strictly precedes the normal events for all sufficiently large $i$. There $u_i\ge\tau_i(y_i)-\delta$. By convergence in measure $u\ge l-\delta$ almost everywhere on this ball. Since $\sup_{\Sigma}u=H(P)$, taking $\delta\downarrow0$ proves height convergence.

## 4. Gradients, the edge and the limiting rays

On the positive set of the slice distance, [the weak graph inequality](terminal-jang.md) gives
$$
     \operatorname{div}_{Y_i}(D^{Y_i}u_i/\nu_i)
                      \ge -\kappa_i-3/(\nu_i u_i),                    \tag{7}
$$
with $\kappa_i$ uniformly bounded on each fixed compact comparison. Here $\kappa=-\operatorname{tr} k+\max(0,\lambda_{\max}(k))$ with $k(X,Z)=-\mathbf g(\nabla_X T_Y,Z)$. The positive distance to a fixed event is locally Lipschitz in its positive set. Test (7) against $\chi\min(\epsilon,(u_i-a)_+)$ for $a>0$ and $0\le\chi\le1$ smooth with compact support on a slightly bigger patch $X'$ and identically one on $X$. As in [minimal limits, (7)](minimal-limits.md) this gives on letting $a\downarrow0$
$$
   \int_{X\cap\{0<u_i<\epsilon\}}|Du_i|\,d\mu_{Y_i}
        \le \tfrac12|\{0<u_i<2\epsilon\}\cap X'|_{Y_i}
              +C\epsilon+
             3\int_{X'\cap\{u_i>0\}}\min(1,\epsilon/u_i)\,d\mu_{Y_i}.    \tag{8}
$$
Use $t-t^2/\sqrt{1+t^2}\le1/2$ for $t\ge0$. The cutoff derivative costs at most $\epsilon\int|D\chi|$. This proves the zero extension is in $W^{1,1}$ by convergence of the positive truncations. The right side tends uniformly to zero. In fact at interior points of $P$ use (4) and at exterior points eventual exclusion. The missing boundary has zero slice volume. Apply dominated convergence along any $\epsilon_i\downarrow0$ and treat individual early terms separately.

Thus all the differentials are uniformly integrable on $X$ by §3. To show strong convergence we may take a subsequence with $u_i\to u$ almost everywhere. The limit belongs locally to $BV$ and is approximately differentiable almost everywhere. At any such convergence point with $u(x)>0$, every bounded cluster value of the differentials must equal the approximate differential. For bounded initial velocities use the smooth lower support given by the distance to a common short proper-time point of the maximizing segment plus the length of the rest. It has a common second derivative lower bound on a common neighborhood. Pass its lower quadratic inequality to the limit at almost every neighboring point, and test cones of positive opening in opposite directions at $x$. This identifies the linear part. For each velocity bound, errors above any fixed tolerance on those bounded velocities therefore have indicator tending to zero almost everywhere. The remaining measure tends uniformly to zero as the velocity bound increases. At exterior points both differentials vanish eventually. It follows that the differentials converge in measure, hence strongly in $L^1$ by uniform integrability. The distributional identity identifies their limit with the weak differential. This argument applies on every subsequence and proves the asserted strong convergence, including boost convergence.

For the spacetime assertion use small compact temporal boxes, slicing by the local time. Work inside slightly bigger boxes in $I^+(\Sigma)$. The short spacelike patches can be chosen globally acausal even with the moving metrics by compact backwards confinement and use of the background time coordinate. All the bounds for the integrals of spatial gradients just used are uniform in the slicing parameter. Indeed use (5) with $h$ fixed for $u_i\ge1$, and (8) with $\epsilon=1$ on the rest. By first variation on the positive set the full spacetime differential corresponds to the future unit velocity, so the normal derivative is $-\nu_i$. Off the positive set the differential is zero almost everywhere. This formula extends weakly across the edge by the same positive truncations, using the spatial estimates integrated in slice time. Slice convergence, convergence of the indicators and the uniform bounds now give the stated result by Fubini and dominated convergence.

Take almost everywhere convergence of lengths and initial velocities on the desired countable list of slices. At a positive foot fix $h\in(0,1)$ rational. For almost every such foot there is some $A$ with infinitely many good indices. Indeed on $u\ge a>0$ the measure of the set eventually bad at $(h,A)$ is bounded by the liminf of the measures of bad sets intersected with $u_i\ge a/2$, up to a null set. This tends to zero by (6). Increase $A$, take $a\downarrow0$ and intersect the resulting conull sets over $h$. The common limiting velocity thus gives a geodesic on every proper prefix through times $(1-h)\ell$. Each prefix maximizes by persistence of any longer competitor, and is in $P$ by advancing timelike to a later prefix in $\overline P$. Concatenation and passage to later parameters give (2). If the limiting geodesic extended through $\ell$, stability up to that compact segment, slightly extended, would keep the endpoints $y_i$ in a compact comparison. This contradicts escape. Smooth dependence on proper prefixes now gives convergence on them along the whole chosen subsequence. This proves Theorem 1 for events. $\square$

**Interior regularity along these rays.** For any ray obtained by the preceding convergence and any $0<t<\ell$ the distances $u_i$ are uniformly Lipschitz and semiconvex in a spacetime neighborhood of $q=\gamma(t)$ along the subsequence. To see this, timelike comparisons to the points of the approximating segments at $t\pm\epsilon$ show $u_i(q_i)\to\ell-t$ whenever $q_i\to q$. A divergent boost of a maximizing segment from $q_i$ would produce a short nonzero null step to $q'$ in the limit, with proper cost tending to zero. The corner at $q$ gives $d(x,q')>t$, contradicting $u_i(x)\to\ell$ by concatenation. Hence uniform short lower supports exist near $q$, as in [complete rays, §4](complete-rays.md). Uniform convergence to $u$ there follows from equicontinuity and convergence in measure. To see the pointwise identification, a continuous representative agreeing almost everywhere must agree everywhere by monotonicity of $u$ on timelike lines and approximation from both temporal sides. In particular the interior ray is in an open regular part even if $u$ is discontinuous elsewhere.

## 5. Terminal targets and what would give uniform convergence

For a TIP use events of a cofinal timelike chain in it. Their chronological pasts increase to it and their distances increase pointwise to its remaining time. Their initial shadows are in the given compact bound by advancing once. Their heights and volumes increase to the asserted ones by the definitions. The preceding argument for events in that single spacetime gives strong convergence on each cut and in spacetime to that remaining time. For varying TIPs first take the compact past limit as in §2, using future-endless curves in the pasts, or approaching the boundary from within. Now choose cofinal events separately for each $i$ to approximate the heights, volumes, compact interior inclusions, and the distances in $W^{1,1}$ on the first $i$ requested compact comparisons to accuracy $1/i$. Use a countable exhaustion of the interior of the limiting past and of the charts on each prescribed slice. The chosen events can be taken to escape, and the exterior exclusion is automatic. Applying the event result proves the TIP variant. An arbitrary single further cut can always be added to this construction.

A simple sufficient extra condition for locally uniform convergence and continuity of $u$ is that no subsequence has arcs of a fixed positive proper length escaping from their **first points** and ending at the $y_i$ (or anywhere in $P_i^+$). Indeed if $u_i(p_i)>u(p)+\delta$ for $p_i\to p$, take maximizing segments and stop at a fixed large comparison level. Any limit of these prefixes ends in $\overline P$ and has length at most $u(p)$. Thus by diagonal choice the escaping remainders have length at least $\delta/2$. For TIPs use approximating targets for the chosen $p_i$. Together with (4) this proves the sufficient condition, including convergence across the side. The same hypothesis makes remaining times uniformly small outside large compact comparisons. In the next [clock test](escaping-clocks.md) we derive necessary geometric conditions for precisely such a family of escaping arcs.

Compactness of $D^+(K)$ itself would eliminate the sequences in (1). Bounded height alone does not imply that compactness. For example deleting the causal future of a point in Minkowski space as in [the flat check](minimal-limits.md) leaves escaping points of finite height. That development is extendible. The proof here is a geometric limit argument and supplies no continuation of a maximal vacuum solution.
