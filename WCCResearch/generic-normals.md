# A distinguished incomplete normal at residual vacuum data

**Research proof for audit, 30 December 2026.** This uses the actual marked smooth vacuum constraint space. On the finite-height branch a single future normal geodesic carries the greatest limiting proper time for each listed compact initial set, and every maximizing segment to a late event of nearly that height converges to it on all proper prefixes. This holds also along arbitrary nearby data. The terminal region need not be minimal, indecomposable or prescribed in advance. We obtain an additional strict inequality for every positive terminal distance to the largest region.

## 1. Conclusion

Use the space $X$ of marked data of the research draft, an open subset, or any one leading-tail class with its relative topology. Use the smooth maximal globally hyperbolic vacuum development, the marked Cauchy surface $\Sigma$, and the sign and time-orientation conventions in [normal selection](normal-selection.md). Fix any countable list of compact sets $K$ in the marked $\mathbb R^3$, for instance all closed balls with rational centers and radii. Define
$$
    \tau=d(\Sigma,\cdot),\qquad
    H_K=\sup_{D^+(K)}\tau,\qquad
    H_\infty(K)=\lim_{A\to\infty}
      \sup\big(\{0\}\cup\{\tau(y):y\in D^+(K),\ T(y)\ge A\}\big),    \tag{1}
$$
using zero for an empty supremum of nonnegative heights. $T$ is any Cauchy temporal function zero on $\Sigma$ increasing to infinity along future endless curves. On the finite-height branch use $\mathscr T_K$ for the family of all nonempty unions of TIPs with closed initial trace contained in $K$. Use $Q_K$ for their union and $H(P)=\sup_{P\cap J^+(\Sigma)}\tau$ for the height of a past. If $\mathscr T_K$ is empty set $Q_K=\varnothing$, with zero height.

**Theorem 1.** At a common residual set in $X$, for each listed $K$ with
$$
         H_K<\infty,\qquad D^+(K)\ \text{noncompact},
$$
the following statements hold. Write $H=H_\infty(K)$.

1. $H=H(Q_K)>0$. There is exactly one point $p\in\Sigma$ attaining $u_{Q_K}(p)=H$, where $u_R=\sup_{y\in R}d(\cdot,y)$. The unit future normal geodesic $\gamma$ from $p$ has **actual maximal lifetime** $H$. For all $0\le t<H$,
$$
    \gamma(t)\in Q_K,\qquad
    \tau(\gamma(t))=t,\qquad u_{Q_K}(\gamma(t))=H-t.                 \tag{2}
$$
The past $R=I^-(\gamma)$ is the **least** member of $\mathscr T_K$ of height $H$ under inclusion. It is a TIP. It need not be minimal among all TIPs.
2. Along **any** sequence of data $d_i\to d$ in $X$, the same $K$ has eventually noncompact dependence region and uniformly bounded $H_{K,i}$. Moreover $H_{\infty,i}(K)\to H$. Every sequence of maximizing feet for $Q_{K,i}$ converges to $p$, their actual normal lifetimes tend to $H$ and their geodesics converge on all compact proper prefixes. For **any** escaping events $y_i\in D_i^+(K)$ with $\tau_i(y_i)\to H$, all choices of maximizing segments from $\Sigma_i$ to $y_i$ converge in the same way. In particular, given $\epsilon>0$, their proper lengths remaining after leaving a sufficiently large fixed comparison are less than $\epsilon$, uniformly for nearby data and sufficiently late events with height sufficiently close to $H$.
3. For every $P\in\mathscr T_K$ with $D(P,Q_K)>0$,
$$
                    H(P)+D(P,Q_K)<H.                              \tag{3}
$$
For each $\delta>0$ the difference in (3) is bounded below by a uniform positive number for all such $P$ with $D(P,Q_K)\ge\delta$, even on all sufficiently close data with their respective $Q_{K,i}$ and heights. Equivalently, for each $\delta>0$ there are $\eta>0$, a compact comparison and a neighborhood such that, for **all** data there, events $x\ll y\in D^+(K)$ after that comparison with $d(x,y)\ge\delta$ satisfy
$$
                    \tau(x)+d(x,y)\le H_\infty(K)-\eta .            \tag{4}
$$
In the last formula $H_\infty$ is evaluated at the current datum. The separation threshold in one of the two uniform formulations may be decreased when deducing the other.

Here escape and comparison across developments have the meaning in [finite shadows](finite-shadows.md). In part 2 one may fix the background and take the same spacetime throughout. Noncompactness without finite height is a different branch, treated by [complete rays](complete-rays.md). This theorem does not assert existence of a trapped surface or estimate the affine lifetime of an incoming null generator.

## 2. Open patches and continuity at the centers

$H_K$ is lower semicontinuous. For a strict positive-height test advance the starting point of the comparison along a timelike path if necessary and move the target slightly to its past, retaining the strict length. Its causal initial footprint is now inside the open interior of $K$, since it is in the chronological past of the original target. The compact causal past to $\Sigma$ and the strict margins persist by smooth Cauchy stability. This proves the assertion, using $D^+(K)=\{y\in J^+(\Sigma):J^-(y)\cap\Sigma\subset K\}$.

Delete the boundaries of the closed tests $H_K\le n$, $n$ a positive integer. At each remaining datum of finite height there is an open neighborhood with a uniform such bound. By [finite locality, §4](finite-locality.md) noncompactness of $D^+(K)$ is closed and equivalent to the existence of a TIP as above. Delete its frontier as well. We may therefore work on the open patches where both conditions hold uniformly. All uses of category are in the actual Baire spaces, see [DataBaire.lean](DataBaire.lean) and [TailClass.lean](TailClass.lean).

On a patch with $H_K\le n$ we have $\mathscr T_K=\mathscr T(K,n)$, in the notation of [terminal space](terminal-space.md). An escaping sequence of events in $D^+(K)$ gives after subselection a limiting member with height equal to the limit of the event heights by [finite shadows](finite-shadows.md). Conversely any member gives escaping events with heights approaching its height, by chronological advancement to later and later events in the past. Thus $H_\infty(K)=H(Q_K)$. Use [clock constraint](clock-constraint.md) for the fixed pairs $(K,n)$ to take a dense $G_\delta$ of centers $G$ where the greatest regions converge, including their heights and their time functions strongly in local $W^{1,1}$, for arbitrary sequences of nearby data. We may take the centers common to all listed $K,n$.

Let $M(d)$ be the compact set of maximizing feet for $Q_K$ on the initial slice. It lies inside $\operatorname{int} K$, since $u_{Q_K}>0$ exactly on the open past and the initial trace lies in $K$. Along arbitrary sequences approaching $d\in G$ the upper graph property holds
$$
                  p_i\in M(d_i),\quad p_i\to p
                          \quad\Longrightarrow\quad p\in M(d).     \tag{5}
$$
For clarity, the short smooth lower supports of (4) of [normal selection](normal-selection.md) hold with a common constant in spacetime around these feet by the compact normal comparison and positive limiting height. Passing almost everywhere using the strong convergence gives the same lower bound almost everywhere near $p$, with value $H$ at the center of the supporting polynomial. Take good points strictly to the future of $p$ converging to it. Monotonicity gives $u_{Q_K}(p)\ge H$. The same proof applies to the starts of normal maximizing segments to escaping events of heights tending to $H$, using the moving limit of their chronological pasts inside $Q_K$. For these segments the supporting inequalities follow directly by stopping at a short fixed proper time and adding the remaining segment length.

## 3. Density on the marked space

Work on one of the open patches of §2. Let $e_d(x)$ be the full proper lifetime in the maximal development for the unit future normal from $x$. It is jointly lower semicontinuous by compact comparison of every defined prefix. For every positive integer $m$ the tests
$$
        \operatorname{diam}M(d)<1/m,\qquad
        e_d(x)>H_\infty(K)-1/m\quad (x\in M(d))                    \tag{6}
$$
are therefore relatively open on $G$, by (5), compactness of $K$ and continuity of the height there. We show their conjunction is dense on $G$.

Take a countable family of smooth cutoff functions supported in $\operatorname{int} K$ such that each compact subset of $\operatorname{int} K$ is in the interior of the one-set of some cutoff. An exhaustion suffices. For each cutoff use the graph changes (1) of normal selection with all rational parameters. For each fixed change the map from the original datum to the induced data on that graph is a homeomorphism of open subsets where defined, with identical data outside the support, by [finite locality, §6.1](finite-locality.md). Restrict to where the starting and resulting data are in the patch. This is valid also in one fixed leading-tail class, since the same compact agreement holds in both directions. The new marked data have the same maximal development with the new Cauchy embedding. In particular the operation respects the full nonlinear vacuum constraints.

For **each** graph with support inside $\operatorname{int} K$, a TIP has trace closure in $K$ exactly when it did before, since this is precisely avoidance of all initial labels outside the closed set $K$ and those spacetime points have not moved. Thus the collection of pasts and $Q_K$ are unchanged in this spacetime. The same applies to unions. The unrestricted collection here is important. A separate numerical height cap need not be invariant when the slice changes.

In any nonempty open subpatch take $d\in G$ whose images under all the listed rational changes belong to $G$ whenever defined in the patch. This is possible since each relevant inverse image of the complement is meagre and the family is countable. Choose a cutoff equal to one near $M(d)$. For a sufficiently small parameter ball all graphs are defined and have data in the subpatch. By Theorem 1 of normal selection and openness of its finite tests in parameter, (6) holds for some rational parameter there. This proves the density. This step uses no claim that the full-measure set of good parameters itself contains a rational point.

Intersect over $m$. Since $G$ contains a dense $G_\delta$ and the tests are relatively open dense, this gives a residual subset of the patch. By §2 of normal selection, $e_d(x)\le H_\infty(K)$ at each maximizing foot, so on this residual set the unique maximizing normal has lifetime $H$ and satisfies (2). Take the countable intersections over the listed bounds and $K$, using that a relatively meagre subset of an open set is meagre in the full space. The frontiers deleted in §2 cost only a meagre set.

## 4. The least past at the limiting height

Let $P\subset Q_K$ be a member of height $H$. Choose events of $P$ with $\tau\to H$ escaping, and maximizing normals from the initial slice. Every limit of starting feet belongs to $M(d)$, by the last assertion of §2. Hence all normals converge to $\gamma$ on every proper prefix, since its actual lifetime is $H$. For each $t<H$, choose a slightly later proper prefix. Its approximating points are in $P$, so $\gamma(t)$ lies in $P$ by a strict comparison. This proves $R\subset P$. Conversely $R$ itself lies in $Q_K$ by (2) and the past property, is terminal by the actual lifetime assertion and has height $H$. This proves leastness.

For moving data the same argument using (5) proves convergence of maximizing feet and of all indicated maximizing segments. The lifetimes of maximizing normals for $Q_{K,i}$ are bounded above by $H_{\infty,i}(K)$ and bounded below in the limit by the lifetime at the center. This proves convergence of actual lifetimes as well. For a segment to one of the late events and $0<\epsilon<H$, the prefix of length $H-\epsilon/2$ lies eventually in a compact comparison including a neighborhood of this fixed prefix. The total length tends to $H$. This proves the uniform version for segments by contradiction along sequences escaping successively larger comparisons, with neighborhood sizes and height errors tending to zero. Comparisons have the usual past margins from [complete rays, §2](complete-rays.md). In particular the assertion only bounds the remaining length of the specified maximizing segments.

## 5. Strict separation from positive terminal gaps

If $P\in\mathscr T_K$ has $L=D(P,Q_K)>0$, then $H(P)+L\le H$ by the remaining-time comparison. Suppose equality holds. Take escaping $y_j\in P$ with $\tau(y_j)\to H(P)$ and maximizing segments from $\Sigma$ at $p_j$. Then
$$
                H\ge u_{Q_K}(p_j)\ge \tau(y_j)+L\to H.
$$
Any limit of the feet maximizes $u_{Q_K}$ by the short-prefix argument in §2, here applied to near-maximizing feet as in §2 of normal selection. Thus $p_j\to p$. But these are normal geodesics of lengths tending to $H(P)=H-L<H$, so their endpoints converge to the **ordinary spacetime point** $\gamma(H-L)$, contradicting escape. This proves (3), including for decomposable $P$.

If no uniform lower bound held with $D\ge\delta$ along data tending to the center, take limits of the violating pasts by [terminal space](terminal-space.md). Heights converge and directed distances are upper semicontinuous by [clock distance, §2](clock-distance.md). The limit therefore violates (3). For (4) use the same contradiction with escaping pairs. The limiting past $P$ of the starts has height $\lim\tau_i(x_i)$. The limiting past of the ends lies in $Q_K$ and is at directed distance from $P$ at least the limiting segment length, by chronological concatenation and strong convergence of the remaining times. This again contradicts (3). Conversely one may approximate a gap for a past of height $H(P)$ using late starts of height approaching $H(P)$ in that past and targets in $Q_K$ with available time at least the gap up to an arbitrarily small loss. Such targets are after the same comparison by the past margin, or one can start beyond the larger compact past of that comparison. This gives the equivalence with the stated tolerance convention. $\square$

As one application, if a longest escaping clock of length $\Lambda>0$ exists here, with starting minimal TIP $P_0$ and limiting pasts $P_s$ from (4) of [clock distance](clock-distance.md), then for every $s<\Lambda$,
$$
                   H(P_s)<H-\Lambda+s .
$$
For $s\le\Lambda-\delta$ the inequality has a uniform positive margin. Thus it is not enough to find late pairs with large time separation. To saturate the available limiting height, a fixed positive-duration late segment must give up a definite amount of the proper time from the initial surface.

The proof selects a timelike ray intrinsic to each marked compact test at residual centers. It leaves possible obstructions with a strict height deficit, compact-trace singularities of finite height even with zero gap, and the problem of quantitative control along the exterior null boundary.

## 6. A check with a continuum of equal maxima

In Minkowski space let $M=\{(t,x):t<h+|x|\}$ for $h>0$, with $\Sigma=\{t=0\}$. This is a globally hyperbolic vacuum development with a smooth extension and with the same Cauchy surface in that extension. Thus it only tests the geometric steps. For the marked closed ball $K$ of radius $h+2b$, $b>0$, $D^+(K)$ in the development is given above the slice by $t+|x|\le h+2b$. The possible limiting boundary events of escaping sequences are $(h+|y|,y)$ with $|y|\le b$. Each is attained as a limit. The largest limiting height is $h+b$ and its maximizing normal feet make up the **whole sphere** of radius $b$. An unqualified uniqueness assertion for every marking would already fail at this step.

Choose the cutoff in (1) of normal selection equal to one near that sphere and supported inside the open ball defining $K$. For small changes every maximum is still attained in that collar. One may check this directly by the uniform bound of the flat time separations away from the maximizing feet, or by §3 of that note. For small parameters and $|y|$ near $b$ the normal foot of the limiting event on the affine piece of the new surface has label
$$
            x_y=y-\frac{h+|y|-c-a\cdot y}{1-|a|^2}a
$$
and the corresponding limiting separation is $(h+|y|-c-a\cdot y)/\sqrt{1-|a|^2}$. The comparison to the hyperplane is valid for the short graph change because all the possible maximizing feet are on the affine piece and the relevant straight segments lie in the past of the boundary event. For $a\ne0$ the maximum is at $y=-ba/|a|$. The strict angular deficit on the sphere is precisely
$$
               \frac{|a|\,|y+ba/|a||^2}{2b\sqrt{1-|a|^2}} .
$$
The selected normal remains in $M$ all the way up to this regular boundary point of the extension. This also illustrates why no datum-independent quadratic separation constant should be read into the proof. Here all terminal distances vanish. For example, the first component $h+|x|-t$ of the deficit to the missing cone tends to zero at a late start, and the time separation to any later endpoint of bounded time has square at most twice the time difference times this deficit, by the spatial triangle inequality. See the [model checks](check_normal_selection.py).
