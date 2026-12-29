# Persistence of minimal terminal pasts and their remaining proper time

**Research argument for audit, 29 December 2026.** We study the compact-trace obstruction using Cauchy data. A single nearby past can be chosen to approximate a whole minimal past on all regular compact regions and, in the finite-height case, its remaining proper time and proper-time volume distribution. This is a statement about selection under **arbitrary sequences** of small perturbations at residual data. It does not assert uniqueness of the selected past, a continuous choice on an open set, or stability of a regular endpoint.

## 1. The setting

Let $d$ vary in the original critical space of smooth marked vacuum constraint data, an open patch, or a fixed leading class with its relative topology. The Baire inputs for these choices are in [DataBaire.lean](DataBaire.lean) and [TailClass.lean](TailClass.lean). The argument only needs a Baire parameter space, a common initial marking $\Sigma$ and the ordinary compact comparison for the smooth maximal globally hyperbolic developments. Use $M_d$ for such a development and $D_d(p,q)$ for its Lorentzian time separation, zero outside chronological order. The superscript $+$ on a spacetime set indicates restriction to $J^+(\Sigma)$.

A terminal indecomposable past set, or TIP, is the chronological past $Q$ of a future-inextendible causal curve. It is minimal if it contains no proper sub-TIP. We only ask for compactness of $F_Q=\overline{Q\cap\Sigma}$, without spatial compactness of the entire Cauchy slice. Sub-TIPs automatically have compact trace in this case. Put
$$
   H(Q)=\sup_{y\in Q^+}D_d(\Sigma,y),\qquad
   u_Q(p)=\sup_{y\in Q}D_d(p,y).
$$
$u_Q$ is zero outside $Q$. Its restriction to $Q$ is the time reversal of cosmological time, since $Q$ is a past set and hence causally convex. The volume notation below uses the Lorentzian density. For a finite height put
$$
             V_Q(s)=\operatorname{vol}\{p\in Q^+:u_Q(p)<s\},
                           \qquad s>0 .
$$

**Theorem 1.** There is a residual set of initial parameters with the following properties **simultaneously for every minimal compact-trace TIP** of the development. Fix any such parameter $d$, such a past $Q$, and any $d_i\to d$ in the parameter space. For all sufficiently large $i$ there are minimal TIPs $Q_i$ in $M_{d_i}$ with the following properties.

1. The initial traces converge in Hausdorff distance and stay in a common compact set. In every compact spacetime comparison, compact subsets of $Q$ eventually lie in $Q_i$, and compact subsets of $M_d\setminus\overline Q$ eventually miss $\overline Q_i$. The boundaries converge locally as closed sets. The statement concerns the full past, including its part before $\Sigma$.
2. $H(Q_i)\to H(Q)$ in $[0,\infty]$. If $H(Q)<\infty$, the $Q_i$ have finite heights and $u_{Q_i}$ converge uniformly on compact spacetime regions to $u_Q$, including across $\partial Q$ with zero extension. The time functions are uniformly small on the late parts of $Q_i^+$ outside sufficiently large compact comparisons.
3. In this finite case the restrictions to $\Sigma$ converge strongly in $W^{1,1}$ with the marking fixed. On compact subsets of $Q$, the functions are locally uniformly Lipschitz and semiconvex in fixed smooth coordinates. Their first derivatives converge in every finite local $L^p$ there.
4. Also in this case, $\operatorname{vol}(Q_i^+)\to\operatorname{vol}(Q^+)$ and $V_{Q_i}\to V_Q$ uniformly for $s>0$. For any single such finite-height past in four-dimensional vacuum, including at exceptional data,
$$
       0<V_Q(s)\le C_Q s,\qquad
       V_Q(\lambda s)\ge\lambda^4 V_Q(s)
                          \quad(0<\lambda<1).                       \tag{1}
$$
The constants for the linear bound can be taken common along the selected sequence. In fact the Lipschitz constants of all these volume distributions on $[0,\epsilon]$ tend uniformly to zero as $\epsilon\downarrow0$ (see §7). Under nonvanishing of the timelike tidal operator somewhere on every short future prefix in $Q^+$, the second inequality is strict.

The assertions in 1 and 2 about selecting companions use category. Many of the geometric assertions below about one such past hold for every smooth development. For comparison, [the terminal direction argument](terminal-directions.md) tracks individual null labels and their compact footprints. Here the approximating terminal object is common to all the interior and boundary comparisons.

## 2. Compact comparisons and a consequence of minimality

We give some details of the limiting arguments, since they cannot presume a common spacetime past an unknown singular time. In a fixed background choose a smooth Cauchy time with initial level $\Sigma$, and use timelike threads. The future of a compact initial set $K$ through any bounded positive level is compact. Otherwise a limit curve from $K$ would be future inextendible without passing a higher Cauchy level. The time reverse holds as well. On a slight enlargement of each such compact slab, smooth Cauchy stability gives identified regions in nearby developments with the metrics converging smoothly, keeping the marking on the initial slice. Higher levels can be handled by exhausting and diagonal selection. For each fixed level choose an open spatial margin and a small time margin. A first exit of a nearby causal curve from $K$ across the spatial side before the time in question would have a subsequential limit reaching that side in the background, by bounded causal speeds in these compact coordinates. This contradicts the margin. A future-inextendible curve in the nearby development cannot stay in that precompact slab forever by strong causality. Thus curves from $K$ have compared initial pieces through every fixed level for sufficiently close data. There is no comparison required at the escaping endpoint.

The same compact argument down to the initial slice gives the usual convergence of time separations for compared pairs in a compact causal diamond when all competitors are confined to the comparisons. For upper bounds, use bounded speeds in temporal coordinates and upper semicontinuity of causal length under uniform convergence on compact sets, also for smoothly converging metrics. Equivalently use finite subdivisions into convex coordinate neighborhoods and sum the upper bounds by the local time separations. For lower bounds use a timelike path with slack approximating the separation. We will mainly need lower persistence, and upper bounds along individual compared curve pieces. A compact set strictly inside the chronological past of a fixed point stays there by finitely many timelike comparisons.

**Lemma 2 (cofinality).** For a minimal compact-trace TIP $Q$, every sequence of points $y_i\in\overline Q^+$ escaping all compact sets eventually lies chronologically to the future of every fixed compact subset of $Q$. In particular $D_d(\Sigma,y_i)\to H(Q)$, allowing infinity.

*Proof.* For each point choose a past causal segment to $\Sigma$. All points on it are in $\overline Q$, with initial point in $F_Q$. For boundary endpoints one can take limits from $Q$. To see that $\overline Q\cap\Sigma=F_Q$, a point on $\partial Q$ has a future-inextendible null generator in $\partial Q$ starting there. Indeed approximate it from the interior and extend future curves inside $Q$ to arbitrarily large Cauchy times. Their causal limit stays on the boundary by push-up, and hence is a null geodesic. A short positive generator point has chronological past in $Q$ reaching arbitrarily close to the initial foot in $\Sigma$ by spacelike variation. The same observation on a smooth Cauchy slice through any boundary point gives both interior and exterior points of $Q$ on opposite temporal sides locally.

A subsequence of the causal segments from $\Sigma$ converges on compact slabs to a future-inextendible causal curve $\gamma$ in $\overline Q$. Its chronological past is a TIP, contained in $Q$ by openness and push-up. Thus $I^-(\gamma)=Q$ by minimality. Every compact subset of $Q$ is chronologically before some one point of $\gamma$ and hence before all sufficiently late endpoints of the subsequence. Apply this argument to any proposed violating subsequence. Lower bounds for the heights follow using points of $Q^+$ with separation approaching $H(Q)$. For the upper bound approximate boundary points by interior ones and use lower semicontinuity of separation. $\square$

This observation also proves existence of minimal sub-TIPs when starting with any compact-trace TIP. In a nested chain use the compact initial set of the first containing past. In the compact space of future causal curves from that set, with Cauchy time as parameter and convergence on bounded intervals, require the curve to stay in the closure of each member of the chain through every level. These closed conditions have the finite intersection property, by generators in the smallest of finitely many pasts. The chronological past of a common curve is a lower bound. Apply Zorn's lemma. Compare [García-Heveling](https://arxiv.org/abs/2403.07782v4) for compact Cauchy surfaces and [the minimal core construction](main-four-momentum-pulses-hawking-tidal-minimal-tip.md) in the present track.

## 3. A countable closed test for upper containment

Fix a countable dense list of spacetime events in each development, using labels whose domains of definition in data space are open. For instance use signed normal geodesic proper times with rational values and initial feet from a countable dense marked subset. The normal exponential covers the spacetime by existence of either future or past maximizers from the spacelike Cauchy slice. Indeed the pertinent causal shadow is compact, and a maximizer to an event strictly off the slice has positive length and is normal. Smooth dependence at any fixed regular parameter then gives density, even if the maximal segment ends at a cut. Each defined label persists under small perturbations by compact comparison. The labels use no choice of a chart at an unknown terminal point.

For a closed marked ball $K$ of integer radius, a finite list of defined labels and a positive rational $h$ or $h=\infty$, test whether there exists a TIP $P$ with
$$
        F_P\subset K,\qquad H(P)\le h,\qquad
              \text{all listed events outside }P.                   \tag{2}
$$
This is closed relative to the common open domain of the list. Indeed given a converging sequence of data satisfying the test, follow in each witness a future endless causal curve from the initial slice and take a limit on background compact slabs as in §2. Its chronological past is a TIP. A timelike initial predecessor in the limit persists and hence belongs to $K$. A listed point strictly inside that past, or a violation of the upper height bound there, would likewise persist by a finite timelike comparison, which is impossible. For the height test use a timelike path of length greater than $h$ to an interior point of the past, then another timelike connector to the limiting curve. One can replace the limiting TIP by a minimal sub-TIP without losing any part of (2).

Remove the relative frontiers of the countably many tests. They are nowhere dense in their open domains and hence in the data space. At any remaining datum choose $K$ containing $F_Q$. List all defined events in the open exterior $M_d\setminus\overline Q$, and use increasingly long finite sublists. For finite height include upper caps decreasing to $H(Q)$. For infinite height omit the cap. Each finite requirement is witnessed by $Q$ and hence continues to hold throughout some neighborhood of the datum. A diagonal choice along $d_i\to d$ gives minimal $Q_i$ satisfying every fixed requirement eventually.

Every compact subset of the open exterior eventually misses $\overline Q_i$. Otherwise pass to a limit point in that open exterior and take one listed exterior event chronologically just before it, contradicting eventual avoidance. To see the other inclusion, choose future endless curves in the $Q_i$ from $K$. On any subsequence their further subsequential limit $\gamma$ stays in $\overline Q$ above the slice. Its past is a TIP contained in $Q$, hence equal to $Q$. Every compact subset of $Q$, including points below the initial slice, is then eventually in $Q_i$ by a finite timelike comparison. This rules out any contrary subsequence. Boundary convergence follows using nearby timelike points on opposite sides and a short transverse curve. On the initial slice the compact upper bound $K$ gives Hausdorff convergence of the traces by $\overline Q\cap\Sigma=F_Q$ and the lower inclusion. Lower height bounds persist by testing compact timelike paths. Together with the chosen caps this gives $H(Q_i)\to H(Q)$.

An immediate moving version of Lemma 2 will be used below. For points of $\overline{Q_i}^+$ escaping the comparisons, all fixed compact subsets of $Q$ eventually chronologically precede them. Use causal segments from $K$ to these points and repeat the proof. Here escaping means the points are outside the compared slab at every fixed level eventually. If a segment passed to arbitrary high levels before returning to a fixed compared compact set, the compact backwards comparison from that set to the slice would rule it out.

## 4. Finite height, uniform convergence and calibrated timelike rays

Assume $H=H(Q)<\infty$. Drop the finitely many indices needed to have $H_i=H(Q_i)<\infty$, and write $u_i=u_{Q_i}$ and $u=u_Q$. For $p\in\overline Q^+$ we have
$$
               u(p)\le H-D_d(\Sigma,p).                            \tag{3}
$$
This follows by concatenation for interior points, and holds on the boundary by zero extension. For points below the slice add the maximum distance up to the slice in the compact future shadow on it, since curves ending earlier can be extended to the slice. Thus $u$ is everywhere finite, as are the $u_i$.

We show $u_i(p_i)\to u(p)$ whenever $p_i\to p$ in a compact comparison. The lower bound follows by approximating positive lengths to points of $Q$ by timelike paths and applying the lower inclusion in §3. For the upper bound suppose $u_i(p_i)>u(p)+\delta$ on a subsequence with $\delta>0$. Take maximizing timelike segments of length greater than $u(p)+\delta$ to points $z_i\in Q_i$. If the segments stay in a compact comparison, pass to a limit with endpoint $z\in\overline Q$. Upper semicontinuity of length gives a contradiction since $D_d(p,z)\le u(p)$ by approximation from inside $Q$. This case includes bounded endpoints by the compact causal comparisons.

Otherwise take a subsequence escaping all compared slabs. The initial portions converge along a further subsequence to a future-inextendible causal curve $\alpha$ from $p$ in $\overline Q$. This uses the same first-exit argument as in §2, now from a compact set around $p$. Thus $I^-(\alpha)=Q$. Choose $w\in Q^+$ with $D_d(\Sigma,w)>H-\delta/4$. There is a fixed point $q$ of $\alpha$ strictly to the chronological future of $w$. At corresponding points $q_i$ of the segments we eventually have $D_{d_i}(\Sigma,q_i)>H-\delta/4$. The length from $q_i$ to $z_i$ is at most $H_i-H+\delta/4<\delta/2$ eventually. The initial length has limsup at most $D_d(p,q)\le u(p)$, again a contradiction.

For the constant sequence of data and pasts the same proof gives continuity of $u$ across the side. Compact uniform convergence now follows by subsequence extraction. For any $z_i\in Q_i^+$ escaping all compact comparisons, the moving Lemma 2 gives $D_{d_i}(\Sigma,z_i)\to H$. By (3) the remaining times tend uniformly to zero on these tails, in the sense that for each positive tolerance some compact comparison suffices for all sufficiently large $i$. The constant version shows that $u$ is regular cosmological time in reverse on $Q$ in the sense of [Andersson, Galloway and Howard](https://arxiv.org/abs/gr-qc/9709084). Indeed a future endless curve in $Q$ either escapes in $M_d$ or ends at the boundary, where continuity with zero extension applies.

Here are uniform interior estimates and a useful refinement of the ray description. On a compact subset of $Q$, initial unit velocities of maximizing timelike segments to points of $Q_i$ with lengths bounded below by a fixed positive number stay in a compact part of the unit hyperboloid, using compact comparisons. If they did not, after normalizing by a local temporal coordinate they would tend to a null direction. With bounded endpoints one can use the compact diamond and uniform geodesic speed ratios in temporal parametrization to rule out a positive limiting length. In detail the derivative of the log of the temporal speed with respect to coordinate time is bounded by a uniform connection bound times a bound for squared coordinate speeds. Unbounded initial temporal speed would force proper lengths on that bounded slab to tend to zero. With escaping endpoints the limiting curve would be an endless null geodesic maximizing on each prefix. This follows by smooth dependence in temporal parametrization and lower persistence of strictly longer timelike competitors. Its past equals $Q$ by minimality, contradicting that the starting point in $Q$ cannot chronologically precede any point on that geodesic.

Take segments approaching the supremum, now with a common positive lower bound on length. At each starting point use smooth lower supports formed by the distance to a point a fixed short proper time along the segment plus its remaining length. These are smooth on a common small coordinate ball, with bounded derivatives through order two, by the velocity bound and compact normal neighborhoods. They approximate the value at the point arbitrarily well and lie below the function everywhere on the ball. Taking the supremum gives locally uniform Lipschitz bounds and semiconvexity, also for the restrictions to any fixed smooth spacelike slice. The a.e. gradient convergence follows at common differentiability points by sandwiching directional derivatives with difference quotients and the common semiconvexity bound. Local boundedness gives convergence in every finite $L^p$.

For any $x\in Q$, take a chronological chain $z_j$ generating $Q$. Such a chain can be chosen along a timelike curve in $Q$ by successively passing to a common chronological future in $Q$ of the previous point and a dense sequence in $Q$. Maximize to its terms from $x$. The velocity bound and compactness on temporal slabs give a limiting timelike geodesic $\alpha$ from $x$, future endless **in the ambient development**, with $I^-(\alpha)=Q$. All its points belong to $Q$ by timelikeness. With proper time $r$ along it,
$$
                  u(\alpha(r))=u(x)-r,\qquad 0\le r<u(x).           \tag{4}
$$
Indeed $D_d(x,z_j)\uparrow u(x)$, and each prefix ending at $\alpha(r)$ passes to the limit with length $r$, giving $u(\alpha(r))\ge u(x)-r$ by continuity. The reverse inequality follows by concatenation. The interval has length $u(x)$ since $u$ tends to zero along the endless curve. Each segment is maximizing. At a spatial differentiability point $x$ on a slice with unit future normal $T$, first variation of a short supporting distance fixes the initial velocity uniquely as
$$
                 \dot\alpha(0)=\nu T+D^g u,\qquad
                 \nu=(1+|Du|_g^2)^{1/2}.                            \tag{5}
$$
Here $g$ is the slice metric. The same proof gives convergence of the initial velocities of these rays at varying interior points approaching any such differentiability point, using the common semiconvex bounds and (5) in the form of a supporting differential. This last conclusion allows a choice of any calibrating ray at the approximating points.

## 5. No gradient mass lost on the initial edge

Here $D$ denotes the spatial derivative on $\Sigma$. In the positive set of $u$ one has the weak inequality
$$
       \operatorname{div}_g\!\left(\frac{D^g u}{\nu}\right)
          \ \ge\ -\kappa-\frac{3}{\nu u},\qquad
       \kappa=-\operatorname{tr}_g k+\max(0,\lambda_{\max}(g^{-1}k)),
                                                                    \tag{6}
$$
where $k(X,Y)=-\mathbf g(\nabla_X T,Y)$. This follows from [the distance inequality (12)](terminal-jang.md) for $D_d(\cdot,z_j)$ along the chain in §4. On compact subsets of the positive set these functions increase locally uniformly to $u$, by continuity and compactness. They have common semiconvex and Lipschitz bounds by the same short-piece argument. Their gradients therefore converge almost everywhere and all terms of the weak inequality pass to the limit there. The same reasoning applies separately to each $u_i$.

Use the compactly supported test $w=\min(\epsilon,(u-a)_+)$ with $a,\epsilon>0$ in (6) on the positive set. This test is admissible by local Lipschitz regularity and approximation. Using $t-t^2/\sqrt{1+t^2}\le 1/2$ on $t\ge0$ gives
$$
 \int_{\{a<u<a+\epsilon\}}|Du|_g
    \le \tfrac12 |\{a<u<a+\epsilon\}|
       +\epsilon\int_{K}\kappa_+
       +3\int_{\{u>0\}}\min(1,\epsilon/u).                          \tag{7}
$$
Here the integrals use the induced volume. Take $a\downarrow0$, bounding the first measure on the right by $|\{0<u<2\epsilon\}|$. The left then controls the integral on $0<u<\epsilon$. This proves integrability and vanishing of the gradient mass in small positive levels. The zero extension is in $W^{1,1}$ by convergence of $(u-a)_+$ in that norm, with zero gradient almost everywhere outside the positive trace.

In fact the bounds vanish uniformly for the chosen sequence. Each boundary point of $Q$ on $\Sigma$ has a solid cone in the positive trace with vertex at that point. Use a short null generator as in §2 and the smooth timelike side of its small past cone, which meets the slice transversely. Hence the boundary has zero induced volume on the slice by the Lebesgue density theorem. At every point in the open exterior $u_i=0$ eventually by §3. At every interior point $u_i\to u>0$. Thus for any $\epsilon_i\downarrow0$ the corresponding right sides with $a$ sent to zero vanish by dominated convergence on $K$ and smooth convergence of the initial geometries. Combining this with the interior gradient convergence and uniform convergence of the functions proves strong $W^{1,1}$ convergence. For example choose a positive level with small bounds in (7) and compare on the compact set $u\ge\epsilon/2$, whose complement eventually has $u_i<\epsilon$. This also proves convergence in $L^1$ of the spatial densities $\sqrt{1+|Du_i|_{g_i}^2}$ on $K$.

## 6. Proper-time volumes

For the upper bound, cover $Q^+$ by maximizing normal geodesics from $K$ through proper times $0\le t\le H$. Only points before or at the first cut are needed. The volume Jacobian along them is bounded above by
$$
               (1+t\,\theta_+(x)/3)^3,\qquad
          \theta_+(x)=\max(0,-\operatorname{tr}_g k(x)).
$$
Indeed the cube root of the Jacobian starts at one with slope $-\operatorname{tr}_g k(x)/3$ and is concave up to the first focal point by timelike Raychaudhuri and vacuum. The bound at a cut follows by continuity along the segment. The area formula applied to the normal exponential on this measurable parameter set gives an upper bound without needing injectivity. One can exhaust the open domain of existence of the exponential by relatively compact patches. The maximizing condition is closed there by continuity of separation from the Cauchy slice.

Along each normal segment within $Q$ the remaining time decreases by at least elapsed proper time, by concatenation. The parameter set on a single normal contributing to any interval of remaining times therefore has length at most the interval length. It follows that $V_Q$ extended by zero to $s=0$ is Lipschitz with constant
$$
                 C_Q=\int_K (1+H\theta_+(x)/3)^3\,d\mu_g(x).       \tag{8}
$$
This proof covers all endpoints irrespective of their multiplicity. There are no atoms at any positive level. For positivity of $V_Q(s)$ take a sufficiently late point of a ray (4) and use continuity. The bound is uniform for the selected sequence. The part of $Q_i^+$ escaping a sufficiently large compact comparison has arbitrarily small volume, since it lies in $\{0<u_i<\epsilon\}$ by §4. On compact comparisons the indicators converge almost everywhere, since the side boundary is achronal and hence has zero spacetime volume, and the positive levels have measure zero by (8). Local smooth convergence of metrics, the tail bound and the uniform Lipschitz constant now give total-volume convergence and uniform convergence of $V_{Q_i}$ on the common bounded height range and beyond.

For the reverse bound fix $s>0$, $0<\lambda<1$ and a compact subset $E\subset Q\cap I^+(\Sigma)\cap\{u<s\}$. Take late terms $z_j$ of a generating chain as in §4. On $E$ we have $x\ll z_j$ and $L_j(x)=D_d(x,z_j)\uparrow u(x)$ uniformly. Move $x$ toward $z_j$ along a maximizing segment to the point $x'$ at distance $\lambda L_j(x)$ **from $z_j$**. Then
$$
        0<u(x')\le u(x)-(1-\lambda)L_j(x)<\lambda s
$$
for large $j$, using the strict margin on $E$. These points are in $Q^+$.

For completeness the timelike polar volume comparison used here is the one in [Minguzzi, Ohanyan and Takahashi, Lemma A.2](https://arxiv.org/abs/2612.21104v2) with any fixed ratio. In past unit polar coordinates from $z_j$, the volume factor $J(r,\omega)$ satisfies $(J^{1/3})''\le0$ up to cut by timelike Raychaudhuri, with $J^{1/3}$ vanishing at zero. Thus $J(\lambda r,\omega)\ge\lambda^3 J(r,\omega)$. The timelike cut locus is negligible. Indeed critical values are negligible by Sard, and points with multiple maximizers are points of nondifferentiability of the locally Lipschitz separation on the timelike past by first variation. Off the cut the polar map is injective and regular and remains so under radial shortening. Including the factor $\lambda$ from the radial coordinate, the image has volume at least $\lambda^4|E|$. Exhaustion proves (1).

There is a strict gain under the indicated tidal condition. Here are details since a pointwise strict comparison for each finite $j$ alone would not be enough. Fix a compact spacetime ball $E_0$ of positive volume in the target region $Q\cap I^+(\Sigma)\cap\{0<u<s\}$ and take $E$ containing it. On $E_0$ all late $L_j$ exceed a common $a>0$ and all initial velocities toward $z_j$ are uniformly bounded by §4. The same holds, with slightly enlarged compact bounds, on a short initial proper-time interval along all such segments. In the past polar coordinate from $z_j$ this gives constants $b>0$, $\eta>0$ independent of large $j$ with
$$
      (\log J)'(r,\omega)\le 3/r-\eta\quad
                      (L_j-b\le r\le L_j)                         \tag{9}
$$
on the uncut rays under consideration.

To see this, reverse the subsegment from radius $r$ to zero, use parallel spacelike frames perpendicular to its future unit velocity, and write $\mathcal R$ for the symmetric tidal matrix in the Jacobi equation $Y''+\mathcal RY=0$. It has trace zero. The log derivative is the minimum trace index integral $\int_0^r(|Y'|^2-\operatorname{tr}(Y^t\mathcal RY))$ with $Y(0)=I,Y(r)=0$ in this reversed parameter. This follows by subtracting the Jacobi solution and applying the index inequality to the zero-endpoint difference. The trial $(1-t/r)I$ gives $3/r$. On a short interval $0<t<t_*<a/4$ add $\epsilon Z$ with compact support there. As in [the strict index estimate](terminal-jang.md), choosing $Z$ to be a bump times the tidal matrix for a given direction makes the linear term strictly negative uniformly on a neighborhood of that direction, for all $r\ge a/2$. The derivative cross term vanishes. The quadratic term is bounded there by a fixed multiple of $\epsilon^2$. Compactness and finitely many neighborhoods give the common gain, taking $b<a/2$ small. This proves (9).

Integrating (9) on the final radial portion and using ordinary comparison on the rest gives the lower bound
$$
 \lambda^4\left(|E|+
      \big(\exp(\eta\min(b,(1-\lambda)a))-1\big)|E_0|\right).
$$
The positive gain survives first passage to late $j$ and then exhaustion by $E$. This completes the proof of Theorem 1. $\square$

On any fixed compact positive interval $s_0\le s\le s_1$, the same $E_0$ and constants work by taking the ball strictly below $s_0$. At differentiability points the one-sided limit $\lambda\uparrow1$ gives
$$
                    s V'_Q(s)\le4 V_Q(s)-\eta a |E_0| .           \tag{10}
$$
This quantitative gap need not be uniform as $s_0\downarrow0$.

## 7. Uniform decay of the volume density at the end

There is an improvement of the linear bound in (1). Include the limiting past as index $i=0$, omitting any initially discarded terms, and write $V_i=V_{Q_i}$. Then
$$
       \lim_{\epsilon\downarrow0}
       \ \sup_i\ \sup_{0\le s<t\le\epsilon}
                    \frac{V_i(t)-V_i(s)}{t-s}=0 .                  \tag{11}
$$
In particular $V_i(t)=o(t)$ uniformly in this family. This conclusion uses minimality, and holds also for a single past. It requires no tidal condition.

Pick a fixed $x\in Q\cap\Sigma$ where the spatial restriction of $u$ is differentiable. For all $y_i\in Q_i^+$ escaping compact comparisons we have
$$
                x\ll y_i,\qquad D_{d_i}(x,y_i)\longrightarrow u(x),
$$
with the chronological assertion for large $i$. For the lower bound use cofinality with points realizing nearly $u(x)$, and for the upper bound use §4. Every maximizing segment from $x$ to these points has initial velocity approaching the single vector in (5). Indeed the initial velocities are bounded by §4. The short supporting distances plus the remaining segment lengths are lower supports up to a vanishing error in value at $x$. Taking a smooth limit of the local supports identifies any subsequential initial velocity by first variation and differentiability. Equivalently the limiting ray calibrates $u$.

Thus, given any $\delta>0$, outside one sufficiently large compact comparison, for all sufficiently large $i$, all these future unit directions from $x$ lie in a single hyperbolic cap of volume below $\delta$. Use smoothly converging orthonormal frames at the initial foot. Parameterize the tail by maximizing polar segments from $x$. Their proper lengths are at most a common upper bound $H_*$ on the heights and their polar Jacobian is at most $r^3$ by timelike Raychaudhuri with point initial conditions. Along each radial curve the parameter length contributing to $s\le u_i<t$ is at most $t-s$ by concatenation, since its contributing points belong to the same past. The area formula bounds the tail contribution by
$$
                            H_*^3\,\delta (t-s).                  \tag{12}
$$
Only an upper bound is needed, so one can include all maximizing segments up to cut. This also works for bands of any function decreasing at least by elapsed proper time on causal segments, or increasing at least that fast.

On a fixed compact comparison cover by finitely many boxes with timelike vertical coordinate lines and temporal coordinate $\tau$, with slightly enlarged boxes of the same type. At differentiability points in $Q_i$ a calibrating future unit geodesic must traverse a fixed positive amount of coordinate time from the smaller toward the larger box, with a common lower bound depending on the boxes. Indeed its speed in temporal parametrization is bounded, and the geodesic is endless in the ambient development. The ratio of the temporal speed to its initial value stays bounded above on this portion, by the connection estimate of §4. Thus its initial temporal speed is at least $c/u_i$. Pairing with the future timelike vertical vector gives
$$
                    -\partial_\tau u_i\ge c'/u_i                  \tag{13}
$$
at differentiability points, by (4) and first variation. Constants are uniform in all sufficiently close metrics, using compactness of the normalized causal directions. The estimate applies in the interior with no need for differentiability on the boundary. Along almost every vertical line the positive set is an initial interval in the box. On compact subintervals of it the function is Lipschitz, and (13) bounds the coordinate length of the band by $(t^2-s^2)/(2c')$. Passing to the full interval uses monotonicity and continuity. The compact contribution is therefore at most $C_\delta(t+s)(t-s)$ with $C_\delta$ fixed after choosing the comparison. Combining with (12), then handling any finitely many omitted finite-height pasts by the constant-sequence argument, proves (11).

Another consequence concerns $T_i(y)=D_{d_i}(\Sigma,y)$. The high $T_i$ levels on $Q_i^+$ are entirely in the escaping tail as $T_i\uparrow H_i$, uniformly in the same sense. In the limit no point of $\overline Q^+$ has $T_0=H$. In the interior one can advance timelike. On the boundary one can advance along a null generator and strictly increase $T_0$, since concatenating a positive-length maximizer from the slice and a nontrivial null piece cannot be maximizing. Compact comparisons give the claim by convergence of separation from the slice, using compact backwards shadows. Thus (12) also gives
$$
  \lim_{\epsilon\downarrow0}\ \sup_i\
    \sup_{H_i-\epsilon\le s<t\le H_i}
     \frac{\operatorname{vol}\{y\in Q_i^+:s<T_i(y)<t\}}{t-s}=0.   \tag{14}
$$

These bounds force collapse of the normal Jacobian on almost every surviving maximal normal. To see this for one $Q$, consider initial feet $x$ whose normal stays in $Q$ and maximizes from $\Sigma$ for all $0<t<H$. The normal exponential on these pairs is regular and injective for $0<t<H$ by maximality beyond each such parameter. The cube root of its Jacobian is positive concave on that interval and bounded above. It has a finite nonnegative limit at $H$. Integrate over this family on $H-\epsilon<t<H$, divide by $\epsilon$ and use (14) and dominated convergence with (8). The limiting Jacobian is zero for almost every such foot. The set of feet here is measurable, using the conditions at rational parameters and extension to shorter times. This argument allows a level set of positive measure for $u|_\Sigma$ at the maximum.

## 8. A flat check and the remaining evolution problem

In Minkowski space excise $J^+(q)$ for $q=(T,0)$ with $T>0$, retaining the initial slice at time zero. This is a globally hyperbolic vacuum development with that Cauchy surface, extendible as a development. The past $Q=I^-(q)$ is minimal in it. A future endless curve inside $Q$ must approach the removed point, by bounded coordinate speed and the shrinking spatial sections. Thus its past is $Q$. Here $H=T$ and $u=((T-t)^2-|x|^2)^{1/2}$ in the cone. One finds
$$
 V_Q(s)=\frac{4\pi}3\int_0^T
                \left(w^3-(w^2-s^2)_+^{3/2}\right)\,dw,\qquad
 V_Q(s)\sim \pi T^2 s^2\quad(s\downarrow0).
$$
On the initial slice the gradient magnitude is $|x|/\sqrt{T^2-|x|^2}$ in the ball. This belongs to $L^p$ up to the side exactly for $1\le p<2$. In particular the general $W^{1,1}$ assertion cannot be upgraded to $W^{1,2}$ by a proof applying to all smooth globally hyperbolic vacuum developments. This example would give spurious terminal obstructions if maximality were dropped from the censorship question.

For the actual maximal developments [the compact-trace theorem in #1826](https://github.com/tomato414941/truth-mines/pull/1826) forces the specified variation divergence separately in every such past. The selection here keeps the *same* approximating past for all compact regions, every height comparison, and the volume estimates. Thus the obstruction survives the full range of small initial perturbations at residual data if it occurs there. The regions on which ordinary compact comparisons cease to apply have both vanishing remaining proper time and vanishing volume per unit remaining time in the finite-height case. This does not bound curvature there. In particular neither uniform integrability of the divergent variation nor a trapped surface nor continuation follows. Compact initial trace itself requires justification for any proposed application to the failure of the affine tests at infinity.

[The checks](check_minimal_limits.py) cover the flat example, the volume comparison factors, the gain from strict index comparison and the distinction between linear and sublinear density bounds.
