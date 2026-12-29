# The limiting past of a sequence with unbounded proper-time advantage

**Research proof for audit, 29 December 2026.** We give a necessary geometric condition for the failure of an additive interior estimate, even under perturbations of the data. In one fixed spacetime the limit is an open past of infinite height, with a noncontracting null side and a measure inequality for all normal exit and end times. A fixed finite height of all compact-trace *minimal* pasts alone does not control this argument.

## 1. Statement for one spacetime

Use the notation and hypotheses of [the proper-time estimate](expansion-excess.md) in a fixed vacuum development, with $\Sigma$ the connected noncompact marked slice. Timelike convergence suffices for the non-strict comparisons. Write $u_i=d(\cdot,y_i)$ and suppose
$$
           L_i=\max_{\overline B}u_i,\qquad
           D_i=L_i-\max_{\partial B}u_i\longrightarrow\infty .
$$
We pass to one subsequence in all subsequent statements. Set $f_i=L_i-u_i$. The **initial limit set** $F$ consists of the closure of all limits of $x_i\in\overline B$ along further subsequences with bounded $f_i(x_i)$. This is precisely the compact set in [the trapping criterion](terminal-jang.md) on this subsequence.

**Theorem 1.** There exists an open past set $P$ of infinite height whose initial footprint $B_0=P\cap\Sigma$ has
$$
   \varnothing\ne B_0\subset B,\qquad \overline{B_0}=F,\qquad
        \sup_{P\cap J^+(\Sigma)}\tau=\infty,\qquad \tau=d(\Sigma,\cdot).
$$
In $J^+(\Sigma)$ its boundary $N$ is a closed achronal null side generated to the future on the full intervals of its generators. Its future expansion is nonnegative at its Alexandrov points strictly above the slice, strictly positive there under the local tidal condition of [the trapping criterion, §1](terminal-jang.md) at the points in question. The conclusion is on the inward null normal of the spatial cuts of $P$. There is no assumed affine completeness.

Define a measure from **ordinary normal geodesics in the given development** as follows. For $x\in B_0$ let $G(x,t)=\exp_x(tT_\Sigma)$ have maximal future interval $[0,e(x))$ and put
$$
       l(x)=\sup\{t<e(x):G(x,t)\in P\}.
$$
Count a label only if $l(x)<\infty$ and $\tau(G(x,t))=t$ for all $0<t<l(x)$. Its Jacobian $J(x,t)$ is the normal volume Jacobian relative to $dt\,d\mu_h$. Use
$$
      j(x)=\lim_{t\uparrow l(x)} J(x,t),\qquad
      \Pi=(l)_*\big({\bf1}_{\rm counted}\,j\,\mu_h|_{B_0}\big).
$$
Both $l<e$ (side hits) and $l=e<\infty$ (finite spacetime ends) are included. The limit exists by nonnegativity and concavity of $J^{1/3}$ and is at most $(1+l\theta(x)/3)^3$ where $\theta=(-\operatorname{tr}_h k)_+$. Measurability follows by testing the open flow domain, membership and maximizing conditions on rational intervals. For $Y=\Sigma$ or any smooth later Cauchy slice, write
$$
 A_Y(s)=\int_{Y\cap N\cap\{\tau<s\}} m\,d\mathcal H^2,\qquad
                         A_*=\int_{\Sigma\cap N}m\,d\mathcal H^2 .
$$
Here $m$ counts the future generator directions including multiplicity at a crease. Areas use the induced metric of the respective slice.

Then for $s>0$ and continuous $w\ge0$ of compact support in $(s,\infty)$,
$$
 \boxed{\displaystyle
     A_Y(s)\int w(t)\,dt\ \le\ \int w\,d\Pi
            \ \le\ \int_{B_0}\sup_{t\ge0}
                      w(t)(1+t\theta(x)/3)^3\,d\mu_h(x) .}           \tag{1}
$$
In particular $\Pi\ge A_*\,dt$ on $(0,\infty)$,
$$
     A_*\ge \operatorname{Per}_h(B_0)>0,\qquad
     \|\theta\|_{L^3(B_0)}\ge c_3\,\frac{A_*}{|B_0|^{2/3}}\ge c_3 I_h,\qquad
     \sup_Y A_Y(s)=o(s^2) \quad(s\to\infty).                        \tag{2}
$$
The first norm inequality is strict in vacuum under the local tidal condition at all initial normal directions over $\overline B$. The first inequality in (1) can also use the integral of $m(q)\int_{\tau(q)}^\infty w(t)\,dt$ over $Y\cap N$ for any $w$ of compact support in $(0,\infty)$.

At least one normal $\gamma$ starts in $B_0$, stays in $P$ to its spacetime end, maximizes from $\Sigma$ throughout and satisfies
$$
          \mathcal S=J_{\rm mat}' J_{\rm mat}^{-1},\qquad
       \operatorname{tr}\mathcal S\ge0,\qquad
       \int_0^{e}|\mathcal S|^2dt\le-\operatorname{tr}_h k(\gamma(0)).
                                                                         \tag{3}
$$
Here $J_{\rm mat}$ is the screen Jacobi tensor of the normal exponential, with initial data $(I,-k^\sharp)$, in a parallel orthonormal frame. If $e$ is finite it has an invertible limit and the electric curvature along that line is in $H^{-1}(0,e)$. If $e$ is infinite it gives a compact-trace infinite-height TIP. We do **not** conclude that $P$ is indecomposable or that (3) has infinite lifetime.

## 2. Building the past without a terminal-point assumption

Take a countable dense set of spacetime events. By diagonal extraction the $f_i$ there converge in the extended line. Form the open past $Q$ of the countable points where the limits are less than $+\infty$, allowing $-\infty$. For every compact subset of $Q$, $f_i$ are eventually uniformly bounded above. Indeed a finite family of chronological comparisons suffices since $L_i\to\infty$. On every compact set outside $\overline Q$, $f_i\to+\infty$ uniformly. For if $p_i\to p$ along a subsequence and $f_i(p_i)$ are bounded above, every dense comparison point strictly before $p$ has limit less than $+\infty$. Hence $I^-(p)\subset Q$ and $p\in\overline Q$.

Use
$$
                       P=I^-\big(Q\cap I^+(B)\big).
$$
For $p\in Q\cap I^+(B)$ the full initial shadow is in $B$ by connectedness and the gap $D_i$, as in Lemma 2 of the proper-time estimate. This also works if a point with bounded $f_i$ along a subsequence is the future limit of comparable points from $\overline B$ in the following sense. Given $p_i\in I^+(\Sigma)$ causally from $\overline B$ with $f_i(p_i)$ bounded above and $p_i\to p$, all their initial shadows are in $B$ eventually. For a timelike predecessor of $p$ strictly above $\Sigma$ all its initial predecessors likewise lie in $B$, and it belongs to $Q$ by a dense comparison. Thus $p\in\overline P$ when strictly above the slice. It follows directly from the past definition that
$$
 P\cap I^+(\Sigma)=Q\cap I^+(B),\qquad B_0=Q\cap B,\qquad
                   \overline P\cap I^+(\Sigma)\subset I^+(B).        \tag{4}
$$
For the last inclusion a timelike predecessor on $\Sigma$ of a point of $\overline P$ lies in $B_0$. At future points of $\overline P$, every timelike predecessor lies in $P$.

To see nonemptiness, take $x_i$ maximizing $u_i$ on $\overline B$. The feet are interior and the maximizing segments are future normal by first variation. Pass to a limiting foot $x\in\overline B$. On each compact proper prefix of its normal, smooth flow convergence and $L_i\to\infty$ give
$$
                  f_i(G(x_i,t))=t .
$$
Each such future limit point belongs to $\overline P$ as just proved. Advancing once more timelike puts every one of them, and $x$, in $P$. In fact the segments maximize from **all** of $\Sigma$ on each fixed proper prefix for large $i$. The initial shadow of the prefix endpoint lies in $B$, and a longer arrival contradicts the maximal choice in $\overline B$ by concatenation. Passing to the limit gives the same assertion on the normal from $x$.

We record the boundary argument also at $\Sigma$. For any $p\in P$ on or above the slice, the segments maximizing to $y_i$ have durations tending to infinity. When the start is above the slice and in $P$ it is chronologically from $B$. Each fixed proper prefix has bounded deficit above and all initial predecessors in $B$. Normalize the directions by a smooth timelike observer at $p$, take a limit, and use the same conclusion for all finite prefixes at this normalization. Their proper durations are bounded on each fixed affine interval. The limiting causal geodesic is in $\overline P$ throughout its future existence. This works also for $p_i\in\overline B$ of bounded deficit tending to an initial limit point, by applying the preceding comparison at each strictly future prefix. Such geodesics have no future endpoints in the spacetime on their maximal intervals. This follows from the smooth geodesic equation and local time-coordinate bounds for causal slopes, or from causal geodesic extension in a regular temporal chart.

For $q\in N$ above the slice, approach by $p\in P$ above it, and take a limit of these normalized geodesics from $p$. It stays in $\overline P$. No point can be timelike from $q$ since then $q\in P$. Thus it is a null generator in $N$. For a point $q\in N\cap\Sigma$ use the same construction if $q$ is approached from $B_0$. More generally $q$ is approached by timelike predecessors on slightly earlier slices. To see generation directly, take $p_j\in P$ tending to $q$. Choose $z_j\in Q\cap I^+(B)$ with $p_j\ll z_j$ by the definition of $P$. Concatenate with an endless causal geodesic in $\overline P$ from $z_j$. A limit curve from $q$, parametrized by a Cauchy time, remains in $\overline P$ and is future endless by compactness between bounded Cauchy levels from a compact set. Achronality forces a null generator. This also proves generation when a limit point in the initial bounded-deficit argument is on the boundary.

The cone supports in [the cut argument, §4](horizon-slope.md) now apply at the initial cut and later. They give $\Sigma\cap N=\partial B_0$, finite area, and multiplicity one or two almost everywhere in cut area. In particular $\overline P\cap\Sigma=\overline{B_0}$. Every initial bounded-deficit limit belongs to it by the limiting geodesic argument, and every point of $B_0$ has bounded deficit. This proves the assertion about $F$. The same compactness and local geometry hold at each later Cauchy slice, using the compact causal shadow of $\overline{B_0}$ on that slice.

## 3. Expansion at the side and at a maximizing normal

Near every $q\in N\cap I^+(\Sigma)$ we work in $I^+(B)$ by (4). At an Alexandrov point use the upper spatial support $u$ for the time graph and the solid (4) of [the area budget, §2](horizon-budget.md), shrinking the entire construction to this neighborhood in spacetime. Minimize $f_i(x)-z$ on the solid. For fixed small $\delta$ the minimum is bounded above uniformly in $i$, by comparison at a single projected point in $P$. At the artificial edges the projections lie in a compact set outside $\overline P$ and $f_i$ tends uniformly to infinity. Hence the minimizing contact is on the smooth active boundary for large $i$. At the contact $x$ the remaining distance $u_i(x)$ tends to infinity. The maximizer lifted with vertical speed one generates from the solid up to the endpoint. Indeed minimality gives $d(x',y_i)+z'\le d(x,y_i)+z$ on the solid, excluding a timelike shortcut to that product endpoint. The outward normal is the normalized lift and its available affine duration is at least $u_i(x)$. The product index estimate gives expansion at least $-3/u_i(x)$, with the additional fixed positive gain in the tidal case. Every cluster point of the projected feet lies in $\overline P$ for fixed $\delta$, and these cluster points converge to $q$ as $\delta\downarrow0$ by the strict spatial support. The cylinder limit and then removal of its quadratic error give the claimed expansion.

For (3) use the limiting maximizer of §2. It has no focal point on any proper prefix. At every $t<e(x)$ the corresponding normal segments from $x_i$ maximize from $\Sigma$ until at least $D_i/2$ for large $i$, by the same connected-shadow argument, since $f_i(G(x_i,r))=r$ for $r\le D_i/2$. Concavity between $t$ and these times implies
$$
     \operatorname{tr}\mathcal S_i(t)\ \ge\ -3/(D_i/2-t).
$$
Pass to the limit, then integrate the trace Riccati equation using timelike convergence. This gives (3). If $e<\infty$ then $\mathcal S\in L^1$ and the evolution equations of the Jacobi tensor and its inverse give finite limits inverse to each other. The tidal matrix $-\mathcal S'-\mathcal S^2$ lies in $H^{-1}$ by the one-dimensional Sobolev embedding. This holds without control of the absolute curvature integral.

## 4. The limiting measure from normal labels

Choose numbers $r_i\to\infty$ with $4r_i<D_i$ tending to infinity so slowly that
$$
 f_i<r_i/2\ \text{ on compact subsets of }Q,\qquad
 f_i>4r_i\ \text{ on compact subsets outside }\overline Q             \tag{5}
$$
eventually for each compact. Use countable compact exhaustions. Put $a_i=L_i-2r_i$, $b_i=L_i-r_i$ and consider, for continuous nonnegative $w$ compactly supported in $(0,T)$,
$$
     Z_i(w)=\frac1{r_i}\int_{I^+(B)\cap\{0<\tau<T,\ a_i<u_i<b_i\}}
                   w(\tau)H_i\,d\operatorname{vol}_{\mathbf g},
              \qquad H_i=-U_\tau(u_i).
$$
By (5) of [the proper-time estimate](expansion-excess.md), this is bounded above by an integral on $B$ of the corresponding weighted normal integrals. The factor $(-\partial_t u_i)/r_i$ on the strip contributes mass at most one per label.

For almost every $x\in B\setminus B_0$ the integrals eventually vanish. Indeed the boundary of $Q$ is itself future generated. To see this, start with points of $Q$ and their long segments, as in §2 but with no restriction to $B$ on initial predecessors. Finite prefixes have uniformly bounded deficit above, so the limiting causal geodesics are in $\overline Q$. Approaching the boundary from $Q$ gives the assertion. If $x\in B\cap\partial Q$, the short future generator from $x$ is in $I^+(B)$ strictly above $\Sigma$, hence in $\overline P$ by (4). Thus $\overline Q\cap B=\overline{B_0}\cap B$. The exceptional cut points have zero three-volume. Now apply (5) and monotonicity of $u_i$ on the normal.

For fixed $x\in B_0$ the possible contribution concentrates at $t=l(x)$. On each closed proper prefix in $P$ it vanishes eventually by (5). If $l(x)<e(x)$, every defined point strictly after $l$ is outside $\overline P$ and in $I^+(B)$, so it is outside $\overline Q$. One such time arbitrarily close to $l$ eliminates the whole subsequent interval by monotonicity. This also handles parameters approaching an end of the exponential domain. If the normal stops maximizing before $l$, there is no contribution in the limit. If $l=\infty$ use compact support in time. Thus the upper limit per label is at most $\mathbf1_{\rm counted} w(l)j(x)$, understood as zero on uncounted labels. There is the common integrable bound $\|w\|_\infty(1+T\theta(x)/3)^3$ on $B$. Reverse Fatou gives
$$
                       \limsup_i Z_i(w)\le\int w\,d\Pi .             \tag{6}
$$
In particular a finite end with nonzero normal Jacobian has not been discarded. Concentration of a normal derivative near that end would be invisible to compact spacetime convergence.

## 5. Lower bounds on arbitrary later cuts

First take a smooth later Cauchy slice $Y$ where the time graph of $N$ is differentiable at almost every cut point in cut area. This includes almost every level of a smooth temporal foliation, by local Lipschitz continuity, Rademacher and coarea. At these points the multiplicity is one and $\operatorname{Per}_Y(P\cap Y)$ as a measure equals cut area. Indeed the cut is finitely rectifiable by local cone supports and compactness. Its blow-up is the boundary of a half-space at the indicated points, by (10) of [the cut argument](horizon-slope.md), giving the reduced boundary up to area null sets by the finite-perimeter structure theorem. Finiteness of perimeter follows from finite boundary area.

Take compactly supported continuous $0\le\varphi\le1$ in $Y\cap I^+(B)$, and use
$$
                               W(v)=\int_v^\infty w(t)\,dt .
$$
Use the polar argument of Lemma 2 of the proper-time estimate, starting the lower family on $Y$ but keeping the **original** $\tau$ in the integral and in (3) there. Each start in $a_i+T<u_i<b_i$ with $\tau<T$ reaches $\tau=T$ in at most $T$ proper time while staying in the strip and in $I^+(B)$. The starting Jacobian uses $\nu_i=(1+|D^Yu_i|^2)^{1/2}$. Thus
$$
    Z_i(w)\ge \left(\frac {a_i}{a_i+T}\right)^3
      \int_{Y\cap\{a_i+T<u_i<b_i\}}\varphi W(\tau)\frac{\nu_i}{r_i}\,d\mu_Y .
$$
A start of $\tau\ge T$ costs zero on the right. The truncated functions
$$
                 v_i=\min\!\left(1,\frac{(u_i-a_i-T)_+}{b_i-a_i-T}\right)
$$
on this patch converge in local $L^1$ to $\mathbf1_{P\cap Y}$ by (4), (5) and zero three-volume of the cut. They are locally Lipschitz and their gradients are supported on the active strip up to null sets. Lower semicontinuity of weighted total variation and $(b_i-a_i-T)/r_i\to1$ show
$$
          \liminf_i Z_i(w)\ge
             \int_{Y\cap N}\varphi W(\tau)\,d\mathcal H^2 .          \tag{7}
$$
The support restriction costs nothing by compactness of the cut and (4).

For an arbitrary $Y$, including $\Sigma$, take a smooth Cauchy foliation starting there and a sequence of later regular levels tending down to $Y$. Project generators from each of those levels back to $Y$, counting all starting directions. The argument for (5) in [the area budget](horizon-budget.md) applies. Indeed the side has nonnegative expansion at its Alexandrov points strictly above $\Sigma$ by §3. The propagation and area formula there show that the later integrals are bounded below by the integral over the starting directions with their original area and the weight evaluated at the later generator points. These weights converge uniformly to $W(\tau)$ at the starting cut by compactness of the starting directions, transverse short flow and continuity of $\tau$. This gives (7) with $\varphi=1$ and multiplicity $m$ at every starting cut. The argument avoids assuming that a cusp in a single spatial slice is counted by its perimeter.

Combining with (6) gives (1) and its stronger weighted form. Since $A_*>0$ by isoperimetry, the domination of $A_*dt$ forces unbounded $l$ on counted labels. Every such normal realizes $\tau=t$ within $P$ up to any $t<l$, proving the height assertion. The norm estimate follows by monotone approximation and optimization with the weights in [the area budget, §4](horizon-budget.md). For strictness, on each counted normal with $l>0$ the cubic Jacobian comparison with $1+t\theta/3$ is strict. Equality would force zero shear and zero timelike Ricci on the full prefix by concavity, hence a scalar shape throughout and zero tidal operator by Riccati. Use the optimizing weight, positive at every finite $l$. Finally $\int(1+t)^{-3}d\Pi<\infty$ by (1), and $A_Y(s)\int_s^\infty(1+t)^{-3}dt$ is bounded by the corresponding tail uniformly in $Y$. This completes the proof. $\square$

## 6. A second constraint on the very same region

On $Y$ as above use its future unit normal and second form $k_Y$ in our sign convention. There is the additional signed estimate
$$
 \int_{Y\cap N} m\,d\mathcal H^2
 \ \le\ \int_{Y\cap P}
       \left(-\operatorname{tr} k_Y+\max(0,\lambda_{\max}(k_Y^\sharp))\right)
                                                              d\mu_Y . \tag{8}
$$
In the local tidal case on a compact neighborhood of the cut and its interior one may subtract $\eta |Y\cap P|$ on the right for some $\eta>0$. Both (8) and (1) hold on this region without replacing it by an enclosing smooth region.

Indeed for a regular later cut take a relatively compact neighborhood of $\overline P\cap Y$ in $I^+(B)\cap Y$. There $v_i$ from §5 has compact support for large $i$ by (5), and $u_i\to\infty$ uniformly wherever $v_i>0$. Use
$$
    \operatorname{div}_Y(D^Yf_i/\nu_i)
       \le 3/(\nu_i u_i) - (h_Y^{-1}-V_i\otimes V_i):k_Y,
             \qquad V_i=D^Y f_i/\nu_i
$$
on this support. These distance functions $f_i$ are locally semiconcave on $u_i>0$, by short smooth upper supports with bounded velocities on compact subsets for each fixed $i$. The inequality follows at Alexandrov points by taking the quadratic lower tests in the product index calculation. The singular part is nonpositive by the mollification argument of [the slope proof, §2](horizon-slope.md). The strict variant follows from the uniform index perturbation in [the trapping criterion](terminal-jang.md), which gives a fixed negative bound for the sum of the divergence and the tangential term at large $u_i$. Test by $v_i$. The left side is
$$
  \frac1{r_i-T}\int_{\{a_i+T<u_i<b_i\}}
                     |D^Y f_i|^2/\nu_i\,d\mu_Y
$$
on this neighborhood. It bounds the total variation of $v_i$ from below up to the volume of the neighborhood divided by $r_i-T$. Pass to the limit by lower semicontinuity and dominated convergence on the right. Then decrease regular later cuts to $Y$ as in §5. Their footprints are in a common compact comparison, the second forms converge and the indicators converge almost everywhere after smooth threading since the cut has zero three-volume. The strict constants can be taken uniform on sufficiently close slices by the common short collar. This proves (8).

## 7. Varying the constraint data

Let $d_i\to d$ in the marked constraint manifold, and take $y_i$ in their respective smooth maximal globally hyperbolic developments. Assume the same divergence of the excess on a fixed marked $B$. There are two conclusions.

**At every center $d$**, after subselection there is a past $P$ in the limiting development as in §§2–3, with $\overline{B_0}=F$, (3), the nonnegative expansion and (8). For continuous nonnegative $w$ of compact support in $(0,\infty)$ one has
$$
  \int_{Y\cap N}m(q)W(\tau(q))\,d\mathcal H^2(q)
        \le\int_{B_0}\sup_{t\ge0} w(t)(1+t\theta(x)/3)^3\,d\mu_h(x).
                                                                         \tag{9}
$$
The trace inequality in (2) follows. It is strict under the stated normal tidal condition, even at these centers. We do not infer that $P$ has infinite height at every center from (9).

**On a single residual set of centers $d$**, all the conclusions of Theorem 1 hold for such limiting pasts including infinite height and the specific measure $\Pi$ of the background normal flow. This is simultaneous for arbitrary $d_i\to d$, arbitrary $B$ and all choices of the events as above, with subselection allowed. One can use the full critical topology or any of the Baire parameter spaces of [the minimal limits argument](minimal-limits.md).

Here are details. Use the exhausting compact comparisons in that argument, §2. Take countably many dense-point observations $L_i-d_i(p,y_i)$ on the comparisons, with $d_i(p,y_i)$ now denoting time separation in the $i$th development. Points before the marked slice can be included by the time-reversed compact comparison. All the diagonal bounds and the conclusions in (5) use only persistence of strict chronological relations and compactness. The limiting geodesics from fixed bounded-deficit points use smooth convergence on each proper finite segment of the background geodesic. Maximization from the slice passes to such segments by persistence of any strictly longer competitor. A generator in the background only needs its own proper prefixes. The strict index calculations use common compact collars. For the barriers in §3 the fixed spacelike local patch persists in the comparison, and its limiting support and expansion are unchanged. These observations give §§2–3.

For (7) use the compared compact patch of $Y$, with converging induced metrics and second forms. Its compact subset used for the polar starts is still acausal for large $i$. Any contrary causal connection has a limit in a slightly enlarged compact comparison through a later Cauchy level, by the same causal speed and first-exit argument. For coincident limiting points local temporal charts of the slice exclude small connections and a strictly increasing comparison time excludes excursions. This also justifies using disjoint polar segments from these patches. The clocks $\tau_i$ converge there by compact comparison of the initial shadows and their maximizing segments. For instance enclose the entire compact patch in the interior of a compact causal comparison down to $\Sigma$, with lateral margin for all past causal curves. The first-exit argument and upper semicontinuity of causal length give the upper bound, and timelike competitors give the lower bound. Thus the lower estimate, including multiplicity, and (8) apply without change.

For the upper estimate in (9) the normal integral per label is bounded by the sup in (9) with the nearby data. It vanishes eventually almost everywhere off $B_0$ by (5), and uniform convergence on the support gives (9). To see strictness in (2), the upper bound can be improved on any common short collar of the normals over $\overline B$. Write $z(x,t)=J(x,t)^{1/3}$ there. For any small $\sigma>0$ use, instead of $1+t\theta(x)/3$, the smaller of this number and
$$
                     [z(x,\sigma)+(t-\sigma)z'(x,\sigma)]_+.       \tag{10}
$$
Indeed the identical comparison holds for the nearby data on every maximizing interval by concavity, since the common short collar is prior to cut. A uniform such collar follows from smooth normal coordinates, local maximization and compact Cauchy comparison. The improvement passes to (9) by continuity. Use monotone approximation of the optimizing weight $w(t)=(1+(\alpha t)^{3/2})^{-2}$ from compact supports. At every label with $\theta(x)>0$ the straight upper bound has a unique maximizing $t_*(x)=\theta(x)^2/(9\alpha^3)>0$ for this weight, strictly better than the limit at infinity. If the tidal condition holds then $z$ departs strictly below its initial tangent on every positive prefix. For $\sigma<t_*(x)$ the new supremum is strictly smaller by concavity. Choose $\sigma$ small enough that this occurs on a positive-volume subset, which exists since (9) already forces nonzero expansion norm. Integrating gives strictness.

For the last, generic, assertion let $e_d(x)$ be the entire future duration of the unit normal geodesic in the background. It is lower semicontinuous jointly in the data and the marked label by smooth dependence on compact prefixes. The functions
$$
                d\longmapsto
        \int_{|x|\le n} \frac{e_d(x)}{1+e_d(x)}\,d^3x,\qquad n=1,2,\ldots
$$
with value one for the integrand at infinite duration, are bounded lower semicontinuous by Fatou. Take their common residual set of continuity points, for example by removing the boundaries of their open rational strict superlevels. At such a point and along any sequence as above the negative parts of the differences of the integrands tend to zero in $L^1$ by dominated convergence. Convergence of the integrals gives full $L^1$ convergence on each marked ball. Pass to one subsequence with $e_{d_i}(x)\to e_d(x)$ in the extended interval almost everywhere.

This recovers the concentration argument in §4 even at a finite end $l(x)=e_d(x)$. Indeed no counted time can exceed $l(x)+o(1)$ at such a label. If $t_i\to l$ on maximizing intervals, compare $J_i(x,t_i)^{1/3}$ to the tangent at a fixed $0<\sigma<l$ and then let $\sigma\uparrow l$. The upper limit is at most $j(x)^{1/3}$. To check this even for unbounded negative derivative, the positive slopes are bounded above by the initial slope, and for a negative slope the tangent value at $l$ is at most $z(x,\sigma)$. The same proof applies at a finite side hit. If maximization fails at a time before $l$, a strict competitor persists and precludes all later maximizing times for large $i$. This proves (6) with the original $\Pi$ and completes the generic assertion.

In particular, at a center with normal tidal nonvanishing, the **closed** numerical condition $\|\theta\|_{L^3(B)}\le c_3 I_h$ already gives a uniform additive estimate on some neighborhood of the center, by contradiction with strictness in (2). No equality-case rigidity theorem for the full spacetime is required. More generally (10) provides a test based on the actual short evolution. It is a necessary budget for the same limiting set as the strict past outer enclosures. Nothing here supplies the future trapped surface of the local conjecture or rules out the remaining large-data configurations.
