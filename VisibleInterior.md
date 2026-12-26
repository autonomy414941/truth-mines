# Trapped surfaces cannot signal to the interior of the available free-fall region at infinity

**Paper theorem for audit.** This is a visibility result for the physical spacetime, including when the shortest limiting free-fall time is finite. Its hypothesis past a sufficiently far outgoing null cone is a decay bound only for signed tidal primitives on existing prefixes of one family of timelike geodesics. No survival time is prescribed. Every compact weakly future trapped surface is excluded from sending even a single signal to arbitrarily large radii with a fixed positive margin below the shortest limiting delay. We also obtain the exact proper-time comparison on all such interior regions.

The issue is the connection between [Christodoulou, A34 and A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). Compare the conformal completion, future asymptotic predictability and asymptotic chronological consistency hypotheses in [C.-M. Claudel, arXiv:gr-qc/0005031v2, Theorem 3.2](https://arxiv.org/abs/gr-qc/0005031). We only need a physical portion near the end. The argument combines a refinement of the causal action estimate with very tilted spacelike slices and an area count. The affine lengths, multiplicities of cut points and energy boosts of arriving rays need not be controlled.

## 1. Statement

Use the smooth four-dimensional maximal vacuum development on $\mathbb R^3$ with $g-I=O_8(|x|^{-\lambda})$, $k=O_7(|x|^{-1-\lambda})$ in the initial end coordinates, $\lambda>1/2$, gaining an inverse radial power per derivative. Use the known exterior, the outgoing reference boundary $C_0$, and the labels and fields of FreeFall.md §1. Thus for area radius $w$ on initial coordinate spheres, the exterior optical functions have $u|_\Sigma=-w$, $v|_\Sigma=w$ and $C_0=\{u=-w_b\}$ from an initial sphere chosen sufficiently far out. Put
$$
 \begin{aligned}
  V&=-\nabla u,\quad e_3=-2\nabla v,\quad e_4=2\Omega^2 V,\quad
                   T_o=e_4+e_3/4 ,\\
  \chi(q)&=-\mathbf g(T_o,V)(q),\qquad
   F(h,q)=\gamma_q(h)=\exp_q(hT_o(q)),\quad q\in C_0,\quad 0\le h<L(q),\\
  H&=\chi(q)h,\qquad\bar v=v(q),\qquad
  \mu(R)=\min_{q\in C_0,\,v(q)=R}\chi(q)L(q).
 \end{aligned}
$$
Here $L(q)$ is the maximal future proper time of this geodesic. We choose $w_b$ with room on the known side for the same exterior theorem starting at $w_b-2$. In particular the known region includes $u\le-w_b+1$. Use the estimates of ExteriorDelay.md §2 based on [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) and the input-size and domain checks there.

Fix $1/2<\beta\le1$. Along just the above probes, in parallel orthonormal rest frames let $\mathcal R_q$ be the electric tidal matrix in the Jacobi equation. Assume for every fixed $D>0$ and all sufficiently late starts, only for existing prefixes,
$$
        \left|\int_0^h\mathcal R_q(t)\,dt\right|\le K_D \bar v^{-\beta},
                     \qquad 0\le h\le D,\quad h<L(q).               \tag{1}
$$
By SparseDurations.md the limit $M=\lim_{R\to\infty}\mu(R)$ exists in $[0,\infty]$. In the present choice of exterior in fact $M>0$, as checked below. Infinity is allowed. In that case A26 already follows by FreeFall.md.

**Theorem.** For each finite $0<B<M$ the following hold.

1. On $0\le H\le B$, $\bar v$ sufficiently large, the map $F$ is defined and is a smooth embedding. For $p=F(h,q)$ in this region,
$$
       h+\bar v/2=\sup\{v(r)/2+\mathrm{length}(\sigma):
                           r\in C_0,\ v(r)\ge v_*,\
                               \sigma\text{ future causal from }r\text{ to }p\} .
                                                                    \tag{2}
$$
Here $v_*$ is a fixed sufficiently large threshold. The unique maximizing image with its start is the indicated observer segment. In particular every ambient causal path joining two such points is represented on the abstract region of labels with $H$ bounded by a fixed $B_1\in(B,M)$ and with $\bar v$ above a fixed lower edge. It is not assumed to remain in the region in the definition of a competitor.
2. For each smooth compact closed embedded spacelike surface $S$ with both future expansions nonpositive, for all sufficiently large $R$ depending also on $S$,
$$
            J^+(S)\cap\{F(h,q):\ \bar v=R,\ 0\le H\le B\}
                         =\varnothing .                            \tag{3}
$$
Equivalently the lower limit of the infimum delay reached on late cuts, over existing probe points, is at least $M$, with empty infimum $+\infty$.

Define the open past set
$$
 \mathcal V=\{p:\ \exists\,B<M,\ R_j\to\infty,\ \bar v_j=R_j,\
                   0\le H_j\le B,\quad p\ll F(h_j,q_j)\}.
$$
Only finite $B$ are used. Then $J^+(S)\cap\mathcal V=\varnothing$ for every such surface. If a terminal chronological past is contained in $\mathcal V$, even its boundary cannot contain a point of a **strictly** future trapped surface. Thus in particular the positive finite mass terminal cones of LargeShearTrapping.md Theorem 2 cannot bound such pasts under (1). This conclusion assumes that the cuts on that sheet belong to the boundary of the specified past.

## 2. The full interior delay comparison

We explain the improvement over a proper-time statement requiring large multiples of the desired width. Fix
$$
                 0<B<B_1<B_2<M .
$$
For all sufficiently late labels the whole slab through $H=B_2$ and an open neighborhood of it exist by the definition of the limit. Use $1/2<\alpha<\alpha'<\beta$ with exterior loss $\xi<1-\alpha'$. Increase $\alpha'$ slightly in the geodesic estimate if necessary. By FreeFall.md §2 the map is locally a diffeomorphism and on the abstract positive slab with its pullback metric
$$
  T=\partial_h,\qquad
      -T^\flat=d\tau=dh+d\bar v/2,\qquad
          |\nabla T|_{G_T}\le C_B\bar v^{-\alpha'},\qquad
                        G_T=\mathbf g+2T^\flat\otimes T^\flat .      \tag{4}
$$
Constants here may depend on all fixed heights. The proof uses the signed integral in the equation for the first derivatives of geodesic variations. No global injectivity is required. Attach the known-side collar on the abstract space as in FreeFall.md §3. One can use the smooth unit extension of the observer there with the same decay. The known side of a point on $C_0$ contains its whole past down to the initial surface.

We need the following precise fact about (4). In the abstract slab, on a future causal arc with $B\le H\le B_1$, in the region $\tau\ge\tau_0$, the net decrease of $H$ tends uniformly to zero as $\tau_0\to\infty$. The arc can have arbitrarily large finite time length. In particular a past lift starting at $H\le B$ cannot reach $B_1$ before falling below the bottom time $\tau_0$. We give the domain details for the action estimate because the available space above the arc can be a very small fixed fraction of its height.

### 2.1. Restricting the constant translations

Use the scaled boxes and exponents of FixedWidths.md §§2–4. Specifically set $L_0=c R^\alpha$ near crossing label $R$, choose $0<\delta<1$ with $\alpha(1+\delta)>1$, then $\kappa>0$ and $0<e<10^{-4}$ with $100e<\min(\kappa,1-\delta-\kappa)$. Work in length units $L_0$. The upper proper-time edge is now given by $H=B_2$. Its graph in the scaled flow coordinates is uniformly Lipschitz by $c_0\le\chi\le C_0$ and $|d\chi|\le C R^{-1+\xi}$ in physical label coordinates. Flatten it with the depth coordinate $(B_2/\chi-h)/L_0$. The time derivative in this coordinate still gives the observer up to sign in scaled units. The estimates of (4), uniform metric comparison and the negative strip of size comparable to $L_0$ give the same smooth HalfBox.md coordinates and estimates as in FixedWidths.md §2, exactly as for the variable top of SparseDurations.md §4. In particular there is a uniformly bi-Lipschitz vacuum chart with scaled $W^{1,4/e}$ metric control, a $C^{1,1-e}$ graph for $C_0$, and $C^{0,1-e}$ bounds on the metric, observer and scaled affine field $L_0 V$ on that graph. These bounds include the one-sided estimates up to the top. Write $g,V$ for the scaled metric and affine field until returning to physical units.

Use the time parametrization and stopping rule of FixedWidths.md §4. The reference generator is $\Gamma(t)$ on the graph. At the start $b=H/L_0\asymp L_0^{-1}$. The causal arc $\Gamma(t)+Y(t)$ is stopped at the first of its end, parameter length $d=b^\kappa$, or $|Y(t)|=C_3 b$ with the fixed sufficiently large constant from that proof. The bounded coordinate change aligning the time axis at the start is as there. For any point $Q$ of the reference graph in the smaller patch and $|Z|\le(C_3+2)b$, up to a first exit the physical delay satisfies
$$
           H(Q+Z)/L_0=-g_Q(V(Q),Z)+O(b^{2-e}).                    \tag{5}
$$
This is the graph calculation of NearTopAction.md (3), obtained by integrating the observer from the actual foot and using graph tangency. For a first exit through the top the left side would be $B_2/L_0$. There is a fixed scaled margin on the negative side and the tangential sides. The estimate is used also for fractions of the translation to rule out such an exit.

In the fixed-translation proof of NullAction.md §§2–6, we only require estimates, for this particular step, at translations
$$
       Z=\theta Y(t_0)+Z_1,\qquad
       0\le\theta\le1,\quad 0\le t_0\le l,\quad
                  |Z_1|\le c_* b                                  \tag{6}
$$
with a small **fixed** $c_*>0$, where $l\le d$ is the stopped length. For the non-Gaussian part of that proof it suffices to take $Z_1=0$, since the derivative estimate on a segment uses only its radial contraction to zero. The enlargement supplies the heat kernel margins. The following check handles the relatively large angular disks.

In the smoothing range $b^3\le \rho\le b^{1+e}$ the moving disks of NullAction.md §3, before translation, are within $C\rho^{2-e}$ of graph points $Q$ at distance at most $C(d+\rho^{2e})$ from $\Gamma(t_0)$. The same holds for any disk center time in the step, since the total time length is at most $d$. The $C^{0,1-e}$ bounds and (5) imply
$$
   -g_Q(V(Q),Z)\le
       \theta\, B_1/L_0+C c_* b+C b(d+\rho^{2e})^{1-e}+C b^{2-e}.
$$
The last two terms are $o(b)$ and this remains true with the smoothing error $C\rho^{2-e}$. Thus for $c_*$ sufficiently small depending on $(B_2-B_1)/B_1$, every required disk lies inside the chart with a margin of size at least $c_* b$ after decreasing $c_*$ if necessary. This is a first-exit argument along straight translations, since the same upper bound works at every fraction. There is no claim that the whole coordinate ball of radius $C_3 b$ about the graph lies on the available side of the top.

### 2.2. The loss and the lift

Use a smooth cutoff equal to one on the required sets with a smaller margin comparable to $c_* b$, with derivative bounds $C_j b^{-j}$, obtained by ordinary convolution of a neighborhood. The proof in FixedWidths.md §3 now applies on (6) with the following localization. In the heat semigroup estimate centered at $\theta Y(t_0)$ use the translation Hessian only up to distance $c_* b/2$, and absorb the complement by the Gaussian tails since $\rho\le b^{1+e}$. All convolutions in the disk calculation likewise have this margin. Polynomial losses from cutoff derivatives are harmless on these tails. The same reasoning covers the scale $\rho/\sqrt 2$ and the estimates at the center all the way down to zero. The derivative estimate is needed only on segments from zero to $Y(t_0)$ uniformly for all upper integration endpoints $l'\le l$. In fact the final chain rule of NullAction.md §6 evaluates that derivative only at $Y(t_0)$, and its endpoint value uses the radial segments. Thus we obtain for these actual stopped paths
$$
 \left|\int_0^l(g_{\Gamma+Y}-g_\Gamma-\partial_Yg_\Gamma)(V,V)\,dt\right|
 \le C\left(l b^{3(1-e)}
           +b^{1-30e}\left(\sup |Y|+\int_0^l|Y'|\,dt\right)\right) .
$$
Here the smooth affine reference generator is unchanged. This is the estimate (6) of FixedWidths.md with no requirement of a large multiple of the delay on the available side.

The displacement stop and affine first variation of §4 there give
$$
        H_{\rm end}/L_0-b\ge c\int_0^l |Y'|^2\,dt-C b^{2-60e}.
$$
As in that proof a displacement stop loses nothing, since its first term is bounded below by $c b^2/d$. For full steps the loss in physical units is at most $C L_0^{-1-\delta}\Delta\tau$, using $\Delta\tau\asymp L_0 d$ by (4). A last partial step costs at most $C L_0^{-\delta}$. Summing gives the asserted loss tending to zero since $L_0\asymp\tau^\alpha$ and $\alpha(1+\delta)>1$. The arc is traversed inside the physical slab and can be stopped and restarted there. As in FixedWidths.md §4 there can be only finitely many restarts over a finite time interval.

Lift any competitor in (2) backwards, starting from the specified preimage of $p$. It cannot leave at the upper edge while $\tau$ is large, by the preceding estimate. It stays in compact parameter ranges until reaching $h=0$ or the fixed bottom time, since $h$ is bounded and $\tau$ decreases. The differential comparison in (4) gives a limiting lift at any proposed earlier stopping point, and the local diffeomorphism continues it. Choose the bottom sufficiently high to avoid the lower label edge. The compact bottom has compact causal shadow on the initial surface. As each $r\in C_0$ is reached from the initial sphere $w=v(r)$, a competitor starting with $v(r)$ sufficiently large cannot meet this bottom. At a hit on $h=0$ the remaining past portion down to $r$ must be a generator of $C_0$ by monotonicity of the known optical functions. A positive $h$ cannot represent $r$ by achronality. The entire competitor therefore lifts.

Integrating (4) proves (2), with equality only along the observer line by Lorentzian reverse Cauchy–Schwarz. The threshold in (2) may be chosen large enough for all displayed starts. Two competing observer representations give equality by comparison in both directions, hence agree. Applying the same argument with a slightly larger $B$ proves embedding, with transversality at the initial face. For a causal path between two displayed points prepend the observer segment of its starting point. It lifts by what was just proved, and its initial observer portion lifts along that exact line by local uniqueness starting at $C_0$. Thus $\tau$ strictly increases along any nonconstant causal path joining points of the displayed region, and the assertion on ambient causal comparisons follows. The lift need not stay in a small coordinate patch about the endpoints.

## 3. The known strip and a first exclusion

We recall the area argument of Visibility.md. If $S$ is as in the theorem and $E=\partial J^+(S)$, then any spacelike patch **acausal in the whole spacetime** and disjoint from $S$ meets $E$ in area at most $2|S|$. Each arrival comes from one of two normal directions. Through a first arrival the area Jacobian is at most one by Raychaudhuri, also at a first focal endpoint, and the hitting-time derivative adds only multiples of the null tangent. Acausality allows each initial normal label to be counted at most once. Countable implicit-function patches and the area formula give the estimate including multiple arrivals. The same bound holds for the reached portion of the last cut of an achronal null sheet with nonpositive future expansion, disjoint from $S$ and starting outside $J^+(S)$. Use first hits on this sheet and project forwards to its last cut. The first hits are transverse, since otherwise the generators would coincide backwards to the start or to $S$. A second such hit of the same ray would contradict achronality by a corner shortcut. The projection does not increase area. These are (V1), (V2) of that note.

There is a fixed $H_0>0$ such that all sufficiently late observers exist up to $H_0$ and stay in the known region $-w_b\le u\le-w_b+1/2$ up to this delay. On bounded $u$ strips there, $\Omega$ and its reciprocal are bounded as in ExteriorDelay.md §2, uniformly for the reference spheres in a compact range of sufficiently large radii. The connection estimates for $T_o$ are $O(v^{-1+\xi})$. The initial boost is one, so on a sufficiently small fixed proper-time interval the boost stays bounded by integration of its logarithmic derivative, and $|du/dh|+|dv/dh|$ is bounded. Smooth continuation in the known exterior on the resulting bounded optical ranges proves existence with the stated margin. We can take $H_0$ smaller once more. This proves $M>0$.

For each fixed compact $S$ the whole of this first region lies outside $J^+(S)$ at late labels. We detail why this holds even when $S$ lies partly outside the original reference cone. Choose a fixed $w_*>w_b+2$ so large that the farther strip $u\le-w_*$ is outside $J^+(S)$ on the known side above the slice. For $S$ on or to the future of the slice, every signal has some initial predecessor in the compact shadow of $S$ there. For the part in the past, use the compact future shadow on the slice instead. Both shadows are bounded by compactness and the Cauchy property. The past on the known side to the initial surface has initial radii at least $-u$.

Suppose a signal reaches a point with $v=R$, $-w_b\le u\le-w_b+1/2$. Let $L_R=R^\alpha$. The incoming sheet $v=R+L_R$ from $u=-w_*$ through $u=-w_b+1$ is achronal, with nonpositive expansion by the initial inward sign and Raychaudhuri. It is disjoint from the fixed $S$ for large $R$, by the initial incoming predecessors of radius $R+L_R$. We claim the reached area of its last cut is at least $c L_R$. Use physical angular coordinates on a disk about the signal, transported first on $v=R$ by the incoming null direction with $u$ as parameter, and then by $e_4$ with $v$ as parameter. The angular metric is uniformly comparable to Euclidean on disks of radius a fixed small multiple of $R$ by the exterior comparisons and integration of the two second forms on these intervals. The metric on this box is
$$
  -2\Omega^2(du\,dv+dv\,du)
                   +\gamma_{AB}(dy^A-b^A du)(dy^B-b^B du),\qquad
                |b|\le C L_R R^{-1+\xi}=o(1).
$$
For the shift, it vanishes on $v=R$ and its $v$ derivative is the angular bracket of $e_4$ and the incoming direction normalized on $u$. This is $O(R^{-1+\xi})$ in physical units by the known-side estimates on $\nabla e_3,\nabla e_4$ and the lapse comparison. The bracket is angular since the two normalized directions differentiate $u,v$ as coordinate vectors.

Interpolate linearly in $v$ to the last cut and to any angular displacement of length at most $c\sqrt{L_R}$. The negative contribution is at least $c'/L_R$ in magnitude and dominates the spatial cost for sufficiently small $c$, using the fixed positive $u$ margin. This gives the asserted reached area. It contradicts the bound $2|S|$. Applying the result with the actual $v$ of the observer point, which differs from the label by $O(1)$, proves (3) through $H_0$.

## 4. Tilted boxes and ambient acausality

Suppose (3) fails at arbitrarily large $R$. Increase $B$ slightly within $(0,M)$ if necessary and use $B>H_0$. The first passage along the vertical observer from $H=H_0$ to a reached point gives $p_*=F(h_*,q_*)\in E$ with
$$
                 \bar v=R,\qquad H_0\le \chi(q_*) h_*\le B .
$$
We use (2) and the path-lifting result with a slightly larger target height still below $M$. Put $L_R=R^\alpha$ as above. In physical label coordinates $y$ transported along $e_4$ about $q_*$ and centered at zero, use the box coordinates
$$
  r=h-h_*,\qquad x=(\bar v-R)/L_R,\qquad z_*=y/\sqrt{L_R},
       \qquad t=r+x,\quad x_1=x-r .
$$
A fixed small centered box in $(t,x_1,z_*)$ remains in the embedded region. Indeed the variation of $\chi$ is $O(L_R R^{-1+\xi})=o(1)$ and there is a fixed positive height margin on both sides.

At $h=0$ the metric in $(h,\bar v,y)$ has expression $-dh^2-dh\,d\bar v+\gamma_{AB}dy^A dy^B$ in quadratic form notation, with $\gamma$ uniformly comparable to Euclidean. This follows from $e_4$ being null, perpendicular to the angles and having pairing $-1/2$ with $T_o$. The coefficients involving $dh$ remain exact by (4). The others change by $O(R^{-\alpha'})$ by the Lie derivative along $T$ and uniform observer metric comparison in the original unscaled labels. Thus in the indicated box
$$
 L_R^{-1} F^*\mathbf g
      =\tfrac14(-dt^2+dx_1^2)+\gamma_{AB}\,dz_*^A dz_*^B
            -L_R^{-1}dr^2+O(L_R R^{-\alpha'})                    \tag{7}
$$
in component norm. This gives uniform causal speed and uniform timelike inner cones about the future $t$ axis in these coordinates. The area of a spatial two-surface in a $t$ slice is bounded below by a fixed constant times $L_R$ times its Euclidean area.

We check that these slices in the box really are acausal in the ambient spacetime. A proposed causal curve between two distinct points of a single slice lifts by §2 with the endpoint parameters as given. Its total $\tau$ increment is $O(L_R)$. The bound $|d\bar v/d\tau|\le C$ on the lift follows from (4) and uniform label metric comparison. Thus every point of the lift has label $R+O(L_R)$. On this entire interval of labels and through all the bounded lifted heights, $dh+L_R^{-1}d\bar v$ is positive on nonzero future causal vectors. Indeed (7) applies locally about every label with its own angular chart, with the same $L_R$ and the same covector. The comparison uses $L_R R^{-\alpha'}=o(1)$ and the sign can be read on $T$. Hence $t$ strictly increases, a contradiction. This argument does not assume causal convexity of a small chart.

For completeness apply the local estimate (V4) of Visibility.md with (7). The whole box is disjoint from $S$ at large $R$ by its initial predecessors. For each spatial coordinate point in a fixed smaller Euclidean ball, the vertical line has a point strictly before $p_*$ and another strictly after $p_*$, by the timelike inner cone. The first lies outside $J^+(S)$, the second inside $I^+(S)$. The unique boundary passage therefore forms a uniformly Lipschitz graph over that ball by the same inner cones and achronality. At a differentiability point the incoming normal generator of $E$ supplies a one-sided null tangent. The causal speed bound with $t$ as parameter gives a uniform positive lower bound on the norm of the derivative of the graph function. Euclidean coarea then gives a fixed positive lower bound on the integral in $t$ of the Euclidean two-areas of its level sets. But each such area is at most $C |S|/L_R$ by §3 and acausality. This contradiction proves (3).

The final conclusions follow by transitivity and by perturbation of strict inequalities. In detail if a strict trapped surface touches the boundary of a chronological past $P\subset\mathcal V$, a small smooth ambient deformation supported near a contact point can move that point into $P$ while preserving embeddedness, spacelikeness and both strict signs on the compact surface. For example a small move to the timelike past of a boundary point suffices by openness of chronological relations. This contradicts (3). In the case of a compact trapped graph on a smooth boundary sheet one can move the whole surface slightly to the past to put it inside $P$.

**Scope.** We have excluded visibility with a fixed gap below $M$. The result allows signals at delays approaching a finite $M$ without such a gap, and gives no claim that every compact-trace terminal past belongs to $\mathcal V$. A trapped surface elsewhere in the domain generated by an open neighborhood of the trace need not meet that past. These distinctions remain relevant to the proposed implication from the local conjecture to the affine test.
