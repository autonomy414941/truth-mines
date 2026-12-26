# A restart for the original maximal clock using auxiliary vacuum cylinders

This is a paper proof. It supplies the fixed-scale implication needed in QuantitativeMaximal.md and MemoryOfCompression.md. It also gives a local estimate in terms of an available spacetime neighborhood. No quantitative global Sobolev constant or positive lapse floor for the original solution is required as an input. The auxiliary and original maximal foliations may disagree immediately.

## Statement

Use the smooth AF maximal class of OneSidedContinuation.md, including its initial and proper-strip hypotheses. In particular the vacuum evolution has a global normal time $t$, zero shift, lapse $n\to1$ at infinity, $\partial_t g=-2nk$, and complete slices diffeomorphic to $\mathbb R^3$. Breakdown means failure of smooth continuation with the normalized maximal foliation, as in [Parlongue, arXiv:1004.4309, Theorem 1.1.4](https://arxiv.org/abs/1004.4309). Loss of an auxiliary differentiated exterior estimate alone is not such a breakdown. Write $v(g,r)$ for the infimum of ratios to Euclidean ball volume through radius $r$, capped at one, and $\mathcal E$ for the integral of the normal Bel–Robinson density.

**Restart lemma.** Fix $b>0$. At any regular slice $t_1$ assume in units of length $l$ that
$$
 v(g(t_1),l)\ge b,\qquad l\mathcal E(t_1)\le1 .
$$
Then an actual finite breakdown time satisfies $t_*-t_1\ge c(b)l$, with $c(b)>0$ depending only on $b$. The conclusion concerns the given evolution, including its original elliptic choice of clock.

One could read this directly from the large-data statement in [Klainerman–Rodnianski–Szeftel (KRS), arXiv:1204.1767, Theorem 2.2](https://arxiv.org/abs/1204.1767) and a continuation argument. Because the reduction there changes the data outside an initial ball, we give a proof using only the **small-data** evolution result, the spatial harmonic radius theorem, extension of small maximal data and classical smooth results. The argument below does not give the quantitative higher derivative estimates in the large-data theorem.

## 1. Auxiliary spacetimes

Set $l=1$, $t_1=0$ by scaling and translation. By the integrated Codazzi, Gauss and maximal identities (KRS Remark 2.4),
$$
 \|\mathrm{Ric}\|_2+\|Dk\|_2+\|k\|_4^2\le C
$$
on this slice. KRS Theorem 2.5 gives harmonic charts about every point with $g-I$ arbitrarily small in $L^\infty$ and the scale-adjusted $L^2$ norm of its second partial derivatives arbitrarily small. Each chart contains a coordinate ball with a fixed margin after decreasing the common radius by a numerical factor, by metric comparison and completeness. On the smaller ball, rescaled to the unit ball, one gets
$$
 \|\bar g-I\|_{H^2}+\|\bar k\|_{H^1}<\epsilon
$$
for any predetermined small $\epsilon$ at the cost of a common physical radius $r=r(b,\epsilon)>0$. Indeed $\|\bar k\|_4\le C r^{1/4}$ and $\|\bar D\bar k\|_2\le C\sqrt r$. The lower derivatives of the metric and $\|\partial\bar g\|_4$ follow by interior interpolation and Sobolev embedding, so the Christoffel correction to $\partial\bar k$ is small as well.

Use Czimek's *An extension procedure for the constraint equations*, as stated also in [arXiv:1807.08306, Theorem 3.2](https://arxiv.org/abs/1807.08306), on this maximal vacuum ball. The resulting complete AF maximal vacuum data agree on the ball and have size $C\epsilon$ in $H^2_{-1/2}\times H^1_{-3/2}$ relative to Euclidean data, with all higher corresponding norms finite. In particular the initial global metric in these coordinates is uniformly close to Euclidean by scaled Sobolev on annuli. Spatial curvature, $k,Dk$ in $L^2$ are small by the same weights, ordinary interpolation and the curvature formula. The vacuum identities give the spacetime curvature bound as well. Use KRS Theorem 2.10, including higher regularity (2.13) and their smooth local theory in Theorem 5.1, for these small data. We obtain a smooth auxiliary solution with normalized maximal time $s$ on $[0,1/2]$, in the new units, with
$$
 \sup_s\big(\|W\|_2+\|K\|_2+\|DK\|_2\big)\le C\epsilon,\qquad
 \inf_s v(h_s,1)\ge c_0>0. \tag{1}
$$
Here $W$ is spacetime curvature, $K$ is the auxiliary second form and $h_s$ the spatial metric. The numerical $c_0$ absorbs the convention for ball ratios in KRS. Write $m$ for the auxiliary lapse, $U$ for the auxiliary future unit normal and use auxiliary normal transport for labels $y$. All data and solutions used in this step are smooth AF. Finiteness of higher norms for each individual extension on a proper time strip suffices for ordinary normal coordinates and differentiations. No uniform high norm enters (1).

## 2. A family of moving cutoffs

We detail how to obtain a causal cylinder of definite duration and a lapse floor from (1). This avoids using any near-identity spacetime coordinate bound as an extra conclusion of the small-data theorem.

The lapse equation $\Delta m=|K|^2 m$ and normalization give $0<m\le1$. At each $s$, (1), Gauss and the maximal estimate give uniformly bounded $L^2$ Ricci curvature. Thus the harmonic radius theorem supplies coordinate balls of uniform size, with uniform comparison and $H^2$ bounds, hence $C^{0,1/2}$ metric control. We have a uniform inhomogeneous $H^1\to L^6$ inequality by using smaller balls of a separated cover. The overlap bound follows by packing disjoint smaller balls in an enlarged harmonic chart. In particular $\|K\|_6\le C\epsilon$. The volume form $d\mu$ is exactly fixed in the $y$ labels by maximality.

At **any** anchor time $\sigma$ take a smooth scalar seed $a$ in $[0,1]$, equal to one on a centered ball of fixed small radius and zero outside a concentric ball of another prescribed small radius $d$. Both radii are intrinsic at $\sigma$. It can be chosen with $|\Delta_{h_\sigma}a|\le C_d$ by using an ordinary radial cutoff in a harmonic chart. This also applies at $s=0$ to separate a center from the complement of the initial coordinate unit ball. Keep its right hand side fixed in the transported labels and solve
$$
 (1-\delta\Delta_{h_s}) f_s=a, \qquad 0<\delta=\delta(d)\ll1 . \tag{2}
$$
Use the $H^1$ solution by coercivity. Truncation gives $0\le f_s\le1$ and $\|f_\sigma-a\|_\infty\le\delta C_d<1/100$. On all slices the interior $W^{2,4}$ estimate in harmonic coordinates gives $\|Df_s\|_\infty\le C_d'$ since the equation has no coordinate drift and its coefficients have uniform Hölder bounds.

In the common volume form, $\partial_s h_s^{-1}=2mK^{\sharp\sharp}$, so
$$
 (1-\delta\Delta_{h_s})\dot f_s
   =2\delta\,\operatorname{div}_{h_s}(mK^{\sharp\sharp} df_s).
$$
The differentiation follows also by difference quotients of the coercive forms on each smooth AF strip, on which metric comparison and bounds on the coefficients and their time derivatives may first depend on the individual solution. Local elliptic regularity gives the classical derivatives. The vector field on the right inside the divergence, including $2\delta$, is bounded in $L^2\cap L^6$ uniformly. Consequently $\|\dot f_s\|_\infty\le C_d''$ uniformly. Indeed if $u=\dot f_s$, the energy bound first gives bounded $\|u\|_2$. Testing with $(u-j)_+$ for $j\ge0$ gives
$$
 \|(u-j)_+\|_6\le C|\{u>j\}|^{1/3},\qquad
 |\{u>i\}|\le C(i-j)^{-6}|\{u>j\}|^2,\quad i>j.
$$
Start at $j=1$ and use successive increments $A2^{-n}$, $n\ge1$, with $A$ large. The recursion forces the measures to zero (induct with decay $2^{-6n}$ and the initial measure bound). Repeat for $-u$.

Thus $f_s$ differs from $a$ everywhere by at most $1/20$ for $|s-\sigma|\le s_d$ with $s_d>0$ uniform. Moreover $f_s$ changes by at most $C_d'''$ per unit $s$ on **any** causal curve, since the intrinsic spatial speed is at most $m\le1$. The two properties are different. The latter gives a domain barrier while the former controls the fixed labels.
## 3. Homogeneous Sobolev and depth of the auxiliary cylinder

Here the initial **global** smallness of the extension is useful. For some fixed small $s_0>0$ and all $0\le s\le s_0$ we claim
$$
 \|u\|_{L^6(h_s)}\le C\|Du\|_{L^2(h_s)} \qquad (u\in C_c^\infty). \tag{3}
$$
Choose $d$ small enough that a ball of intrinsic radius $20d$ is contained well inside a harmonic chart of comparison factor at most two. Apply (2) with anchor at $s$ and any center $x$. At time zero the value at $x$ and any label outside $B_{h_s}(x,d)$ differ by at least $9/10$. The gradient bound at zero implies the inclusion
$$
 B_{h_0}(x,\rho)\subset B_{h_s}(x,d)
$$
for a uniform $\rho>0$, by taking $s_0\le s_d$. This proof needs no gradient bound on the label map.

Divide the initial Euclidean coordinates into cubes of a fixed small side so that each cube and all its neighbors are in the $h_0$-ball of radius $\rho$ about its center, hence in the $h_s$-ball of radius $d$. The measure of every cube is comparable to its initial Euclidean measure. For each cube use a round coordinate ball in a harmonic chart containing this cluster and contained in the $h_s$-ball of radius $5d$ about its center. The chart balls have bounded overlap since every corresponding disjoint cube lies within $6d$ of any common point and has fixed positive volume, and the $6d$ ball has bounded volume. Write $u_i$ for the means in the cubes with respect to $d\mu$. Standard Sobolev–Poincaré on each chart ball, subtracting its mean first, gives
$$
 \|u-u_i\|_{L^6(\text{cube }i)}+
 \sum_{j\sim i}|u_i-u_j|\le C\|Du\|_{L^2(\text{chart ball }i)} .
$$
The discrete homogeneous Sobolev inequality $\|(u_i)\|_{\ell^6}\le C(\sum_{i\sim j}|u_i-u_j|^2)^{1/2}$ follows by piecewise linear interpolation on a fixed periodic triangulation of the unit lattice, equivalence of vertex and function norms on a simplex, and Euclidean Sobolev. Diagonal differences cost a bounded sum of edge differences. Summing the local estimates with bounded overlap proves (3).

Testing the lapse equation with $(1-m-\alpha)_+$ and then decreasing $\alpha$ to zero gives $\|1-m\|_6\le C\|K\|_2$ by (3), since $m\to1$ at spatial infinity. The local interior $W^{2,2}$ bound for $1-m$ now gives
$$
 \|1-m\|_\infty\le C\big(\|1-m\|_6+\|K\|_4^2\big)\le C\epsilon .
$$
All constants just used can be fixed using the upper bound one in (1) for the norms before decreasing $\epsilon$ once and for all. In particular $m\ge1/2$.

In (2) now anchor at zero with a seed $a$ at the origin supported well inside the initial unit ball. Decrease $s_0$ uniformly if necessary. The entire cylinder with labels in $\{a>1/4\}$, $0\le s\le s_0$, belongs to the Cauchy development of the open initial unit ball. Indeed every past causal path to the initial slice must arrive where $f_0>1/10$, by the speed bound after reducing the time once, so its endpoint is in that ball. The auxiliary solution on the strip is globally hyperbolic with its given slices. We can use a slightly larger cylinder by retaining strict margins.

## 4. Domain identification and the height bound

All cylinders are used inside the maximal globally hyperbolic development of the **original restart data**. We record the domain argument in detail since equality of two sets of data only on an open subset is important here.

**Open data lemma.** For an open subset $B$ of the smooth spacelike Cauchy surface $S$ in the full maximal globally hyperbolic vacuum development $M$, its open domain of dependence $W$ in $M$ is itself the maximal globally hyperbolic development of the open data on $B$. In particular every auxiliary development of these data embeds on that domain, preserving time orientation and the initial marking.

Indeed $W$ has Cauchy surface $B$. On the future side it consists of points with entire initial causal shadow in $B$, and likewise in reverse. These are open conditions off the base by compactness of the shadow of a slightly later point and closedness of the causal relation. Near a point of $B$ the statement follows from a small causally convex neighborhood and the spacelike base. Use the Cauchy theorem of Choquet-Bruhat and Geroch to embed $W$ in the maximal development $M_B$ of $B$, and identify the two copies in the disjoint union of $M$ and $M_B$. One can treat components separately. The common future region in either space is **past saturated down to the base**. A causal segment from this region leaving it toward the past before reaching the base would already be past inextendible in $W$ without meeting $B$, contrary to its Cauchy property. The same argument includes a proposed first exit exactly at a missing base point. Consequently all causal curves back to the respective base, and their entire initial shadows, agree in the two descriptions for future points of $W$. The reverse statement holds in the past.

The gluing along the common open set is Hausdorff. Otherwise there are $p\in M\setminus W$, $q\in M_B\setminus W$ approached on their respective sides by the same sequence in $W$, by countable local bases and openness of the two quotient charts. The point $q$ is off the base. Suppose first it is to the future. Take $x\in B$ strictly before $q$ and $q_+$ slightly to its future in $M_B$. For large indices the common points lie strictly after $x$ and strictly before $q_+$ there. By saturation the first relation holds in $M$, hence $p\in J_M^+(x)$ by closedness. If $p$ were on $S$, acausality would imply $p=x\in B$, impossible. Thus $p$ is to the future of $S$. Every $y\in I_M^-(p)\cap S$ lies in the compact subset $J^-_{M_B}(q_+)\cap B$ of $B$. Indeed such a $y$ precedes the common points for all sufficiently large indices, so use the agreed initial shadows. This compact set is closed also in $S$. It therefore contains every initial causal predecessor of $p$. To see the density used here, take points just after the initial endpoint on a causal curve to $p$ and project them back to $S$ by a local timelike threading. These projections are strict predecessors tending to the endpoint. Thus $p\in W$, a contradiction. Reverse time for past $q$.

The resulting space is a smooth second countable vacuum spacetime covered by the two open images. Its copy of $S$ is Cauchy. The future, base and past sides agree on the overlap, and a future causal path can cross the base only in the increasing direction. From any point on a future side, a backward path cannot leave its original piece before the base. To switch pieces it must enter the common open set, after which saturation in the second piece keeps it in the common set down to the base. This also excludes a first exit to a point of the second piece outside the overlap, since its neighborhood in that piece would already contain preceding common points. A past-inextendible path there must therefore hit the base by the Cauchy property in the original piece. The past-side argument is symmetric. The glued development extends $M$ with the same Cauchy surface, so maximality makes this extension trivial. This proves the lemma.

Work in the rescaled chart units of §1 for both clocks. The original lapse satisfies $0<n\le1$. Every future timelike path from the restart surface continued far enough must meet each regular original level $\tau$ before leaving the original strip up to $\tau$. Indeed for any proper compact strip the metric in global normal labels is uniformly comparable to its initial one by smoothness and AF, with constants allowed to depend on that strip. The spatial speeds are bounded, so a path with time bounded by $\tau$ has a limit in that strip at a first proposed exit. The strip is understood as embedded with a small further margin at its two regular slices.

In the cylinder, each auxiliary vertical line therefore reaches the original level $\tau$ by $s=2\tau$ if $2\tau<s_0$. While inside the original strip,
$$
 \frac{dt}{ds}=\frac m n(-\mathbf g(U,N))\ge1/2
$$
with $N$ the original future unit normal. This gives a smooth maximal graph over $\{a>1/4\}$ of height $0\le s=s_\tau(y)\le2\tau$. The small graph here means small **height** only. Every point on the original slice whose original normal label starts in a smaller initial core where $a=1$ is on this graph, with $a$ still at least $9/10$ there. Indeed follow that normal line until $\tau$. We must handle a nonvertical path, on which the vertical inequality could fail. At any point still in the original strip with $t\le\tau$, the entire past vertical segment from it to the initial slice lies in that strip by the Cauchy property of the original strip with its restart surface (or by bounded original label speeds on the proper interval). The vertical inequality forces $s\le2\tau$. The speed bound on $f$ and the estimates in §2, with smaller fixed errors if needed, exclude a first side exit or a drop below $a=9/10$ for sufficiently small $\tau$. Compact containment handles all first-exit limits. None of these bounds uses $n^{-1}$ as an input.
## 5. Slope of the actual maximal slices

The next constants **may** depend on all smooth norms on a fixed compact subcylinder. The upper limit on $\tau$ must stay numerical. Let $A$ be the second form of a graph from §4 and $V=-\mathbf g(U,N)\ge1$. Use $\nabla^\Sigma,\Delta_\Sigma$ on the graph. Then
$$
 \Delta_\Sigma V\ge V|A|^2-C V^2|A|-C V^3,\qquad
 |\nabla^\Sigma V|\le \sqrt{2/3}\,|A|V+C V^2 . \tag{4}
$$
Indeed the spacetime covariant Laplacian of $N$ along the graph is $|A|^2N$ by Codazzi, vacuum and maximality. The trace of the second derivative of $U$ along it is the tangential contraction of the ambient second covariant derivative, since the mean curvature is zero. In the positive metric of $U$, the normal $N$ and each orthonormal graph tangent have norm at most $C V$, proving the error estimates by the product rule. The derivative falling on $N$ in the gradient formula is $A$ applied to the projection of $U$, of spatial length $\sqrt{V^2-1}$. A symmetric trace-free three-by-three matrix has operator norm at most $\sqrt{2/3}$ times its Hilbert–Schmidt norm. This strict gain gives, by Young's inequality,
$$
 \Delta_\Sigma\log V\ \ge\ c|\nabla^\Sigma\log V|^2-C V^2 \tag{5}
$$
with numerical $c>0$.

Set $F=s+\beta(f_s-1/2)$ for a **fixed numerical** $\beta>0$ sufficiently small given the uniform bounds of §§2–3. Then $dF$ is uniformly timelike, because its normal component is $(1+\beta\dot f_s)/m$ and the spatial component has norm at most $\beta C_d'$. Its normal component is positive. On graphs of height at most $2\tau$, if $2\tau<\beta/10$, $F$ is negative near $a=1/4$ and bounded below by a numerical positive constant on $a\ge4/5$. On the region $F>0$ we have
$$
 |\Delta_\Sigma F|\le C V^2,\qquad
 |\nabla^\Sigma F|\ge c' V\quad\text{for }V\text{ sufficiently large}.
$$
The first bound is again ambient Hessian contraction. For the second, $dF(N)\ge c'' V$ by the uniform margin between the normal and spatial components of $dF$, and $|\nabla^\Sigma F|^2=dF(N)^2+\mathbf g^{-1}(dF,dF)$.

At an interior positive maximum of $F_+^p V$ we therefore have, if $V$ is large,
$$
 0\ge (c p^2-p)\frac{|\nabla^\Sigma F|^2}{F^2}
     -C V^2-Cp\frac{V^2}{F}.
$$
Choose $p$ large depending on the smooth cylinder but independent of $\tau$. Since $F$ is bounded above, this is impossible. Hence $V$ is bounded on $a\ge4/5$, uniformly for all the graphs under consideration. The choice of $p$ has no effect on the numerical time of validity. Notice that a large auxiliary connection is harmless here, while a cutoff with arbitrarily large *first* derivatives would affect that time.

The graphs have a uniform spacelike margin there. To spell out the regularity step, in fixed smooth coordinates they are stationary for the graph area integrand
$$
 L(y,z,p)=\sqrt{\det h_z(y)}\sqrt{1-m(z,y)^2 h_z^{ij}(y)p_i p_j}.
$$
The negative Hessian $-L_{pp}$ is bounded and uniformly positive on the attained gradients. Differentiate $\partial_i L_{p_i}=L_z$ in each coordinate. Each first derivative of the height satisfies a linear divergence form equation with uniformly elliptic principal matrix, bounded drift, bounded divergence source and bounded scalar source. These bounds follow by putting $L_{p_i y_j}+L_{p_i z}\partial_j s_\tau$ inside the divergence and $L_{z p_i}\partial_i\partial_j s_\tau$ in the drift. Interior De Giorgi–Nash estimates give uniform Hölder gradients. Interior Schauder in the original nondivergence equation then gives uniform second derivatives and bootstraps on smaller cores. Thus $|k|$ and the smooth graphical geometry needed for local elliptic lapse estimates are uniformly bounded near $a\ge9/10$.

## 6. Cover and continuation

We take the time bound in §§4–5 small enough, decreasing it once by a fixed factor, and return to restart units, so that it is $c(b)>0$. For the compact part of the restart slice use finitely many smaller initial cores, with no bound needed on their number. On the AF end there is also a direct uniform supply of smooth cylinders. At sufficiently distant centers the fixed unit coordinate balls have uniformly small ordinary $H^5\times H^4$ perturbations of Euclidean data, by proper-strip decay at restart. Use the classical local wave-coordinate vacuum evolution on smaller balls for a fixed numerical time. Explicitly take initial spacetime lapse one and shift zero, choose their first time derivatives by the wave gauge, and smoothly cut off the coordinate data for the reduced wave system outside a smaller ball. The standard $H^5\times H^4$ local existence estimate and Sobolev give uniform spacetime $C^3$ control, and metric closeness, on a fixed short cylinder. Propagation of the constraints and gauge in the domain of the unaltered data gives vacuum there. The cylinder lies there by the uniform coordinate speed bound. Use the timelike coordinate lines in §4 (their proper speed is bounded below), the normalized unit tangent to these lines for $U$ in (4), and an ordinary coordinate cutoff in $F$. The graph area equation has the same strict concavity on bounded spacelike slopes, also with a shift. In fact it has integrand $\sqrt{|\det\mathbf g|}\sqrt{-\mathbf g^{-1}(ds-p_i\,dy^i,ds-p_i\,dy^i)}$ and the restriction of $\mathbf g^{-1}$ to spatial covectors is positive definite since the coordinate lines are timelike. This gives uniform graphical estimates across the whole end. The radius where this alternative becomes available may be arbitrarily large.

Suppose $t_*<c(b)$ in restart units. It follows that $\sup |k|$ on the remaining strip is finite. In the uniform local graph charts the positive solution of $\Delta n=|k|^2n$ has $\sup|D\log n|$ bounded as well, by interior Harnack followed by the local gradient estimate after division by the central value. The charts are available about every point, with uniform smaller margins, by finite covering in the compact part and the preceding far-end estimates.

For completeness, recover the global lower lapse bound. The Bel–Robinson energy inequality now bounds $\mathcal E$ on the strip, and the maximal estimate gives a uniform $L^2$ bound on spatial Ricci. In the identities
$$
 \partial_t |k|^2=-2k:D^2n+2n\,\mathrm{Ric}:k,\qquad
 \partial_t d\mu_g=0
$$
the Hessian term integrates to zero by the momentum constraint and proper-strip decay. Thus $d\|k\|_2/dt\le\|\mathrm{Ric}\|_2$ (or regularize the norm at zero), giving bounded $\|k\|_2$. Also $\Delta\log n=|k|^2-|D\log n|^2$ gives $\|D\log n\|_2^2\le\|k\|_2^2$ since the outer flux is the same as for $n$, namely $\int n|k|^2\ge0$, by AF decay. Uniform metric comparison to the restart slice now follows by integrating $\partial_t g=-2nk$. This supplies a uniform homogeneous Sobolev inequality on the **original** slices with a possibly data-dependent constant. Apply it to $\log n$ tending to zero, using truncation, then use the already bounded gradient and volume lower bounds on unit balls to bound $|\log n|$ everywhere.

Splice these finite bounds to the proper-strip bounds before restart. Apply Parlongue Theorem 1.1.4 from the **original initial slice**. The weighted initial conditions are required only there. This contradicts breakdown and proves the lemma.

## Scope of the repair

A narrow neck or a very long region of poor global isoperimetry could make the initial original lapse extremely small. Neither affects the numerical time barrier in §4. Quantitative dependence on low norms is used only to construct the auxiliary cylinders, give them definite causal depth and choose a timelike differential for the graph cutoff. Uniformity in the higher norms within a given finite cover suffices after that point. The curvature estimates and lapse in the two developments are never identified on different maximal leaves.
