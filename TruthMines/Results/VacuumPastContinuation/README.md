# Past sets and dimensionless breakdown in vacuum

How much metric variation must a terminal past accumulate? [Christodoulou, *On the global initial value problem and the issue of singularities*, p. A27](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=6) asks for an analogue of the Beale–Kato–Majda breakdown test in general relativity. He asks whether an indecomposable past with relatively compact trace “for which the associated dimensionless invariant integral is convergent, cannot be terminal.” He leaves the integrand open. We give a test for the case of a marked spacelike Cauchy surface diffeomorphic to $\mathbb R^3$.

## The Lean theorem

[Statement](Statement.lean) and [proof](Solution.lean) of `pastContinuation`. Let $(M,g,S)$ be a smooth maximal globally hyperbolic vacuum development in $3+1$ dimensions in the [oriented atlas model](../VacuumCumulativeContinuation/Statement/History.lean). Let $c$ be any global compatible chart onto $(-\infty,0)\times\mathbb R^3$ in which $t$ increases to the future, $S=\{t=-1\}$ and

$$
g=-n^2dt^2+h,\qquad n>0,\qquad h>0.
$$

Only $S$ is required to be Cauchy. No equation is imposed on the time function. Let $D\subset M$ contain the causal predecessors of each of its points. Assume $\overline{D\cap S}$ compact. Put $D_s=\{x:c^{-1}(-s,x)\in D\}$, $G=n^2dt^2+h$, and use the flat derivative $\partial^c$ in this chart. Define

$$
I(c,D)=\int_{(0,1]}\sup_{x\in D_s,\ w,v\ne0}
\frac{n\,|(\partial^c_w g)(v,v)|}{|w|_G\,|v|_G^2}(-s,x)\,ds,
\qquad V(S,D)=\inf_e I(e,D),
$$

where $e$ runs through **all** such charts. Both slots can be taken Euclidean unit by homogeneity, as in Lean. The supremum on an empty section is zero.

**Finite variation in just one such chart forces compact future closure.** More precisely the following four conditions are equivalent.

1. $I(c,D)<\infty$.
2. $V(S,D)<\infty$.
3. $D\cap J^+(S)$ has compact closure **in the given development**.
4. Every map $\gamma:[0,\infty)\to D\cap J^+(S)$ with $\gamma(a)$ joined to $\gamma(b)$ by a future causal segment for all $a<b$ converges in $M$ at $+\infty$.

The chain condition requires no continuity of the map. The causal segments use locally Lipschitz curves with nonzero future causal velocity almost everywhere. The proof uses no regularity of $D$, no surviving open family of labels, no given cone, no curvature bound and no smallness hypothesis.

## Relation to the external question

The following interpretations use classical results and arguments outside the Lean statement.

* [Bernal–Sánchez, Theorem 1.2](https://arxiv.org/pdf/gr-qc/0512095#page=3) gives a Cauchy temporal function $T$ with $S=T^{-1}(0)$. The normalized gradient flow with $dT/d\lambda=1$ crosses every level because the levels are Cauchy. This gives the orthogonal product (their §2, equation (1)). A choice of oriented spatial labels on $S$ and $t=-\exp(-T)$ supply an admissible chart. The Lean proof takes a chart as input.
* In the [Geroch–Kronheimer–Penrose characterization](https://doi.org/10.1098/rspa.1972.0062) (also [Landsman, footnote 35](https://arxiv.org/pdf/2101.02687#page=10)), a terminal indecomposable past is $I^-(\gamma)$ for a future-endless timelike curve. Push-up gives causal past saturation. Every point on $\gamma$ precedes a later one chronologically, and a tail lies to the future of $S$ by the Cauchy property. Reparametrize that tail on $[0,\infty)$. If the test is finite then condition 4 would give a future endpoint, a contradiction. For a past in the future development one can take $I^-(\gamma)$ in the full development, which gives the same trace and the same part after $S$.
* The derivative tests **all** first derivatives, including $\partial_x h$ and $\partial_t n$. The value in a chosen chart depends on the chart. The theorem gives the same finiteness answer in every chart. The infimum is a number attached to the marked geometry and the set. A marking-, time- and orientation-preserving isometry carries the chart family bijectively to the other one and preserves the coordinate metrics there. Under $g\mapsto\lambda^2g$ for constant $\lambda>0$ the family is unchanged and numerator and denominator both scale by $\lambda^3$. The infimum is over whole integrals. This gives an invariant test of convergence. It does not give a pointwise scalar curvature integrand. If the infimum is finite then some $I(e,D)$ is strictly below infinity. This double infimum argument in [Solution](Solution.lean) needs no minimizer.

[Christodoulou's conjecture, p. A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=13) asks for trapped surfaces in the domain of dependence of **every** open neighborhood of the initial trace closure of a terminal past, for generic asymptotically flat data. The theorem forces divergence on any such past. Showing that this leads to trapping after perturbation remains open, as does [generic weak cosmic censorship, Shlapentokh-Rothman, Conjecture 5](https://doi.org/10.5802/crmeca.284).

## Comparison

The essential implication is $1\Rightarrow3$. [One surviving label](Center.lean) suffices to construct the entire [outflow window](EdgeWindow.lean), even if the tested set has no interior margin about the required cone. The converse, infimum and chain forms explain how to apply this implication.

* The full first derivative already occurs in [Wang, (1.10), p. 3](https://arxiv.org/pdf/1004.2938#page=3) in **wave coordinates**. Energy continuation for the reduced system there uses $\Box_g c^\alpha=0$ and spatial supremum control for that system. Our chart need not solve any of these equations. Applying (1.10) in another chart would require control of its extent and of the **second** derivatives of the transition map, and a localization to $D$. For instance an arbitrary smooth spatial relabelling in Minkowski space preserves zero shift and can have arbitrarily large second derivatives with bounded first derivative and inverse. Our spatial straightening only needs first derivative bounds. It uses the upper-time cancellation in [TimeSymbols](TimeSymbols.lean).
* For a unit spatial vector $Y$, the temporal derivative with test $Y$ measures $2n|k(Y,Y)|$, and the derivative along $Y$ with temporal test measures $2n|Y\log n|$. These are **lapse-weighted**. The lower lapse bound needed to compare to unweighted norms comes from [vertical integration](Logarithm.lean) and [Distortion](Distortion.lean). Our test also sees $2|\partial_t\log n|$ and spatial derivatives of $h$. For example, compress inertial Minkowski time $T$ by $t=-e^{-T}$. Normal deformation vanishes while the time test is $2/(-t)$. This illustrates the cost of the chosen clock, without providing a terminal past of compact trace in Minkowski space.
* [Klainerman–Rodnianski](https://arxiv.org/abs/0801.1709) and [Wang, Theorem 1.1](https://arxiv.org/abs/1004.2938) give global CMC continuation criteria. [Parlongue, Theorem 1.1.4](https://arxiv.org/abs/1004.4309) treats a global asymptotically flat maximal foliation. [Parlongue, Theorem 3.5.1](https://arxiv.org/pdf/1107.0473#page=16) uses local harmonic time, a Lipschitz domain and a nonempty open set of labels surviving under the time flow. The gauge, domain and conclusion differ. In particular this theorem allows collapse onto a single label and makes no assertion about extending a specified foliation.
* The [bounded curvature lifespan theorem of Klainerman–Rodnianski–Szeftel](https://arxiv.org/abs/1204.1767) and [Czimek's localized theorem](https://arxiv.org/abs/1807.08306) use maximal initial data. A past set need not supply a maximal restart slice with the required bounds and reach.
* The repository's [shrinking cone](../../VacuumShrinkingEndContinuation/README.md), [cumulative deformation](../VacuumCumulativeContinuation/README.md), [critical curvature](../VacuumCurvatureContinuation/README.md) and [harmonic time](../VacuumHarmonicContinuation/README.md) theorems take **controlled outflow charts** as input. Here the only controlled points are points of $D$. Widening a cone for outflow may leave $D$, and narrowing it to stay inside can admit inflow. The main geometric step is to derive a suitable chart without assuming any regularity of the edge or any quantitative room outside the past.

## Proof map

1. [Trace](Trace.lean), [Center](Center.lean), [FuturePart](FuturePart.lean). The future portion is exactly the part with $0<s\le1$. Vertical timelike paths give $D_a\subset D_b$ for $0<a<b$. Short straight paths in regular strips give $\overline{D_a}\subset D_b$. Failure of compact future closure therefore gives a common spatial label by nested compactness inside $\overline{D_1}$. Center coordinates there.

2. [Supremum](Supremum.lean), [Delay](Delay.lean), [LocalMajorant](LocalMajorant.lean), [DelayIntegral](DelayIntegral.lean). Lean uses the nonnegative lower integral. Write $f$ for the slice supremum. It is finite on each regular strip by compactness of initial labels and unit spheres. For $s\le r$ sufficiently close on that strip, $f(s)\le f(r)+1$ by persistence of each test and uniform continuity. A smooth delay $u(s)>s$ with $u'\ge1$ stays within the required stripwise tolerances near zero. A partition of unity gives a continuous majorant $A$ with $A(s)\le f(u(s))+2$ near zero. Change of variables gives integrability. No measurable selection is required. In fact $f$ is Borel by a separate elementary argument. At each point below $1$ in a strict superlevel set a single test witnesses the same inequality on a right interval. Such a set differs from its interior by at most the left endpoints of the open components and possibly $1$.

3. [Logarithm](Logarithm.lean), [Distortion](Distortion.lean), [Buffer](Buffer.lean), [FlightStage](FlightStage.lean). Testing the time slot cancels the lapse. The pure temporal and pure spatial tests give $|\partial_s\log G(v,v)|\le A(s)$ at every retained label for all constant $v\ne0$. Initial compactness gives uniform two-sided comparison. Carry slightly relaxed bounds into a collar whose width may tend to zero arbitrarily fast. In the resulting optical problem $F=h(v,v)/n^2\le1$ is the speed test. Speeds lie in the ball of radius $K$ and include the ball of radius $1/K$. The spatial Lipschitz cost $B(s)$ of $F$ for $|v|\le K$ is integrable, so on a late interval $32K^3\int B\le1$.

4. [Adjust](Adjust.lean), [Shrink](Shrink.lean), [Star](Star.lean), [RadialTime](RadialTime.lean). Consider positions reachable backwards from the center at cutoff $a>0$ to time $b>a$. For a path of velocity $v$ ending at $x$, put $L=b-a$. To reach $(1-d)x+dLe$ with $4K|e|\le1$, use

$$
(1-d-4dKLB(s))v(s)+d\left(e+4K\int_a^b B(r)v(r)\,dr\right).
$$

The correction inside the parentheses has size at most $1/(8K)$ in addition to $e$. The path stays within $2dKL$ of the original. The damping pays the optical cost of this displacement. At fixed cutoff one small step size works for all paths. Iterating gives the whole segment. Truncating a path and using the ball of allowed $e$ gives the radial estimate for the [limiting arrival time](Arrival.lean) $f_*$ near the center,

$$
f_*((1-d)x)\le(1-d/(16K^2)) f_*(x).
$$

5. [Regularize](Regularize.lean), [Radius](Radius.lean), [RadialSlope](RadialSlope.lean), [Spacelike](Spacelike.lean). The arrival time is Lipschitz. Local straight motions give its optical inequality without a minimizing ray. Smooth it with radius $w(|x|/(2K))^2$ and replace the smoothed value $z$ by $z-w(z)$. The smooth positive $w$ is small enough to stay inside the collar, while $w'$ absorbs the variation of the radius and the error in the speed test. The wall is strictly outflowing and radially transverse.

6. [Factor](Factor.lean), [SpatialChange](SpatialChange.lean), [ConeCover](ConeCover.lean), [EdgeWindow](EdgeWindow.lean). Straighten the graph by a radial map that is linear near the axis and preserves time. The Jacobian and inverse are bounded. The [time connection transformation](TimeSymbols.lean) loses its Hessian term because the time row is constant. Thus the [normal deformation](EdgeDeformation.lean) is bounded by a fixed multiple of $A+1$. This gives the [budget](PastBudget.lean) in the cumulative theorem. It yields a spacetime point approached as $t\uparrow0$, [impossible](Exclusion.lean) in the global splitting.

7. [CompactVariation](CompactVariation.lean), [ChainLimit](ChainLimit.lean), [Escape](Escape.lean). Compact future closure bounds the slice cost by a constant. A speed bound on causal segments gives monotonicity of $t$ and $Kt+x_i$ along a chain, hence convergence by compactness. Conversely, the common vertical label from step 1 gives a chain with no limit. A finite infimum gives at least one finite chart cost, completing the equivalence.

## A geometric lower bound by argument

The infimum also bounds an observable. Take two smooth future causal arcs in the tested portion, starting on $S$ and ending at the same event. Transport the initial future unit normals along the two arcs by parallel transport. Let $\eta$ be the relative rapidity of the results, i.e. the hyperbolic distance on the future unit timelike hyperboloid. Then

$$
\eta/2\le V(S,D).
$$

Indeed parametrize each arc by any admissible chart time. With $N$ its slice normal, the velocity has the form $nN+Y$ with $|Y|_h\le n$. Hence $|\nabla_{nN+Y}N|_h\le n(|\nabla_h\log n|_h+\|k\|_{\rm op})$, bounded by the slice supremum by the two tests above. In a parallel frame this is the hyperbolic speed of $N$. Each transported initial normal is within $I(c,D)$ of the common final normal. Use the triangle inequality and take the infimum. This estimate and the following singular model calculation are external checks, separate from the Lean equivalence.

## Checks on nonflat models

The private theorem `realized` in [Solution](Solution.lean) checks all hypotheses simultaneously on a maximal Kasner development with a nonzero Riemann component everywhere. Use [compressed log time](KasnerChart.lean) $t=-\exp(-T)$, [zero shift](KasnerSplitting.lean) and the [causal predecessors](PointPast.lean) of the axial event at $t=-1/4$. The set contains the axial points at $t=-1$ and $t=-1/2$.

For a singular check by hand, reverse the usual Kasner time direction. Write $\tau=s^a$, $a>0$, with future toward $\tau=0$, and take

$$
g=-d\tau^2+\sum_i\tau^{2p_i}dx_i^2,\qquad p=(-1,2,2)/3 .
$$

In the chronological past of the terminal vertical line through the spatial origin, the axis bounds $|x_i|\le \tau^{1-p_i}/(1-p_i)$ follow by integrating the causal speed. Thus the initial trace has compact closure and no open set of labels survives. The supremum is $\max(2|a-1|,4a/3)/s$. Indeed the outer direction is temporal and the inner quotient times $s$ is the absolute value of a convex combination of $2-2a$ and $2ap_i$, with all vertices attainable. The coefficient varies and has minimum $4/5$ among these clocks. Each integral diverges. The same calculation on the ordinary past of an axial point at $\tau_0\in(0,1)$ gives a finite cost $\max(2|a-1|,4a/3)\log(1/\tau_0)/a$, explicitly exhibiting dependence on the clock.

In this last finite example the lower bound is nonzero. For $\tau_0<r<1$, take opposite axial null rays ending at $(r,0)$ along a direction with $p_i=2/3$. Both start on $S$ inside the chronological past of $(\tau_0,0)$. For $N=-\partial_\tau$, $E_i=\tau^{-p_i}\partial_i$, the frame derivatives along $N\pm E_i$ are $\nabla_{N\pm E_i}N=\mp(p_i/\tau)E_i$ and $\nabla_{N\pm E_i}E_i=\mp(p_i/\tau)N$. The two transported normals therefore have rapidity separation $2|p_i|\log(1/r)$. Let $r\downarrow\tau_0$ to obtain $V(S,D)\ge(2/3)\log(1/\tau_0)$.
