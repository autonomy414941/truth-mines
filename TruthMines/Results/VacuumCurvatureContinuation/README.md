# Vacuum continuation from curvature concentration at all spatial scales

[The theorem](Solution.lean) rules out a singular tip in a smooth four-dimensional vacuum maximal globally hyperbolic development under a scale-invariant integral bound on curvature. The spatial domain shrinks to zero volume. The hypotheses allow the slice normal to have arbitrarily large deformation near the tip. The conclusion puts the tip **inside the given development**.

## Statement

See [Statement](Statement.lean), [Scales](Statement/Scales.lean) and the imported [spacetime](../VacuumCumulativeContinuation/Statement/History.lean) and [window](../VacuumCumulativeContinuation/Statement/Window.lean) definitions.

Let $\tau=-t$ and take a compatible chart on $-R\le t<0$, $|x|\le\tau$. The smooth vacuum spacetime is maximal among oriented isometric open embeddings preserving the Cauchy property of the marked hypersurface. Fix $\Lambda\ge2$.

* The base with some extra radius is acausal in the spacetime and on or to the causal future of the Cauchy surface. The spatial metric relative to Euclidean space and the lapse lie between $\Lambda^{-1}$ and $\Lambda$. The shift has norm at most $\Lambda$. The normal $N$ is future directed.
* The central coordinate line is causal. On the side assume $d(t+|x|)(v)\ge\Lambda^{-1}dt(v)$ for all future causal vectors $v$. This strengthens the weak outflow inequality in the imported window. Only the radial component is tested.
* A smooth orthonormal frame $E$ is parallel along the coordinate time lines and $1\le-g(E_0,N)\le\Lambda$. This is a bound on the accumulated boost under transport. The transport equation uses first derivatives of the metric. The frame has no prescribed spatial derivative bound, and the off-axis time lines need not be causal.

Measure the fully covariant Riemann tensor using $g^{-1}+2E_0\otimes E_0$ on covectors. Denote its length by $K$. Bounded boost also makes the observer norms of $E_0$ and $N$ uniformly equivalent.

Write $B$ for the closed Euclidean unit ball in three dimensions and $\chi(u)=\max(0,\min(1,2-u))$. Use ordinary coordinate measure. For a profile $f$ on $B$ define

$$
P_r(f)=\sup_{z\in B} r^{-3/2}
 \left(\int_B \chi(|x-z|/r)^2 |f(x)|^2\,dx\right)^{1/2},
\qquad D(f)=\int_0^2 P_r(f)\,dr.
$$

The center may vary with the scale. The curvature assumption is

$$
\sup_{0<a\le R}\int_{-R}^{-a}\theta(t)\,dt<\infty,
\qquad \theta(t)=\tau D(K(t,\tau\,\cdot)).
$$

Equivalently, integrate local square means on the physical slice over radii up to $2\tau$, then in time. Changing all lengths by a common factor leaves this integral invariant. [PeakControl](PeakControl.lean), [ScaleIntegral](ScaleIntegral.lean) and [ScaleContinuity](ScaleContinuity.lean) prove the boundedness and measurability down to zero radius and continuity in the profile needed to justify the integrals. The value at radius zero has no effect.

**Conclusion.** There exists one spacetime point $p$ such that every neighborhood of $p$ contains the image of every sufficiently late closed ball. There is no assertion that the given coordinates extend. The joint premises are checked in Lean on a nonflat maximal Kasner development by the private witness in [Solution](Solution.lean).

## Scope of the integral test

The following comparisons explain the size of the input class. The public Lean theorem uses $D$ itself. The fourth moment estimate also occurs in the proof in [FourthScale](FourthScale.lean).

* For $3<p\le\infty$, Hölder on the support gives $P_r(f)\le C_p r^{-3/p}\|f\|_p$. Thus each critical condition $\int \tau^{1-3/p}\|K(t)\|_{L^p(B_\tau)}\,dt<\infty$ suffices.
* For an indicator of a set of measure $m$, $P_r\le C\min(1,m^{1/2}r^{-3/2})$. Integrating first in radius gives $C'm^{1/3}$. Apply Minkowski to the layer decomposition of $|f|$ to get $D(f)\le C'\int_0^\infty |\{|f|>s\}|^{1/3}ds$. Hence the endpoint $L^1_t L^{3,1}_x$ suffices. The physical radius factor cancels.
* An $L^3$ bound alone gives no such embedding. For $f(x)=1/(|x|(2-\log |x|))$, the cube is integrable while the centered means give a divergent integral in radius. Smooth truncations have unbounded ratios. This tests the embedding only.
* Even on smooth profiles there is a gap from the fourth moment. A bump of height one, radius $e\le1$ and fixed inner plateau has $D\asymp e$ and fourth norm comparable to $e^{3/4}$. Take $e=\tau$ and height $\tau^{-2-7/8}$ in scaled variables near zero. The two time integrands behave as $\tau^{-7/8}$ and $\tau^{-9/8}$. This is a scalar test of the hypotheses.

## Comparison with vacuum regularity and breakdown results

The external question is whether integrated curvature can suffice for local spacetime continuation. In particular [Anderson](https://arxiv.org/abs/gr-qc/0209073), in the closing open problems concerning Theorem 1.2, asks about replacing a pointwise observer-curvature bound by suitable $L^p$ bounds for $p>n/2$. Here the domain degenerates, the observer satisfies a transport condition, and the theorem uses a mixed norm with one time integral. It leaves Anderson's fixed-cylinder question in its stated generality open.

| Source | Input and region | Conclusion |
| --- | --- | --- |
| [Wang, Theorem 1.1 and (1.11)](https://arxiv.org/abs/1004.2938), after [Klainerman–Rodnianski](https://arxiv.org/abs/0801.1709) | Finite time integral of the slice suprema of $k$ and $\nabla\log n$ on global CMC slices | Extends the spacetime and CMC foliation |
| [Parlongue, Theorem 3.5.1 and ensuing remarks](https://arxiv.org/abs/1107.0473) | Harmonic time, initial curvature energy, integrable normal deformation, a surviving open set of flow labels. The remark substitutes uniformly bounded Riemann curvature for the deformation hypothesis | Local extension with the harmonic time function |
| [Anderson, Definition 1.1 and Theorem 1.2](https://arxiv.org/abs/gr-qc/0209073) | Pointwise curvature relative to a time normal, size conditions on a compactly contained cylinder, spatial volume lower bound | Interior coordinate regularity including second derivative estimates |
| [Chen–LeFloch, Theorem 1.1](https://arxiv.org/abs/0812.5053) | Pointwise curvature and injectivity-radius control for an observer at one common scale | Quantitative CMC–harmonic coordinates |
| [B.-L. Chen, Theorem 1.1](https://arxiv.org/abs/2510.09946) | Compact closure of a ball in a reflected metric, pointwise Ricci and normalized Lie derivative bounds for a timelike field | Interior harmonic immersion and first derivative estimates |
| [Rácz, Theorem 4.2](https://arxiv.org/abs/0803.0648) and [Theorem 3](https://arxiv.org/abs/2301.00572) | Synchronized geodesic families. The first theorem controls curvature derivatives and line integrals. The second assumes bounded tidal and frame-drag components and uniform transverse derivative integrals | Metric extensions under the respective geometric hypotheses |
| [Klainerman–Rodnianski–Szeftel, Theorem 2.2](https://arxiv.org/abs/1204.1767) | Asymptotically flat maximal foliation, initial $L^2$ bounds on spatial Ricci and $\nabla k$, positive volume radius | Quantitative lifespan from initial data |
| This theorem | Integrated local square means of curvature, bounded ADM geometry and transported boost with a causal center and a radial wall gap. No surviving open set of labels or fixed-scale volume or injectivity-radius assumption | All covariant curvature derivatives bounded on the cone, then convergence to a point inside the maximal development |

The global CMCSH criteria proposed by Vazquez–Mondal also concern normal deformation. Compare [v2, (3)](https://arxiv.org/abs/2209.00090v2) with an integral in time and [v7, (3.1)](https://arxiv.org/abs/2209.00090v7) with a supremum. The journal article has a [retraction notice](https://doi.org/10.1063/5.0324738). No step here relies on that work.

[Burtscher–Grant–LeFloch, Theorem 2.4 and §4.2](https://arxiv.org/abs/1105.0168) obtain one-sided control of the uncommuted Bel–Robinson energy and conjecture continuation. A useful paper comparison is
$$
 \theta(t)\le C\|K(t)\|_{L^2(B_\tau)}^{2/3}\|K(t)\|_{L^\infty(B_\tau)}^{1/3}.
$$
Indeed split the physical radius integral where the bounds $C\|K\|_\infty$ and $r^{-3/2}\|K\|_2$ meet. Thus on these windows a uniform spatial curvature energy bound allows any growth $\|K(t)\|_\infty=O(\tau^{-p})$ with $p<3$, including type I with arbitrary constant. This implication uses an additional growth condition. The one-sided conjecture remains open.

The application to [weak cosmic censorship, Shlapentokh-Rothman, Conjecture 5](https://doi.org/10.5802/crmeca.284) is limited. The criterion excludes a class of singular endpoints. Producing appropriate windows for generic asymptotically flat vacuum data and proving future null infinity complete are separate problems.

## Proof guide

**Averaging the observer.** In the frame $E$ write $A=E^{-1}\nabla E$ and $F=dA+A\wedge A$. We have $A_0=0$ and $\partial_t A_i=F_{0i}$. The frame and ADM comparisons bound the coordinate components of $F$ by $C K$. With the stronger condition $\int\tau\sup K\,dt<\infty$, vertical integration alone would give $\int\sup|A|\,dt<\infty$, so $E_0$ would be usable directly. The missing sup bound is the reason to change observer.

Put $a_t(x)=|A(t,\tau x)|$ and $G_u(x)=C K(u,(-u)x)$. For $b\le t$, use duality in $L^2$ after inserting the cutoff. The homothety between the balls sends $z,r$ to $\tau z/(-u),\tau r/(-u)$, with the Jacobian canceled by the mean normalization. [Column](Column.lean) gives

$$
 P_r(a_t)\le C_b+\int_b^t P_{r\tau/(-u)}(G_u)\,du .
$$

Integrate in $r$ away from zero, substitute $v=r\tau/(-u)$, then take the lower limit to zero. This gives $\tau D(a_t)\le 2\tau C_b+C\int_b^t\theta(u)du$, which tends to zero by choosing $b$ late and then $t$ later. Separately use $r=1$ and integrate in $t$. Extend the integrand to a compact time rectangle by multiplying by $\chi(\tau/(-u))$, which is one for $u\le t$. Changing variables in $t$ proves $\int\|a_t\|_2dt<\infty$. See [ScaleTransfer](ScaleTransfer.lean), [RadialGate](RadialGate.lean) and [BulkTransfer](BulkTransfer.lean).

For a one-form $Q$ let $H(Q)$ average the segment integral from $(t,\tau u)$ to $(t,\tau x)$ over $u$ in the unit ball. Norms on the right below use scaled profiles of the original components. Differentiation, including the moving endpoint, gives

$$
 \|H(Q)\|_\infty\le C\tau D(|Q|),\qquad
 \|dH(Q)-Q\|_\infty\le C(\|Q\|_2+\tau D(|dQ|)).
$$

The image $(1-s)x+sB$ of the unit sampling ball has radius $s$, so each average costs $C P_s$. Only the endpoint term requires the whole-ball norm. Iterate $w_0=e_0$, $w_{m+1}=e_0-H(Aw_m)$ on a compact late strip. The identity $d(Aw)=Fw-A\wedge(dw+Aw)$ controls the derivative defect. Small $\tau D(a_t)$ gives contraction. The remaining error $\sup|A|\sup|w_{m+1}-w_m|$ can be made small on each compact strip. [Correction](Correction.lean) permits different finite iteration counts on different strips. Normalizing $Ew_m$ gives an observer with a **common** integrable bound $C(1+\|a_t\|_2+\theta(t))$ on its covariant derivative.

**The first commutator.** Let $S_sg(x)=\int_B g((1-s)x+su)\,du$ and $Jg=\int_0^1 S_sg\,ds$. By Cauchy and change of variables,
$$
 s^3(S_sg(x))^2\le C\int_B\chi(|x-y|/(2s))^2 g(y)^2dy.
$$
Multiply by $f(x)^2$, integrate and exchange $x,y$. Symmetry bounds the inner integral by $(2s)^3P_{2s}(f)^2$. Integrating in $s$ by duality gives $\|fJg\|_2\le C D(f)\|g\|_2$. Consequently if $k$ is nonnegative and its differences are controlled by integrals of $g\ge0$ along the segments, averaging and $\|f\|_2\le 3D(f)$ yield

$$
 \|fk\|_2\le C D(f)(\|k\|_2+\|g\|_2).
$$

See [MaskExchange](MaskExchange.lean), [WeightedAccumulation](WeightedAccumulation.lean) and [WeightedComparison](WeightedComparison.lean). Apply this to the scaled length $k_j$ of $\nabla^j\mathrm{Rm}$ in $E$, with $g_j=C_j\tau(k_{j+1}+a_t k_j)$ from [Kato](Kato.lean). First take $f=a_t$ and absorb the connection term. Writing $w_j=\tau^{3/2}\|k_j\|_2$, [Gain](Gain.lean) obtains $\tau^{3/2}\|k_j\|_4\le C_j(w_j+\tau w_{j+1})$ and the analogous step from fourth norm to supremum. Taking $f=k_0$ in the weighted estimate controls the first commutator by $\tau^{3/2}\|k_0^2\|_2\le C D(k_0)(w_0+\tau w_1)$.

**Higher energies.** The vacuum currents with the corrected observer and favorable side flux give
$$
 w_j(t)\le C_j\left(1+\sum_{i<j}\int_{t_0}^t (-u)^{3/2}\|k_i k_{j-1-i}\|_2\,du\right).
$$
[Evolution](Evolution.lean) keeps constants independent of the terminal strip by applying the energy inequality with the same integrable majorant. In particular $w_0$ is bounded. Grönwall and the first commutator give $w_1=O(\tau^{-1})$ and $\tau^{3/2}\|k_0\|_4=O(1)$. For order $n+1$ the interior products cost $C_n\tau^{-(n+3)/2}$ by fourth norms and the end terms cost at most this plus $C_n\tau^{-1/2}w_{n+1}$. This includes the improved estimate at $n=0$. [Induction](Induction.lean) yields $w_j=O(\tau^{-j/2})$. The two spatial gains give $\sup k_j=O(\tau^{-(j+3)/2})$. Starting at order $2j+4$ and integrating down the parallel time lines gives a uniform bound at order $j$. See [Uniform](Uniform.lean). This also bounds $A$.

**The spacetime endpoint.** Set $\Omega=E^{-1}$ and $z(t)=\Omega(t,0)\partial_t$. The center hypothesis and frame bounds give $z^0\ge(2\Lambda^2)^{-1}$ and $|z^{sp}|\le z^0$. Use the increasing clock $s(t)=-\int_t^0 z^0$ and translation $c(t)=\int_t^0 z^{sp}$. Shoot spacelike geodesics from the axis with initial frame components $(0,c(t)+d y)$, with $|d|$ slightly larger than one and sign chosen for orientation.

Jacobi and mixed variation bounds give a map close in frame differential to $\mathrm{diag}(1,d,d,d)$. To keep the shots in the old cone, first truncate the clock and translation at $-a<0$. Follow every fraction of the shot backward from $-a$. Its velocity is within a small error of the future cone, and the strict radial margin prevents a first exit. Adjust the shooting parameter inside the margin to recover the full clock. See [Barrier](Barrier.lean) and [RaysInside](RaysInside.lean).

Torsion gives bounded $d\Omega$. On a short region the integral of the coframe along segments from a fixed point has differential close to $\Omega$. This yields injectivity and a spacelike chord estimate on the new slices. The original foot and outflow confine any putative joining causal curve, contradicting the chord estimate. See [OldCone](OldCone.lean), [Acausal](Acausal.lean) and [NewWindow](NewWindow.lean). Only mixed second derivatives involving a spatial direction are needed to bound deformation of the new normal. [AxisEndpoint](AxisEndpoint.lean) now applies the [first-power continuation theorem](../VacuumCumulativeContinuation/README.md) to the new chart. The old axis is among the shots since $|c(t)|\le-s(t)$. In a chart at its limit, a time covector controls the transported frame on the axis. A first-exit estimate along segments of length at most $\tau$ then gives convergence of all labels. See [AxisBound](AxisBound.lean) and [AllLabels](AllLabels.lean).

## Three checks on the hypotheses

The calculations here are paper comparisons. The Lean joint witness uses a simpler linear clock in a regular Kasner region. Neither Kasner example has asymptotically flat data.

### Separation on one nonflat chart

Write $H(t)=\sup|\nabla N|_{g+2N^\flat\otimes N^\flat}$ on the shrinking ball. The hypotheses below refer to the chart supplied to each theorem.

| Criterion | Integral near the tip | Additional geometry beyond the window |
| --- | --- | --- |
| [Weighted square](../../VacuumShrinkingEndContinuation/README.md) | Small logarithmic average of $\tau H^2$ | None |
| [Cumulative](../VacuumCumulativeContinuation/README.md) | $\int_{-R}^{-a}H\le C+\epsilon\log(R/a)$ for sufficiently small $\epsilon$ | None |
| Present result | Finite integral of $\theta$ | Transported boost, causal axis and strict radial clearance |

In the [Kasner model](../../VacuumShrinkingEndContinuation/ModelChecks.lean), let
$$
 g=-L^2 ds^2+A^2dx^2+B^2(dy^2+dz^2),
 \quad L=3e^{3s},\quad A=e^{-s},\quad B=e^{2s}.
$$
Use the Cauchy slice $s=0$. Keep the spatial coordinates and set
$$
 s=S(t,x)=1/2+at-bt^2 f(x/t^2),\qquad
 f(r)=\frac{r^2}{1+r^2},\quad a=1/100,\quad b=1/1000 .
$$
Here $-1\le t<0$, $|S_x|\le b$, and $|S_t-a|\le2b|t|$ since $|f'|,|f-rf'|\le1$. This gives a smooth chart with a margin at the foot. On the cone $0.489\le s\le1/2$. In original time the spatial speed of any causal curve is at most $3e^{4s}\le27$ in this range. Thus distinct points of the enlarged foot cannot be causally related, since $27b<1$. In chart time the speed is at most $27(a+2b)/(1-27b)<2/5$.

Writing $v=LS_x/A$, we have $|v|\le27b$. The spatial diagonal is $(A^2(1-v^2),B^2,B^2)$, lapse $LS_t/\sqrt{1-v^2}$ and shift $-L^2S_tS_x/(A^2-L^2S_x^2)$ in the first direction. The original diagonal unit frame is parallel along the time lines. Its tilt is $1/\sqrt{1-v^2}$. For example $\Lambda=10^6$ suffices. Curvature stays bounded and $\theta(t)=O(\tau)$.

On the axis $S_x=0$, $S_{xx}=-2b/t^2$. For the unit spatial tangent $e_1$, the original Christoffel symbol $\Gamma^s_{xx}=-A^2/L^2$ gives
$$
 g(\nabla_{e_1}N,e_1)=L A^{-2}(S_{xx}+\Gamma^s_{xx})
 =-2bL/(A^2 t^2)-1/L.
$$
Thus $H(t)\ge6b/t^2$. Its integral dominates $6b(1/a'-1)$ up to time $-a'$, and $\int\tau H^2dt$ also grows faster than logarithmically. Both deformation tests fail on this chart. The spacetime admits other regular charts.

### A singular window at logarithmic cost

Reverse Kasner time. Use $\tau>0$ decreasing to the future and $p=(-1,2,2)/3$ in $g=-d\tau^2+\sum_i\tau^{2p_i}dz_i^2$. The slice $\tau=1$ is Cauchy. The geodesic proof of maximality using the Kretschmann scalar in [ModelChecks](../../VacuumShrinkingEndContinuation/ModelChecks.lean) is independent of time orientation. Take $t=-\tau$ and $z_i=6\tau^{-p_i}x_i$. Then
$$
 g=-dt^2+36\sum_i(dx_i+p_i x_i\,dt/\tau)^2.
$$
The shift has length at most $2/3$, lapse is one, the center is timelike and causal speeds are at most $5/6$. The enlarged foot is on the Cauchy slice. In the frame $(-\partial_\tau,\tau^{-p_i}\partial_{z_i})$ the time-line connection is $-H_x/\tau^2$ for the pure boost generator with vector $(6p_i^2 x_i)_i$. Multiply the frame by $\exp(H_x(1/\tau-1))$ to get parallel transport from the base. Rapidity is at most $8/3$, so $\Lambda=36$ works. The Kretschmann scalar $64/(27\tau^4)$ excludes an interior limit. By the explicit components and bounded boost $K\asymp\tau^{-2}$ throughout the ball. The integral of $\theta$ diverges exactly logarithmically. This verifies the scaling and the role of the curvature hypothesis.

### Bounded coefficients alone do not give bounded transport

In Minkowski space let $L_\alpha$ be a boost in the first spatial direction. Use $\alpha(t)=\kappa\log(1/\tau)$ with $\kappa=1/4$, $c=1/2$, $\gamma'=cL_\alpha e_0$, and chart map $\gamma(t)+L_\alpha(0,x)$. The metric is $-(c+\kappa x_1/\tau)^2dt^2+|dx|^2$. It defines an injective chart on $|x|<3\tau/2$. Indeed, projecting a collision at $t_1<t_2$ to the earlier time direction gives
$$
 |x(t_2)|\ge \frac{c(t_2-t_1)}{\sinh(\kappa\log(\tau_1/\tau_2))}
 \ge (c/\kappa)\tau_2,
$$
using $\sinh(\kappa\log r)\le\kappa(r-1)$ for $r\ge1$. Take the full affine hyperplane of the foot at $t=-1$ as Cauchy surface. The lapse on the cone lies in $[1/4,3/4]$, and the radial gap is at least $1/4$. Curvature vanishes. Every time-parallel timelike vector on the axis is a constant Minkowski vector, whose boost relative to $N=L_\alpha e_0$ is unbounded. This isolates the separate transport assumption.
