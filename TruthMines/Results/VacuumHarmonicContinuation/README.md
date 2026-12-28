# One-sided local continuation in harmonic time

An integrable upper bound for the critical block of [Burtscher–Grant–LeFloch, §4.2](https://arxiv.org/abs/1105.0168) implies the **full** estimate

$$
\sup_{|x|\le \tau}|DN|_N \le C \tau^{-3/4},\qquad \tau=-t.
$$

This holds in the harmonic-time vacuum charts specified below, with **no lower bound on the mean curvature**. Here $N$ is the future unit normal, $D$ is the spacetime connection and the norm uses the positive definite metric obtained by reversing the sign in the normal direction. The estimate includes both $k$ and $\nabla\log n$. It gives a point of the original maximal development at the tip.

The [public theorem](Solution.lean) is the endpoint assertion in [Statement.lean](Statement.lean). The rate is internal to its proof, in [InnerRates](InnerRates.lean) and [WindowPassage](WindowPassage.lean). This is a local harmonic-time result on the breakdown problem. It leaves continuation of a prescribed foliation and generic weak cosmic censorship open.

## Precise hypotheses and conclusion

Take any smooth vacuum $3+1$ [maximal globally hyperbolic development](../VacuumCumulativeContinuation/Statement/History.lean), with its marked Cauchy hypersurface. Use a compatible coordinate chart, with inverse $\Phi$, through

$$
-R\le t<0,\qquad |x|\le 2\tau,\qquad R>0.
$$

Use the [window](../VacuumCumulativeContinuation/Statement/Window.lean) on $|x|\le\tau$. Its initial ball at $-R$ with some extra radius is acausal in the spacetime and on or to the causal future of the Cauchy hypersurface. The normal is future directed. The shift has norm at most $\Lambda$ and the side satisfies weak causal outflow. Parts of the window definition overlap the larger-domain bounds below. These are the same coordinates.

* $\Box_g t=0$ on an open neighborhood of the larger cone in the chart. No wave equation is imposed on the spatial coordinates.
* On the larger cone the lapse $n$ and the eigenvalues of the spatial metric relative to Euclidean space are between $\Lambda^{-1}$ and $\Lambda$, with $\Lambda\ge 2$. The coordinate velocities of future causal vectors with $dt=1$ contain the ball of radius $\Lambda^{-1}$ about zero and are contained in the closed unit ball. The shift may be nonzero. These are zeroth-order bounds with a uniform timelike margin for the coordinate time lines.
* On this same larger cone assume $\rho(n\pi)\le b(t)$ for a continuous nonnegative $b$ on $[-R,0)$ with uniformly bounded integrals on all compact prefixes. In particular we allow no cancellation between times of positive and negative slice supremum. The display in §4.2 uses the signed supremum. We control its positive part.

There is then one point $p$ **inside this development** such that for every neighborhood of $p$, the whole image of $|x|\le\tau$ lies in that neighborhood for all sufficiently small $\tau>0$. The tip was not assumed to be a chart point. No curvature norm, derivative size bound on the shift, symmetry, small initial data or open set of labels surviving to the last time is assumed.

## Which one-sided bound?

With $k(X,Y)=-g(D_X N,Y)$ and $\pi=\mathcal L_Ng$, put $A=-nk$, $a=\nabla n$, $m=\operatorname{tr} A$ in a spatial orthonormal frame. The space-space and space-normal slots of $-n^2 D^2t$ are precisely $A,a$ since $dt=-N^\flat/n$. This is `clockForm`. Write $C_a v=a\times v$. The symmetric block in [Definition 2.3 and Proposition 2.5](https://arxiv.org/abs/1105.0168), up to changing the sign of the last three coordinates, is

$$
\Pi=\begin{pmatrix}2A-mI&C_a\\-C_a&2A-mI\end{pmatrix}.
$$

The paper identifies its largest eigenvalue with the largest real root of the critical polynomial. We take the quadratic form definition directly. On $(u,v)$, $rI-\Pi$ has the two diagonal forms of $(m+r)I-2A$ and the mixed term $2a\cdot(u\times v)$. This is exactly `blockBound`. Reversing spatial orientation does not affect positive semidefiniteness.

For a check with nonzero mixed term, $A=\lambda I$ gives eigenvalues $-\lambda$ and $-\lambda\pm |a|$, each twice, by rotating $a$ onto one axis. In inertial Minkowski coordinates take

$$
t=T-\lambda(3T^2+|X|^2)/2-cTX_1,\qquad x=X/2.
$$

The time function is harmonic. At zero, $n=1$, $A=\lambda I$ and $a=(c,0,0)$. With $c=\lambda/2>0$ the root is negative even as both $|k|$ and $|\nabla n|$ become arbitrarily large. The metric and speed inequalities for $\Lambda=8$ hold strictly there and persist on a sufficiently small neighborhood, as does negativity. This rules out pointwise recovery of the deformation bound. The theorem itself recovers integrability on the smaller cone.

The private proof `realized` in [Solution](Solution.lean) verifies **all** hypotheses simultaneously in a nonflat Kasner maximal development with $R=1$, $\Lambda=32$ and $b=1$. The [time equation](ModelTime.lean), [speed bounds](ModelSpeed.lean) and [inequality for every spatial frame](ModelBlock.lean) are checked in Lean. In that example $a=0$. The Minkowski calculation above is an independent algebraic check.

## External comparison

The main difference from two-sided continuation criteria is the removal of any separate integrable bound for the negative part of $\operatorname{tr}k$. With such a bound the matrix estimate already controls all components algebraically, as explained in the [cumulative criterion](../VacuumCumulativeContinuation/README.md). Here the missing trace control comes from the wave equation and a spacetime estimate.

| Source | Relevant hypotheses and result | Relation to this theorem |
| --- | --- | --- |
| [Burtscher–Grant–LeFloch, Theorem 2.4 and §4.2](https://arxiv.org/abs/1105.0168) | One-sided Bel–Robinson energy estimate, conjectured continuation | Same critical block. Here a local endpoint follows in harmonic time under the geometric and positive-part hypotheses above. |
| [Klainerman–Rodnianski, Theorem 1.1](https://arxiv.org/abs/0801.1709) and [Wang, Theorem 1.1](https://arxiv.org/abs/1004.2938) | CMC foliation, full deformation, time-integrated in Wang | Their continuation includes the foliation. Here the mean curvature is free and we prove a spacetime endpoint. |
| [Parlongue, Theorem 3.5.1](https://arxiv.org/abs/1107.0473) | Local harmonic time, full $L^1_t L^\infty_x$ deformation and an open set of surviving flow labels | Here the balls collapse and the full estimate is derived. |
| [Klainerman–Rodnianski–Szeftel, Theorem 2.2](https://arxiv.org/abs/1204.1767) and [Czimek, Theorem 1.4 and Proposition 3.1](https://arxiv.org/abs/1807.08306) | Bounded-curvature lifespan from maximal initial data, including a localized theorem with boundary | The present slices need not be maximal. See below. |
| [Cumulative continuation](../VacuumCumulativeContinuation/README.md) and [curvature continuation](../VacuumCurvatureContinuation/README.md) | A small logarithmic growth bound on the integral of full deformation, or an integral of curvature concentration in a transported frame | Neither input is assumed. We use the first theorem only after recovering an integrable full norm. |

**Why the low energy estimate alone does not invoke the localized lifespan theorem.** It gives bounded slice $L^2$ curvature on the larger shrinking balls. After rescaling a late ball of radius comparable to $\tau$ to unit scale, this curvature norm is $O(\sqrt{\tau})$. That observation does not construct maximal data. Czimek's Theorem 1.4 also uses bounds on intrinsic Ricci, $k$ in $L^4$, $\nabla k$ in $L^2$, the boundary second fundamental form in $L^4$ and a lower volume radius. At fixed physical scale the domains are shrinking. Proposition 3.1 uses small maximal data in $H^2\times H^1$ on a unit ball. There is no immediate control of all these quantities on a replacement maximal slice, including the mean of its second fundamental form, or of the reach of its domain of dependence past the candidate tip. The proof here does not restart on a maximal slice.

The parent problem is [Shlapentokh-Rothman, Conjecture 5](https://doi.org/10.5802/crmeca.284). This theorem constrains a possible singular end wherever the indicated local geometry is available. It does not establish that geometry for generic asymptotically flat data, trap such ends or prove completeness of future null infinity.

## How restrictive is the geometry?

These observations about coordinates are by argument. The formal statement assumes all the explicit bounds above.

* In zero shift with fixed spatial labels, consider a cylinder with compact spatial base, harmonic time, the one-sided bound and an upper lapse bound. The block inequality gives $-b I\le A\le(m+b)I/2$ and $m\ge-3b$. Harmonicity gives $\partial_t\log n=m$. For a fixed nonzero spatial vector $v$, the evolution law gives
  $$
  -2b\le\partial_t\log g_{\rm sp}(v,v)\le m+b.
  $$
  Thus the lapse and metric stay bounded below, and $g_{\rm sp}(v,v)/n$ stays bounded above relative to its initial value. The upper lapse bound gives spatial comparability. Conversely a uniform upper speed bound in zero shift gives $n^2|v|^2\le C g_{\rm sp}(v,v)$, which together with the ratio bound gives an upper lapse bound.
* With such uniform comparisons and zero shift the speed normalization follows by a constant change of spatial scale, increasing $\Lambda$ and taking a sufficiently short time tail in the cylinder. A suitable acausal enlarged foot in the future of the marking is still needed. For a chart supplied only on a shrinking domain, room for the larger cone is a genuine assumption.
* With shift $\beta$ the same differential estimates hold for the metric pulled back by the flow with coordinate velocity $-\beta$ wherever it stays in the chart. Harmonicity gives $(\partial_t-\beta^i\partial_i)\log n=m$ and the evolution uses $\partial_t-\mathcal L_\beta$. Transferring the bounds to fixed coordinate vectors would need control of the flow differential and its inverse. For example, a bounded shift by itself does not bound those derivatives. The proof allows a nonzero shift by using velocity bounds directly.

## Proof guide

1. **The causal estimate.** Write $U=D^2t$, $Y=|U|_N$, $S=|DU|_N$, $J=|D^2U|_N$, $L=|D^3U|_N$ and $H=-U(N,N)$. Set $K=16\Lambda^2$ and $f=Kb$. [CriticalGap](CriticalGap.lean), [CausalGap](CausalGap.lean) and [Loss](Loss.lean) give
   $$
   Y\le4(H+f),\qquad Y\le K(X\log n+f)
   $$
   for every causal velocity $X$ with $dt(X)=1$. The mixed block controls the spatial derivative of the lapse, and harmonicity identifies the normal derivative with the trace. The estimate integrates $Y$ along every causal path. A path cannot in general follow a maximizer that moves between causally separated points. This is why an estimate of the integral of slice suprema still needs work.
2. **Wave estimates.** In four vacuum dimensions the curvature components with one normal slot determine the full curvature. Commute derivatives on $dt$ before contracting to recover curvature and its derivatives from the time jets in [CurvatureRecovery](CurvatureRecovery.lean). Vacuum commutation gives
   $$
   |\Box U|\lesssim YS,\qquad
   |\Box D^2 U|\lesssim YL+SJ+Y^2J+YS^2+Y^3S.
   $$
   See [WaveForce](WaveForce.lean). The first inequality and a weight exponential in $-(\log n+\int f)$ give a uniform slice $L^2$ bound on $S$ in [LowEnergy](LowEnergy.lean) and [LowSquare](LowSquare.lean). Integrating along verticals gives the same for $Y$.
3. **Finite prefixes.** Work to any $T<0$ and put $d=\tau-|x|^2/(4\tau)$ on the larger cone. Use coordinate measure on each slice. With $A$ now a positive scalar, set
   $$
   I=\int d^3 J^2,\qquad B=\int d^6 L^2,\qquad
   A^4=(2+R)^4+\max_{-R\le t\le T}(I+\sqrt B).
   $$
   Averaging over a ball of causal velocities and splitting at length $d^{3/2}/A^2$ gives $S\lesssim A^3d^{-9/4}$ and $Y\lesssim Ad^{-3/4}$. The depth increases into the past along these segments. Spatial integration by parts gives $I\lesssim A^2+\sqrt B$. See [ThirdJet](ThirdJet.lean), [SecondJet](SecondJet.lean) and [MiddleEnergy](MiddleEnergy.lean).
4. **Two different weights.** Fix a large $q$ depending on $\Lambda$ and put $\sigma=\Lambda q$. Clip $f$ at $C_\sigma A^4$ to get $j$. Let $G$ be its maximal backward average starting no earlier than $-R$. Use
   $$
   r=H+j+1/(\sigma d),\qquad h=H+G+1/(\sigma d),\qquad
   W=d^6\exp(-\sigma K(\log n+2\int G)).
   $$
   Then $h\ge r\ge Y/4+1/(2\sigma d)$ and $-XW\ge\sigma hW$. The pointwise bound from step 3 makes clipping possible. On every prefix the integral of $G$ costs at most $C_\delta+\delta\log(1+C_\sigma A^4)$ for any $\delta>0$. This uses the arbitrarily small terminal mass of $1+f$. Thus $W\gtrsim_\sigma A^{-1/2}d^6$. See [Schedule](Schedule.lean), [CoverRate](CoverRate.lean), [HistoryBudget](HistoryBudget.lean) and [EnergyComparison](EnergyComparison.lean).
5. **Cubic terms.** In the following integrals use spacetime volume and include $W$. Put $F=|D_{\rm sp}U|_N$, $m_*= \sqrt{1+J^2}$ and
   $$
   P=\int W m_*^3,\quad Q=\int W\left(\frac{(F+Y^2)^6}{r^3}+(J+YS)^3\right),\quad V=\int W\frac{S^6}{h^3}.
   $$
   Three spatial fluxes give $Q\le CP+E$ and $P\le C\int W S m_* L+E$. Here and below the additive errors $E$ are bounded by $C_\sigma A^7$ and leading constants are independent of $\sigma,A,T$. Spatial derivatives use $r$ with $j$ frozen on the slice. Vertical interpolation uses $h$ because past averages of $r-H$ are bounded by $h-H$ at the endpoint. A weighted $L^3$ maximal inequality on vertical lines gives $V\le CQ+E$. No time derivative of $j$ or $G$ enters. See [SpatialInterpolation](SpatialInterpolation.lean), [TrialSlice](TrialSlice.lean), [PastKinetic](PastKinetic.lean), [PastCubic](PastCubic.lean) and [VerticalEstimate](VerticalEstimate.lean).
6. **Absorption and closure.** Use $2c S m_* L\le c^2 hL^2+m_*^3+S^6/h^3$ to bound the cubic terms by a fixed constant times $\int W hL^2$ plus $E$. This fixes how large $q$ must be. The second wave estimate then bounds the terminal weighted energy by its initial value plus $C_\sigma A^7$. Applying the lower bound on $W$ on every shorter prefix gives $\sqrt A B\lesssim A^8$. At the maximizing time in step 3 this yields $A^4\lesssim A^2+A^{15/4}$, uniformly in $T$. Thus $A$ is bounded. Since $d\ge3\tau/4$ on the smaller cone, the bound for $Y$ gives the asserted rate for $DN$. See [MixedAbsorption](MixedAbsorption.lean), [TopEnergy](TopEnergy.lean), [Closure](Closure.lean), [UniformScale](UniformScale.lean) and finally [Solution](Solution.lean).
