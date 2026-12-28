# A first-power breakdown criterion at a shrinking vacuum end

## Statement

[`cumulativeContinuation`](Statement.lean) concerns a smooth oriented four-dimensional vacuum spacetime with a marked smooth spacelike Cauchy surface. It is maximal for isometric open embeddings preserving the orientations and Cauchy property. See [History](Statement/History.lean) for the atlas, Ricci equation and locally Lipschitz causal curves.

In a compatible chart take the **closed** balls $|x|\le\tau=-t$ for $-R\le t<0$, where $R>0$. Assume the following [window conditions](Statement/Window.lean).

* The base with some positive extra radius is acausal and lies on or to the causal future of the Cauchy surface.
* The spatial metric and lapse are between $\Lambda^{-1}$ and $\Lambda$ (relative to the Euclidean metric for the former), the shift has length at most $\Lambda$, and the unit normal $N=n^{-1}(\partial_t-\beta)$ is future directed.
* On the side, $d(t+|x|)$ is nonnegative on every future causal vector. Equality is allowed.

Set $G=g+2N^\flat\otimes N^\flat$ and $H(t)=\max_{|x|\le -t}|\nabla N|_G$. For each $\Lambda\ge 2$ there is an $\epsilon>0$ depending only on $\Lambda$ such that

$$
\exists C\in\mathbb R,\qquad
\int_{-R}^{-a} H(t)\,dt \le C+\epsilon\log(R/a)\qquad (0<a\le R)
$$

forces the whole window to tend uniformly to **one point in the given development** as $t\uparrow0$. Equivalently, absence of such a point forces the excess over this logarithmic allowance to be unbounded. No curvature bound, optical hypothesis, choice of time equation or derivative bound on the ADM coefficients is imposed beyond the displayed observer test and smoothness at each finite strip. The chart itself need not extend smoothly.

[Solution](Solution.lean) also checks the joint premises in a nonflat maximal Kasner development for every positive allowance. [Bridge](Bridge.lean) identifies the observable by definitional equality. The only public result is the implication above.

## External comparison

The external problem is the **integral breakdown criterion for the Einstein vacuum equations** in Wang and Parlongue. The new conclusion uses Wang's first-power observable on a region that collapses to a vertex and allows a logarithmically divergent integral, without a time equation. It concerns spacetime continuation at the vertex. The global foliation conclusions in those papers have different scope.

| Result | Slicing and region | Time test | Geometric control and conclusion |
| --- | --- | --- | --- |
| Wang, Thm. 1.1 | Global CMC slices | Finite first integral | Metric control propagated, foliation extends |
| Parlongue, Thm. 3.5.1 | Harmonic time, null side | Finite first integral | Initial control and a surviving open set, local extension with time function |
| VacuumShrinkingEndContinuation | Shrinking outflow chart, arbitrary time | Small logarithmic **second** mean of $\tau H$ | Bounded ADM geometry assumed, endpoint in development |
| Here | Same collapsing geometry | Small logarithmic **first** mean of $\tau H$, with additive constant | Bounded ADM geometry assumed, endpoint in development |

For the motivation from weak cosmic censorship see [Luk §4.4](https://web.stanford.edu/~jluk/ICMcorrected.pdf) on breakdown and trapping. [Shlapentokh-Rothman §4.5, question (2)](https://doi.org/10.5802/crmeca.284) asks whether smooth or even twice differentiable data can produce naked singularities. This theorem does not answer that question. It forces concentration at a missing tip whenever the indicated geometry is available. Constructing such windows and controlling their deformation for generic asymptotically flat data, trapping and completeness of future null infinity remain open here.

* In [Q. Wang, Theorem 1.1, (1.11) and (A1)](https://arxiv.org/abs/1004.2938) the norm in an adapted frame has rows $-\nabla\log n$ and $k$, exactly the components measured here up to sign. Wang assumes a **finite** first-power time integral on full CMC slices and extends the foliation as well. Footnote 1 notes applicability of the method to asymptotically flat maximal slices. [Wang's 2025 survey, §5, pp. 170–172](https://doi.org/10.5802/crmeca.278) explains how recovering square-integral estimates on curves and cones uses the wave equation for $k$ in that argument. See also [Klainerman–Rodnianski, Theorem 1.1](https://arxiv.org/abs/0801.1709).
* [Parlongue, Theorem 3.5.1, pp. 16–17](https://arxiv.org/abs/1107.0473) assumes finite $L^1_t L^\infty_x$ deformation in harmonic time and survival of an open set under the time flow. [The asymptotically flat maximal result, Theorem 1.1.4](https://arxiv.org/abs/1004.4309) uses an integrated square. Here the volumes go to zero, and even the first integral may diverge. The trade is an ADM-controlled outflow chart and a spacetime endpoint conclusion local to that chart. This does not extend a global CMC or harmonic foliation.
* [Burtscher–Grant–LeFloch, Theorem 2.4 and §4.2](https://arxiv.org/abs/1105.0168) obtain a one-sided energy estimate and conjecture continuation. On these windows with $\operatorname{tr}k\ge -L(t)$ for nonnegative integrable $L$, one can also use small logarithmic growth of $\sup_x\rho(n\pi)_+$, their positive critical root. Indeed their Proposition 2.5 gives a real symmetric matrix with largest eigenvalue $\rho$ and trace $2n\operatorname{tr}k$. Its operator norm is bounded by $5\rho_++2\Lambda L$. Its blocks recover $nk$ and $\nabla n$ linearly, giving $H\lesssim_\Lambda\sup_x\rho_++L$. This comparison is a paper observation. This trace-bounded comparison gives no advance on the general one-sided conjecture.

Where does chart control come from? In the finite-integral case with zero shift and bounded positive lapse and inverse lapse, spatial comparability already propagates on nested coordinate balls. Along any surviving fixed label and fixed spatial vector $v\ne0$, the evolution equation gives $|\partial_t\log h(v,v)|\le2nH$. Integrating from the base proves the comparison uniformly. On an open coordinate cylinder a cone can then be cut out with spatial speed exceeding the resulting upper bound for coordinate light speed, by a constant spatial rescaling and shortening the interval. This requires the indicated acausality and time ordering at the new base. In the divergent case the direct integration could lose a power of $\tau$, so spatial comparison is an actual assumption.

## A singular window (geometric check)

Uniform ADM bounds are compatible with a genuine curvature singularity, including an outflow side with null directions. In contracting Kasner $-ds^2+\sum s^{2p_i}dz_i^2$, $p=(-1,2,2)/3$, take future toward decreasing $s$ and Cauchy surface $s=2$. Set $R=1$, $s=\tau$, and $z_i=3\tau^{-p_i}x_i$ (reflect a spatial axis if needed for orientation). In these physical spatial coordinates the metric is

$
-dt^2+9\sum_i(dx_i+p_i x_i\,dt/\tau)^2 .
$

The enlarged base is acausal in the future of the marked slice. We can take $\Lambda=9$. At $x=\tau\omega$ the minimum of $d(t+|x|)$ on future causal vectors with $dt=1$ equals $2/3-\sum p_i\omega_i^2\ge0$, with equality on the equator. The eigenvalues of the spatial normal derivative are $-p_i/\tau$ and the acceleration vanishes. Thus $H=1/\tau$, the integral is exactly $\log(R/a)$ and the Kretschmann scalar $64/(27\tau^4)$ excludes an endpoint. This is a check of the scale, with no assertion of an optimal constant or of asymptotic flatness.

## Why the moment matters

[VacuumShrinkingEndContinuation](../../VacuumShrinkingEndContinuation) uses a small upper logarithmic mean of $(\tau H)^2$ against $d\tau/\tau$. Cauchy–Schwarz controls the first mean from the second, with corresponding thresholds. No choice of a positive first-mean threshold recovers even *finiteness* of the second mean on the same chart.

For a geometric check, use Kasner $-ds^2+\sum_i s^{2p_i}dz_i^2$, $p=(-1,2,2)/3$, near $s=1$. Put $R=1/8$, $z=2x$ and

$$
s=1+t+\sum_{j\ge 8} a_j\ell_j\,b((t+2^{-j})/\ell_j)\,\psi(x/\ell_j),\qquad
\ell_j=2^{-3j},\quad a_j=\eta/j.
$$

Also consider $a_j=\eta$ for all $j$. Use smooth cutoffs supported in the unit interval about zero and unit ball, with $b=1$ on $[-1/4,1/4]$ and $\psi(y)=y_1^2/2$ near zero. The time supports are disjoint. On $t<0$ the sum is locally finite with first derivatives of the perturbation $O(\eta)$. For small $\eta>0$ the chart is increasing in $t$ and uniformly ADM bounded. The side is unchanged, with $|dx/dt|\le (7/8)^{-2/3}/2<1$ for causal vectors. The enlarged base has constant $s$ above the Cauchy slice $s=1/2$.

On pulse $j$, $H\le C(1+a_j/\ell_j)$ by the second derivative bound. At $x=0$ on the plateau, the normal derivative in the unit first spatial direction paired with that direction is $p_1/s+a_j/(4s^{2p_1}\ell_j)$. Thus $H\gtrsim a_j/\ell_j$ there for large $j$. Each full pulse contributes between $c a_j$ and $C(a_j+\ell_j)$ to the first integral and at least $c4^j a_j^2$ to the weighted square. A partial pulse costs at most the same upper bound as a full one. When $2^{-(m+1)}<a\le2^{-m}$, pulses through $m-1$ are complete and only indices through $m+1$ can contribute. The background costs a bounded amount.

* For $a_j=\eta/j$ the first integral diverges like $\eta\log m$ up to bounded errors and multiplicative constants. Its logarithmic mean tends to zero.
* For $a_j=\eta$ the first integral grows like $\eta m$ up to bounded errors and multiplicative constants, with logarithmic mean bounded above and below by positive multiples of $\eta$. Choose $\eta$ after the threshold for a fixed uniform ADM bound, for example $\Lambda=16$.

Both weighted second means tend to infinity. The examples compare tests on a prescribed window. Other coordinates on this regular Kasner region can satisfy both tests. These computations are paper comparisons, separate from the Lean witness and proof.

## Proof guide

The main steps in order are [`Region.corrected_divergence`](DivergenceIdentity.lean#L89), [`quiet_boundary`, `spike_boundary` and `cost_all`](SideDichotomy.lean#L27), [`fourth_control`](FourthControl.lean#L62), [`late_bound`](LateSlice.lean#L83), [`margin_increase`](ComparisonDerivative.lean#L76), [`first_energy`](FirstEnergy.lean#L59), [`higher_order`](HigherOrder.lean#L95) and [`late_anchor`](LateAnchor.lean#L25).

Write $F_j=|\nabla^j W|_G$ for the Weyl tensor in vacuum, $w_j=\|F_j\|_{L^2(d\mu_h)}$ and $u_j=\max F_j$ on a slice. Use coordinate volume for other norms below. Constants in differential inequalities depend only on the ADM bound.

### The first commutation

In a normal tetrad use $E_{ij}=W_{0i0j}$ and $B_{ij}=W_{\widehat i\,0j}$ with pairs $23,31,12$. They are symmetric trace free. For $X=(E,B)$ put

$$
J(X)=\left(\tfrac12(|E|^2+|B|^2),-\sum_j E_{\cdot j}\times B_{\cdot j}\right),
\qquad C(X)=\operatorname{tr}(E^3+3EB^2).
$$

Let $V_d$ be the same components of $\nabla_d W$. Taking absolute values of the quadratic Bianchi source too early costs a full $F_1 F_0^2$. The key identity in [Principal](Principal.lean) and [DivergenceIdentity](DivergenceIdentity.lean) is

$$
\operatorname{div}\left(\sum_{d=0}^3 J(V_d)+2C(X)N\right)
=12\operatorname{tr}((V_0)_E B^2)+O(H(F_1^2+F_0^3)).
$$

In fact the principal term before correction is $-6\operatorname{tr}((E^2-B^2)(V_0)_E+(EB+BE)(V_0)_B)$. All spatial frame rotations cancel. The correction leaves **two magnetic factors**. The spatial vector $|B|^2\sum_j B_{\cdot j}\times K_{\cdot j}$, with $K$ the spatial block of $\nabla N$, has spacetime divergence $|B|^4+O(H|B|^2(F_1+HF_0))$ by Codazzi. It is tangent to the slices. This gives a usable spatial integral identity including its boundary term.

The correction has a sign problem on the side. Normalize the outflow conormal in the same frame to $(1,v)$, $|v|\le1$, and put $q=2(J^0+v\cdot\mathbf J)$. Then $q\ge0$ and $|C|\le756\sqrt q\,F_0^2$ by [NullCubic](NullCubic.lean). The square root matters. For $v=e_3$, take $E=\operatorname{diag}(1,-1,0)+r\operatorname{diag}(1,1,-2)$ and $B_{12}=B_{21}=1$ with other entries zero. Then $q=6r^2$ and $C=12r-6r^3$.

### Paying for the boundary and spikes

Write $L=w_0^2/16$ and $I$ for the slice integral of the corrected current. Let $D\ge0$ be the escaping flux of $J(X)$ per coordinate time. Write $A,X_1$ for upper bounds of $\Lambda w_0,\Lambda w_1$ and $Y=\|F_0^2\|_2$. Require $A/\tau\le X_1$ and $AY\le X_1^2$ for the estimates below.

* When $HA\le X_1$, integrate the Codazzi identity and estimate the cubic boundary integral by radial divergence. The magnetic fourth-power estimate is $\||B|^2\|_2\lesssim HX_1$ ([MagneticControl](MagneticControl.lean)). For the side of the corrected energy, pair $\sqrt q$ with $\|F_0^2\|_{L^2(\partial B_\tau)}\lesssim X_1^2$ by [QuarticTrace](QuarticTrace.lean). This uses the scale-critical trace on a ball up to its boundary.
* When $HA\ge X_1$, $Y\le HX_1$ directly. Estimate the cubic side in absolute value by $O((\tau^{-1}+H)AY+X_1Y)$. This too is $O(HX_1^2)$. No square of the spike height remains.

[SideDichotomy](SideDichotomy.lean), [EnergyComparison](EnergyComparison.lean) and [ComparisonDerivative](ComparisonDerivative.lean) give

$$
L'\le cHL-D,\quad I'\le (c_1H+c_2\sqrt D)X_1^2,\quad
|I-w_1^2/16|\le216\Lambda^2 AY .
$$

### Using earlier slices

Set $P=\exp(K_0\int_{-R}^tH)$ with $K_0$ sufficiently large, $A=(1+\Lambda w_0(-R))P$ and $X_1=\mu P/\tau$. The allowance ensures $P=O(\tau^{-1/100})$. A current-slice Sobolev bound involving $H(t)$ would lose control of $AY$ precisely on a spike.

Instead use segments $(t-s,x+sy)$ for $|y|\le1$. They stay in the cone, even from its side, and need not be causal. The covariant norm inequality along them costs only $K_0 H$ times the norm and $K_0$ times the next norm. Average over $y$. The average at distance $s$ maps slice $L^2$ into $L^2$ with bounded cost, into $L^\infty$ at cost $O(s^{-3/2})$ and hence into $L^4$ at cost $O(s^{-3/4})$. Use length $\tau$ late in the window. Under the running trial bound $\Lambda w_1\le X_1$, [FourthControl](FourthControl.lean) gives

$$
Y\lesssim P^2\tau^{1/2}X_1^2 .
$$

Thus $AY/X_1^2$ is uniformly small late, independently of the trial constant. Put $b=128\Lambda^2$, $M=(bc_2)^2$. The comparison quantity $X_1^2(1-M\tau L)-bI$ has nonnegative derivative late. Indeed $M\tau L\le1/2$, and $\tau^{-1}+M\tau D\ge bc_2\sqrt D$. Taking $\mu$ large covers the initial compact segment. [FirstEnergy](FirstEnergy.lean) excludes first contact and gives $w_1=O(\tau^{-101/100})$.

### Higher derivatives and the tip

At orders $j=2,3,4$ try $w_j\le m\tau^{-1/2}$ with $m\ge1$. Two integrations along the segments, now of fixed length $R/2$ late, gain a factor $s$ before using the $L^\infty$ averaging estimate. The far endpoint lies in a regular compact strip. The remaining integral is bounded using

$$
\int_0^{R/2} s^{-1/2}(\tau+s)^{-1/2}\,ds
\le \tau^{-1/8}\int_0^{R/2}s^{-7/8}\,ds .
$$

Thus $u_{j-2}\lesssim m\tau^{-27/200}$. Each quadratic source pairs a maximum of order at most $j-2$ with a lower energy of order at least one. Induction gives a source $O(m\tau^{-229/200})$. The commuted energy inequality improves the trial to $O(m\tau^{-31/200})$ ([HigherOrder](HigherOrder.lean)). Consequently $u_0+u_1+u_2=O(\tau^{-27/200})$.

The proof uses the ranked energy, normal coordinates, vacuum patch construction and maximality machinery of [VacuumShrinkingEndContinuation](../../VacuumShrinkingEndContinuation). [LateAnchor](LateAnchor.lean) finds arbitrarily late slices with small $\tau H$ from first-power growth. [Anchor](Anchor.lean), [Tip](Tip.lean) and [OutflowCollar](OutflowCollar.lean) adapt the normal-frame, maximality transfer and collar arguments to this input. A thin exterior collar gives strict outflow at ADM bound $4\Lambda$ with at most one added to $H$. Hence [Solution](Solution.lean) uses [`threshold`](FirstMoment.lean) at $4\Lambda$. The original window inherits uniform convergence. The legacy interfaces return a transfer of the squared moment or require it as input. Those three local adaptations expose the needed intermediate bounds while leaving legacy modules unchanged. The proof never calls the previous squared-mean criterion.
