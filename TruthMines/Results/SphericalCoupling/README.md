# Uniform coupling from oriented spherical slices

The Results entry points in `TruthMines.Results.SphericalCoupling` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let $\mu,\nu$ be arbitrary Borel probability measures on the unit sphere
$S^d$ in a real inner product space of dimension $d+1$, with $d\ge 2$.
Use Euclidean chord distance throughout. For a uniform ordered orthonormal
pair $p=(e,f)$ put

$$
P_p(x)=\frac{(\langle x,e\rangle,\langle x,f\rangle)}
{\sqrt{\langle x,e\rangle^2+\langle x,f\rangle^2}}, \qquad
S=\mathbb E_p W_1((P_p)_\#\mu,(P_p)_\#\nu).
$$

There is an **absolute constant** $C>0$ such that one probability
coupling $\gamma$ of $\mu,\nu$ satisfies

$$
\boxed{t^d\gamma\{(x,y):|x-y|\ge t\}\le C^d S\qquad\text{for every }t>0.}
$$

In **odd intrinsic dimension** the same plan also satisfies

$$
\boxed{\int |x-y|^d\,d\gamma(x,y)\le C^d S.}
$$

The quantifiers and both marginal identities appear in `TruthMines.SphericalCoupling.endpoint`
in [Endpoint.lean](Endpoint.lean). The constant after taking the $d$-th
root is independent of the dimension. The estimates allow arbitrary
singular measures and atoms. The full critical moment in even dimension
remains outside the result.

## Scope and comparison

* [SphericalSlicing](../SphericalSlicing/README.md) proves
  $W_1(\mu,\nu)^d\le C_d S$ with a dimension-dependent constant and
  supplies examples establishing sharpness of the exponent. The new
  tail estimate implies $W_1\le \frac d{d-1} C S^{1/d}$ just by
  integrating $\min(1,C^d S/t^d)$. It controls transport of small
  amounts of mass at large distances, where a bound on the mean
  displacement alone is weaker. In odd dimensions it gives
  $W_d\le C S^{1/d}$. The same examples in
  [Optimal.lean](../SphericalSlicing/Optimal.lean) preclude any better
  power of $S$ by monotonicity of moments and the tail integration
  argument. These consequences are external to the formal statement.
* The oriented projection is that of
  [Bonet et al., section 3](https://arxiv.org/abs/2206.08780).
  On a unit sphere or circle the geodesic distance in radians is
  between chord distance and $\pi/2$ times chord distance, so these
  conclusions also give dimension-free bounds for the intrinsic costs.
  For qualitative results on the semicircle transform see
  [Quellmalz, Beinert and Steidl](https://arxiv.org/abs/2304.09092)
  and [Liu et al., Appendix B](https://openreview.net/pdf/77812c3d355a429a58f6b00d8af0c77f82680b90.pdf).
* The Lean observation is precisely
  [SphericalSlicing.sliced](../SphericalSlicing/Slice.lean).
  Its frame law uses Gram–Schmidt on two standard Gaussians.
  The zero denominator is assigned the zero vector and occurs on
  a null set of inputs for almost every frame. Projected $W_1$ uses
  Lipschitz duality, with the usual coupling interpretation external
  to Lean. The coupling on the original sphere is constructed in Lean.
* [Carlier, Figalli, Mérigot and Wang](https://arxiv.org/abs/2510.16465),
  [Zighem](https://arxiv.org/abs/2612.02888), and the earlier
  [EvenSlicing](../EvenSlicing/README.md) and
  [WeakSlicing](../WeakSlicing/README.md) results address linear
  orthogonal projections. A circle observation loses the projected
  radius. Even central projection into a Euclidean chart introduces
  two difficulties. The chart is unbounded, and restricting the source
  to a cap cannot in general be implemented by restricting each
  one-dimensional observation.

## Proof

### A compact interpolation with exact cancellation

Write $m=d-1$, the dimension discarded by a line projection in a chart.
Work with sphere potentials $u,v$ satisfying $u(x)+v(y)\le P(|x-y|)$.
The relevant costs are powers or positive combinations of the two-power
profiles from [WeakSlicing](../WeakSlicing/Threshold.lean). In orthogonal
coordinates $(a,z)\in\mathbb R\times\mathbb R^d$, use $y=z/a$ on $a>0$.
The inverse $y\mapsto(1,y)/\sqrt{1+|y|^2}$ is 1-Lipschitz. Pull the
potentials back to the closed unit ball, adding $\max v$ to the first
and subtracting it from the second. With the sign of the second then
reversed, call them $U,V$. Use the same midpoint $F$ and nonnegative
gap of the two envelopes as in the Euclidean proof.

For a finite depth $N$ let $S_i$ be the commuting positive smoothing
operators of the appropriate parity at radii $r_i=256^{-i}$. Let $C_i$
denote the gap cutoffs of [Partition.lean](../EvenSlicing/Partition.lean),
with $C_0=0$ and $C_{N+1}=1$. We need an interpolant supported strictly
inside the chart, with a weight independent of the potentials. Multiplying
a finished interpolant by a spatial cutoff would disrupt the inversion.

[Chain.lean](Chain.lean) and [Bump.lean](Bump.lean) use
$\varphi(y)=(1/2-|y|)_+$ and omit two adjacent factors from a product
of averages. Set

$$
 W_N=\prod_{\ell=1}^{N+2}S_\ell\varphi,\qquad
 w_i=\prod_{\substack{1\le\ell\le N+2\\\ell\ne i,i+1}} S_\ell\varphi
 \quad(1\le i\le N+1).
$$

Then $S_i w_i=S_{i+2}w_{i+1}$. Put $w_0 C_0=0$ and

$$
 b_i=S_{i+2}(w_{i+1}C_{i+1})-S_i(w_i C_i),\qquad
 G_N=\sum_{i=0}^N S_{i+1}(F b_i).
$$

The gap separation implies either $S_iC_i=0$ or $S_{i+2}C_{i+1}=1$
at each point. Thus $0\le b_i\le S_{i+2}C_{i+1}-S_i C_i$.
Commutation and telescoping give $\sum_i S_{i+1}b_i=W_N$.
[Recovery.lean](Recovery.lean) proves that $G_N,W_N$ vanish outside
the unit ball and that inside it

$$
 (U-\eta_N)W_N\le G_N\le (V+\eta_N)W_N,\qquad
 \eta_N=P(4r_{N+1})\longrightarrow 0.
$$

Here $0\le W_N\le1$ and $W_N\ge1/4$ on the ball of radius $1/8$.

### Seeing an interpolant in a circle

A chart direction $\theta$ gives a frame with first vector the chart
pole and second vector $(0,\theta)$. On the open positive semicircle
the slope of the normalized observation is $\langle y,\theta\rangle$.
Suppose $G_N$ is an average of $H_\theta(\langle y,\theta\rangle)$.
We evaluate it on the hemisphere and extend by zero on the other half.
It suffices to bound, uniformly in $\theta$,

$$
 (1+|t|)^2|H_\theta(t)|\le M,\qquad
 (1+|t|)^2|H_\theta(t)-H_\theta(u)|\le M|t-u|\quad (|t-u|\le1).
$$

The determinant of two unit circle points controls the difference of
their slopes times their two horizontal coordinates.
[Weights.lean](Weights.lean) and [Semicircle.lean](Semicircle.lean)
give an $8M$-Lipschitz function across both edges of the semicircle.
Its homogeneous extension is $17M$-Lipschitz, including at the origin.
[Superposition.lean](Superposition.lean) now bounds the signed integral
of the localized test by $17M$ times the average slice distance for
frames with that pole.

### Estimating the line functions

**Even $m$.** Let $T_i$ be the signed inverse in
[EvenSlicing](../EvenSlicing/Reconstruction.lean), so that averaging
hyperplane integrals of $T_i f$ gives $S_i f$. The interchange rule
$T_i S_j=T_j S_i$ gives a second telescope

$$
 \sum_{i=0}^N T_{i+1}b_i=T_1 S_2 w_1.
$$

This reduces the extra term from subtracting a local constant from $F$
to a single coarse scale. The remaining terms admit the bounded overlap
argument of the Euclidean construction. For $P(r)=r^d$ the test
$K=\sum_i T_{i+1}(F b_i)$ is supported in the ball of radius four and
$\omega_m\operatorname{Lip}(K)\le C_0^d$, where $\omega_m$ is unit ball
volume. [Hyperplanes.lean](Hyperplanes.lean) integrates $K$ on the affine
hyperplanes of signed offset $t$. These compact line functions satisfy
both decay bounds with $M\le C_1^d$.

**Odd $m=2n+1$.** At radius $r$, put $h=r^2/(n+1)$. For a compact
test $f$ write $H_\theta(t)$ for its hyperplane integral. The even
dimensional radial formula in one extra variable represents the
smoothed test using the line functions

$$
 \sum_{k=0}^{n+1}(-1)^k\binom{n+1}k \int_{\mathbb R}
 H_\theta(t+\sqrt{kh+a^2})\,da
$$

divided by $\omega_{m+1}(n+1)!h^{n+1}$. These line functions have
tails. Pair adjacent terms. The Abel difference costs $O(\sqrt h)$
near the origin. For $|t|>18$, both integrands on the positive half-line
are supported in $[|t|-8,|t|+8]$. With $a\mapsto\sqrt{h+a^2}$ the
Jacobian error on this interval has integral at most $33h/(1+|t|)^2$.
The argument applies also to differences of profiles at nearby $t,u$.
See [AbelTail.lean](AbelTail.lean) and [LineSum.lean](LineSum.lean).
After normalization, the two decay bounds cost at most
$C_2^d r^{-m}\operatorname{Lip}(f)$.

To sum these bounds, [WeakPieces.lean](WeakPieces.lean) rewrites $G_N$
as one coarse test plus smoothed differences of commutators of
multiplication by $F$ with $S_i$, acting on $w_i(1-C_i)$.
Telescoping cancels the undifferenced terms. Since $w_i$ is bounded
and 1-Lipschitz, the same local gap bounds as in the Euclidean proof
charge each scale by at most $C_3^d P(r_i)/r_i^d$. The profile budget
controls the sum, uniformly in $N$.

### Averaging the chart and choosing a single plan

[Cap.lean](Cap.lean) averages the weight over rotations. Its mean is
constant on the sphere and at least $\frac14(1/32)^{d+1}$, by inserting
a ball of radius $1/32$ into the unit ball near the pole. Averaging the
slice distances gives exactly $S$. The pointwise chart estimate is
applied before this averaging, so no measurable selection of
interpolants is required. [Transfer.lean](Transfer.lean) then lets $N$
tend to infinity.

Finally [Dual.lean](Dual.lean) applies these estimates to an additive
cone of costs. [TransportPlans.lean](../../Core/Analysis/TransportPlans.lean)
represents them all by one measure on the product, with the specified
marginals. The cone contains
$\min(t r^{d-1},r^{d+1}/t)$ for every $t>0$, with budget four, and
$r^d$ with budget one when $m$ is even. Each threshold cost dominates
$t^d$ for $r\ge t$. This gives the two assertions of the theorem.
