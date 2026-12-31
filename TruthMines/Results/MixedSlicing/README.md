# Critical mixed sliced transport with one coupling

The Results entry points in `TruthMines.Results.MixedSlicing` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

[`TruthMines.MixedSlicing.endpoint`](Endpoint.lean) proves the following theorem.
Let $\mu,\nu$ be arbitrary Borel probabilities on the closed unit ball
of $\mathbb R^d$, $d\ge 3$. For a unit direction $\theta$ let
$\ell(\theta)$ be the dual first Wasserstein distance between the
projections of $\mu,\nu$ onto that line. Write $\sigma$ for uniform
probability on directions.

There is a constant $C_d>0$ depending only on the dimension. For each
pair of measures there is **one probability coupling** $\gamma$ with
marginals $\mu,\nu$ such that, **simultaneously for all $1<r<2$**,
with $p=2+(d-2)/r$,

$$
\int |x-y|^p\,d\gamma(x,y)
\le C_d\left(\frac1{r-1}+\frac1{\sqrt{2-r}}\right)
\left(\int \ell(\theta)^r\,d\sigma(\theta)\right)^{1/r}.
$$

In Lean, `Disk d` is the closed ball subtype. `realize` pushes a
probability on it into Euclidean space by the inclusion. [`mixed`](Distance.lean)
uses [`CramerWold.line`](../CramerWold/Lines.lean), the supremum of
absolute gaps against all scalar 1-Lipschitz functions vanishing at zero.
Directions are rotations of the first unit vector under probability Haar
measure. The conclusion constructs a measure on the product of the balls
and proves its probability and marginal properties.

## What changes at the critical exponent

[Zighem, Remark 3.6](https://arxiv.org/abs/2612.02888) gives the optimal
power for the mixed sliced distances
$SW_{q,r}=\|\theta\mapsto W_q(\mu_\theta,\nu_\theta)\|_{L^r(\sigma)}$.
For $1<r<2$, the critical case $p=2+(d-2)/r$ there incurs a logarithmic
loss. The theorem above supplies the missing bound at the power itself
for the smallest slice order $q=1$. In particular $W_p\le
C_{d,r}SW_{q,r}^{1/p}$ for all $1\le q\le\infty$ in this range.
Here the usual identification of the dual $W_1$ with its coupling
definition on a line, monotonicity in $q$, taking the infimum over
couplings, and the sharpness examples of Zighem are external to the
formal statement. The common coupling is stronger than the separate
bounds on the infima.

[Zhang, Theorems 4.4 and 5.3](https://hexagonmath.org/2611.01367v1)
develops regularized transport tests and proves the quadratic sliced
comparison at $p=1+d/2$, using $SW_{2,2}$. That result has a different
critical power and a larger input. Section 5 of Zighem discusses this
quadratic threshold. The result here concerns the open interval of
angular orders in Remark 3.6. It makes no claim at $r=1,2$ or for
$d=2$, or of optimal dependence of the constant on $r$.
[EvenSlicing](../EvenSlicing/README.md) includes the case $r=1$ for odd
$d$. [CriticalFourierDisk](../CriticalFourierDisk/README.md) controls a
square sum of critical tail charges for a spectral input, which by
itself only gives a square-root logarithm for the strong moment.

## Proof

1. **Keep the angular split inside the estimate.** At resolution
   $0<h\le1$, let $f$ be supported in the ball of radius four, with
   $|f|\le H$ and $\int f^2\le H^2 b$. For any nonnegative splitting
   $\ell\le u+v$, [`one_scale`](OneScale.lean) bounds the absolute
   gap of the smoothed test by

   $$
   K_d H\left(h^{-d}\int u\,d\sigma+
   h^{-1-d/2}\sqrt b\,\|v\|_{L^2(\sigma)}\right).
   $$

   Both terms apply to the same test. The uniform and quadratic rates
   are related to the two estimates in Zighem's Lemma 3.4.
   [RidgeBound](RidgeBound.lean) and [Uniform](Uniform.lean) integrate
   by parts twice on a positive frequency ray and use an integrable
   majorant across parallel slabs. [Square](Square.lean) and
   [Polar](Polar.lean) use Cauchy–Schwarz and polar Plancherel on those
   same rays. [Split](Split.lean) combines the pointwise directional
   estimates before integration.

2. **Sum at the angular threshold.** Fix $D>0$ with
   $\|\ell\|_r\le D$. Put $\beta=(d-2)/r$ and at scale $h$ take
   $u_h=\ell\,\mathbf1_{\ell h^\beta\ge D}$, $v_h=\ell-u_h$.
   Multiplication by $h^p$ leaves the two charges
   $A_h=h^{-\beta(r-1)}\int u_h$ and
   $B_h=h^{\beta(2-r)/2}\|v_h\|_2$, the latter multiplied by $\sqrt b$.
   For fixed $z=\ell(\theta)$, sum separately on either side of
   $zh^\beta=D$. Geometric decay bounds the two sums by multiples
   of $D(z/D)^r$ and $D^2(z/D)^r$, respectively, with the second
   charge squared. Integrating gives

   $$
   \sum_h A_h\lesssim \frac{D}{r-1},\qquad
   \sum_h B_h^2\lesssim \frac{D^2}{2-r}.
   $$

   See [Truncation](Truncation.lean) using the [shared geometric sum](../../Core/Analysis/GeometricBand.lean), [Rates](Rates.lean), and
   [Dependence](Dependence.lean). Taking $D$ down to the actual norm at
   the end also covers norm zero.

3. **Use spatial localization once for the entire cost.** For a cost
   $P$, the [dual interpolation](../CriticalFourierDisk/Density.lean)
   supplies tests of height at most $C_d P(h)$ and squared integral at
   most $(C_d P(h))^2 b_h$, with $\sum_h b_h\le C_d$.
   [Oscillation](Oscillation.lean) gives the height bound using the
   same coefficient as the squared integral. The localization sum is
   uniform over the range of costs in [PowerCosts](PowerCosts.lean).
   Cauchy–Schwarz now sums $\sum_h B_h\sqrt{b_h}$.

4. **Preserve simultaneous feasibility.** In [Eligible](Eligible.lean)
   each cost must control $\sum_h P(h)Y_h$ for every admissible
   sequence of localized volumes and every sequence $Y_h$ satisfying
   the directional estimate for all splits. This criterion is linear
   in the cost and its bound. For a finite nonnegative combination
   of powers we can use different angular thresholds for the different
   summands, with the same $Y_h$ and $b_h$. [Dual](Dual.lean)
   therefore gives the required dual estimate for the combined cost,
   with no dependence on the number of powers. [Plan](Plan.lean)
   invokes [`MomentCone.plan`](../../Core/Analysis/TransportPlans.lean) to obtain
   a common coupling for the full family.

All proofs are internal to Lean. The two existing interpolation lemmas
factored out in [Bills](../CriticalFourierDisk/Bills.lean) and
[Dual](../CriticalFourierDisk/Dual.lean) are also used by the original
spectral proof.
