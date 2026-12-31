# Continuous-time compensated-square martingales and deterministic quadratic variation

This directory proves the scalar deterministic-clock case of Lévy's
characterization of Brownian motion for true continuous martingales
using Mathlib's native martingales, conditional expectations, Gaussian
measures and independence. It does not prove the local-martingale or
general-bracket versions.

## Main theorem

Let `M : ℝ → Ω → ℝ` and `M² − v` be native Mathlib martingales for the
same filtration F and probability measure μ, where v is a deterministic
clock continuous on a bounded interval [a,b]. Assume almost every
original sample path of M is continuous on that interval. There is no
additional moment or maximal-envelope hypothesis: square integrability
of each M_t follows from integrability of the compensated square.

For every s ≤ t in [a,b], `levy_of_compensated_square` proves for every
event A in the original past sigma-algebra F_s that
$$
  (M_t-M_s)_*(\mu|_A)
  =\mu(A)\,\mathcal N(0,v(t)-v(s)).
$$
It also proves Mathlib's `Indep` between the past filtration and the
increment sigma-algebra. The unconditional increment law is Gaussian,
including the variance-zero Dirac case. Clock monotonicity follows
from the martingale conditional second moment. There is no imposed
initial value, stochastic integral, Doob maximal inequality, higher
moment, or quadratic-variation limit.

The proof uses only finite deterministic meshes and two finite
first-hit decompositions. Write D_i for the actual increments,
V=v(t)−v(s), B for the event that some grid value has |M|>K, and C
for the event that some |D_i|>δ. The conditional variance pays at most
V times the corresponding event probability after the first hit.
On a first exit from the K bound, D_i² ≤ 4 M_{i+1}², whose integral on
the first-exit event is bounded by the terminal M_t² integral on
that event, using the compensated-square martingale. The exit events
are disjoint, and K² μ(B) ≤ E M_t². Before either hit both endpoints
are bounded by K. Thus for any K>0,
$$
  \sum_i \mathbf E[D_i^2\mathbf 1_{|D_i|>\delta}]
  \le (V+4K^2)\mu(C)
    +(V+4K)\frac{\mathbf E[M_t^2]}{K^2}
    +4\mathbf E[M_t^2\mathbf 1_{M_t^2>K}].
$$
Path continuity on the compact time interval gives μ(C)→0 on
the uniform mesh; the terminal square is integrable. First fix K,
refine the mesh, then take K large. This is the genuine Lindeberg
condition. A global imaginary-axis quadratic Taylor remainder for
large increments, the cubic bound on small increments, deterministic
clock continuity, and the bounded characteristic-function telescope
give the conditional characteristic identity on every past event.
Uniqueness then gives the actual restricted measure and independence.

## Proof modules

- `Increments.lean`: native process increments, uniform-grid identities,
  conditional increment mean and set-integral orthogonality.
- `CharacteristicFunction.lean`: Mathlib's native bounded
  characteristic functions, global cubic and quadratic Taylor
  estimates, Gaussian-step remainder, conditional pull-out.
- `Levy.lean`: one-step characteristic estimate with an
  integrable remainder bound.
- `PartitionLimit.lean`: finite characteristic telescope and exact
  clock and grid sums.
- `Clock.lean`: vanishing squared increments of a monotone
  continuous deterministic clock.
- `CompensatedSquare.lean`: conditional variance from the compensating
  martingale and pathwise vanishing maximal grid increment.
- `ConditionalLaw.lean`: native uniqueness of the conditional
  characteristic function and filtration independence.
- `FiniteLindeberg.lean`: derived square integrability and nonnegative
  clock increments, finite-grid first hits, tight large-increment
  second-moment estimate, vanishing Lindeberg sum.
- `LindebergCharacteristic.lean`: L² conditional characteristic
  telescope and the main continuous-martingale theorem.

## Classical reference and existing formalization

I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*,
Theorem 3.3.16 (Lévy martingale characterization); see also B. Fehrman,
[Stochastic Differential Equations](https://www.math.lsu.edu/~fehrman/SDENotes.pdf),
§3.2 (Lévy's characterization) and §3.3 (time change).
G. Lowther, [Lévy’s Characterization of Brownian Motion](https://almostsuremath.com/2010/04/13/levys-characterization-of-brownian-motion/),
Theorem 3 gives the classical deterministic continuous covariance
version under the compensated-square local-martingale condition.
The main theorem here is its scalar true-martingale deterministic-clock
case, with no additional L⁴ or maximal-envelope restriction.
The proof works directly with finite partitions rather than stochastic
integration or general local quadratic variation.

Pinned Mathlib has genuine martingales, conditional expectations,
Gaussian distributions, characteristic functions and measure uniqueness.
It does not provide the deterministic-clock martingale characterization
in its Probability tree. The existing Core does not contain this
characterization. The native APIs are reused without duplicate
probability structures or external dependencies.

Closest external formalizations (public scope and displayed theorem
types checked 2026-12-31; not independently rebuilt):
* [Degenne et al., *Formalization of Brownian motion in Lean*](https://arxiv.org/abs/2511.20118)
  and the [BrownianMotion project](https://github.com/RemyDegenne/brownian-motion)
  provide Brownian construction and stochastic-integration foundations.
  Construction of a Gaussian process is distinct from the
  martingale characterization.
* [MathFinLib's Lévy characterization](https://formal-applied-math.github.io/mathfinlib/landmarks.html)
  (`isFilteredPreBrownian_of_localMartingale` and
  `isBrownianReal_of_isLocalBracket`) states the classical continuous
  local-martingale unit-clock case. This development uses a true
  martingale and compensated-square martingale with a general
  continuous deterministic clock on a real interval, yielding
  restricted-measure conditional laws without local-bracket machinery.
* [TauCeti #72936](https://github.com/TauCetiProject/TauCeti/pull/72936)
  reports scalar and vector continuous local-martingale characterizations
  at unit clock, including filtration independence.

No claim of external novelty, priority, or a stronger theorem than
the unrestricted local-martingale versions is made. No external
source code or dependency is used.
