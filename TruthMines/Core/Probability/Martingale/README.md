# Regular continuous-time martingales and deterministic quadratic variation

This directory gives a regular deterministic-clock specialization of
Lévy's characterization of Brownian motion. It does not construct the
quadratic variation of a general continuous local martingale and does
not claim the full local-martingale theorem.

## Main theorem

Let `M : ℝ → Ω → ℝ` be a real Mathlib `Martingale M F μ` under a
probability measure, with L⁴ coordinates (at every real time).
Fix a bounded time interval [a,b] and a continuous deterministic clock
v on that interval. For each subinterval [s,t] suppose that the literal
squared-increment sum on its uniform partitions converges in mean
square to v(t)−v(s). The integrability of the actual squared errors is
part of the convergence predicate.

The theorem `levy_deterministic_clock` proves for every event A in the
original past sigma-algebra F_s that
$$
  (M_t-M_s)_*(\mu|_A)
  =\mu(A)\,\mathcal N(0,v(t)-v(s)).
$$
It also proves Mathlib's `Indep` between the past filtration and the
increment sigma-algebra. The unconditional increment law is Gaussian,
including the variance-zero Dirac case. The clock need not be strictly
increasing: its monotonicity is derived from the martingale conditional
second moment. An arbitrary initial martingale value with finite fourth moment is allowed.

There is **no separate fourth-increment rate or Lipschitz-clock
hypothesis**. The total fourth-order mesh error vanishes by the
centered-square martingale-difference identity:
$$
  \sum_i \mathbf E(D_i^4)
    = \mathbf E\left[(S_n-(v(t)-v(s)))^2\right]
      + \sum_i d_i^2,
$$
where D_i is the process increment in a mesh interval, d_i is the
corresponding clock increment and S_n=Σ D_i². The first term tends to
zero by the mean-square partition hypothesis; the second by uniform
continuity and monotonicity of the clock. This identity is separately
proved in `fourth_sum_eq_variation_error_add_clock`.

These are conditional independent increments of the original process,
not a substitute distribution or a moment-only proxy. The stronger
L⁴ and mean-square deterministic variation assumptions are explicit.
The classical continuous-local-martingale theorem is more general;
the present proof establishes fixed-time conditional laws and does
not assert pathwise continuity of the original process or construct a
continuous modification. Clock continuity is essential: a fair random
sign revealed at a fixed time gives a martingale with one jump and a
deterministic step-clock partition variation, but its increment across
the jump is not Gaussian.

## Proof modules

- `QuadraticVariation.lean`: actual process increments and uniform
  partition; conditional first moment; set-integral Pythagoras on
  every past event; genuine mean-absolute partition limit implies
  the conditional second moment.
- `CharacteristicFunction.lean`: global imaginary-axis cubic Taylor
  remainder on Mathlib's native `innerProbChar`, real Gaussian
  exponential step remainder, and real conditional expectation pulled
  through a bounded adapted complex test.
- `Levy.lean`: one-step conditional characteristic comparison.
- `PartitionLimit.lean`: telescoping on a finite partition, exact
  clock sums and cubic errors controlled by second and fourth moments.
- `Clock.lean`: derived nondecreasing clock and vanishing sum of squared
  clock increments on fine meshes by uniform continuity.
- `CenteredSquares.lean`: centered-square martingale-difference
  orthogonality and exact fourth-sum identity above.
- `GaussianLaw.lean`: actual conditional characteristic identity from
  the vanishing fourth-order mesh error and a real auxiliary error
  parameter tending to zero.
- `ConditionalLaw.lean`: uniqueness of characteristic functions for
  finite measures yields literal restricted Gaussian law,
  unconditional law, and native filtration independence. These
  intermediate law theorems assume vanishing fourth mesh error; the
  final MeanSquare theorem derives that input.
- `MeanSquare.lean`: L² integrability of squared-increment sums,
  mean-square deterministic convergence implies mean-absolute
  convergence, the total fourth-order error tends to zero, and final
  combined `levy_deterministic_clock`.

No assumption of a characteristic function, Gaussianity, independent
increments, conditional variance or stochastic integral is used.
The conditional variance is derived from the partition limit and
martingale orthogonality. It is the increment formulation of the
usual compensated-square martingale condition.

## Classical reference and existing formalization

I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*,
Theorem 3.3.16 (Lévy martingale characterization). See also B. Fehrman,
[Stochastic Differential Equations](https://www.math.lsu.edu/~fehrman/SDENotes.pdf),
§3.2 (Lévy's characterization) and §3.3 (time change).
G. Lowther, [Lévy’s Characterization of Brownian Motion](https://almostsuremath.com/2010/04/13/levys-characterization-of-brownian-motion/),
Theorem 3, gives the classical deterministic continuous covariance
version; the present result is the scalar regular partition-moment
criterion for its conditional increment law.
The finite-partition proof here is specialized to the above stronger
moment and mean-square partition hypotheses; it uses the standard conditional characteristic
function characterization of the resulting Gaussian increments.

Pinned Mathlib provides genuine `Martingale`, `Filtration`,
conditional expectation (including pull-out), Gaussian measure,
`charFun`, and `Measure.ext_of_charFun` and independence predicates.
It does not provide this deterministic-quadratic-variation martingale
characterization in the pinned Probability tree. We use those native
APIs without duplicate probability structures or external dependencies.
The existing Core does not contain this characterization.

Closest external formalizations (public source descriptions and displayed
theorem types checked 2026-12-31; not independently rebuilt):
* [Degenne et al., *Formalization of Brownian motion in Lean*](https://arxiv.org/abs/2511.20118)
  and the [BrownianMotion project](https://github.com/RemyDegenne/brownian-motion)
  construct Brownian paths and develop stochastic integration. The
  construction of a Brownian process with Gaussian laws is distinct
  from deriving those laws from a martingale and its deterministic
  partition variation. The native pinned Mathlib Brownian-motion
  definitions already give the former.
* [MathFinLib's Lévy characterization](https://formal-applied-math.github.io/mathfinlib/landmarks.html)
  (`MathFinLib.LevyCharacterization.isFilteredPreBrownian_of_localMartingale`
  and `isBrownianReal_of_isLocalBracket`) states the classical
  continuous local-martingale specialization for clock t on
  nonnegative time. In contrast, this Core chapter works directly
  with Mathlib and literal mean-square deterministic partitions,
  a general continuous deterministic clock on a real interval, and
  the L⁴ coordinate assumption above. It derives conditional
  restricted-measure laws without an external local-bracket or
  stochastic-integral infrastructure. We do not claim priority
  for the theorem or a stronger result than MathFinLib.

* [TauCeti #72936](https://github.com/TauCetiProject/TauCeti/pull/72936)
  reports scalar and vector continuous local-martingale versions with
  unit clock and compensated-square conditions, including independence
  from the filtration. The PR's stated scope and theorem descriptions
  were checked, not independently rebuilt. We use the regular
  finite-partition route with an arbitrary continuous deterministic
  clock and explicit mean-square convergence, not its local-martingale
  infrastructure.

No external source code or dependency is used.
