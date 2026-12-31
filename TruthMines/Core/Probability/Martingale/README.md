# Regular continuous-time martingales and deterministic quadratic variation

This directory gives a regular deterministic-clock specialization of
Lévy's characterization of Brownian motion. It does not construct the
quadratic variation of a general continuous local martingale and does
not claim the full local-martingale theorem.

## Main theorem: the compensated-square martingale criterion

Let `M : ℝ → Ω → ℝ` be a real Mathlib `Martingale M F μ` under a
probability measure, with L⁴ coordinates at every real time. Suppose
`M² − v` is also a native martingale, for a deterministic clock v
continuous on a bounded interval [a,b]. Assume almost every original
sample path is continuous on [a,b] and admits a common random envelope
|G| on that interval with G in L⁴. This envelope is an explicit
regularity assumption, not a bound by a deterministic constant.

The theorem `levy_of_compensated_square` derives conditional second
moments, literal mean-square convergence of uniform squared-increment
sums on every subinterval to the clock increment, and the conditional
Gaussian law and independence below. In particular it does not assume
partition convergence or a bound on individual fourth-order mesh
increments. The proof uses compact uniform continuity of each sample
path, the L⁴ envelope, and a centered-square martingale difference
estimate instead of stochastic integration.

## Independent partition criterion

The reusable theorem `levy_deterministic_clock` starts directly with
mean-square convergence of the uniform squared-increment sums to
v(t)−v(s) on every subinterval; actual squared-error integrability is
part of this predicate. Both main theorems prove for every event A in the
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
not a substitute distribution or a moment-only proxy. The classical continuous-local-martingale theorem is more general.
The compensated-square criterion assumes path continuity and an L⁴
envelope; the independent partition criterion assumes actual
mean-square variation and need not assume path continuity. Neither
constructs a continuous modification or proves a general Doob maximal
inequality or localization theorem. Clock continuity is essential: a fair random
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
- `CompensatedSquare.lean`: native conditional variance from the
  compensating martingale `M² − v`; dominated convergence of the
  maximal absolute grid increment to zero in L⁴; finite Young’s
  inequality and the centered-square identity imply genuine L²
  convergence of the quadratic variation. The theorem
  `meanSquareQV_of_compensated` supplies the earlier partition
  criterion and closes `levy_of_compensated_square`.

No assumption of a characteristic function, Gaussianity, independent
increments, conditional variance or stochastic integral is used.
The conditional variance is derived either from the compensated-square
martingale hypothesis or from the partition limit and martingale
orthogonality.

## Classical reference and existing formalization

I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*,
Theorem 3.3.16 (Lévy martingale characterization). See also B. Fehrman,
[Stochastic Differential Equations](https://www.math.lsu.edu/~fehrman/SDENotes.pdf),
§3.2 (Lévy's characterization) and §3.3 (time change).
G. Lowther, [Lévy’s Characterization of Brownian Motion](https://almostsuremath.com/2010/04/13/levys-characterization-of-brownian-motion/),
Theorem 3, gives the classical deterministic continuous covariance
version. The present theorem proves its scalar deterministic-clock
regular case with L⁴ coordinates and an L⁴ path envelope, using the
standard compensated-square martingale premise. Its independent
partition-moment criterion also derives the same conditional law.
The proof here does not assume that the standard compensating
martingale has an externally constructed local bracket, and does not
claim the unrestricted local-martingale statement.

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
  with Mathlib, a general continuous deterministic clock on a real
  interval, and the explicit regular L⁴ hypotheses above. It derives
  literal mean-square deterministic partition convergence from the
  compensated-square martingale. It derives conditional
  restricted-measure laws without an external local-bracket or
  stochastic-integral infrastructure. We do not claim priority
  for the theorem or a stronger result than MathFinLib.

* [TauCeti #72936](https://github.com/TauCetiProject/TauCeti/pull/72936)
  reports scalar and vector continuous local-martingale versions with
  unit clock and compensated-square conditions, including independence
  from the filtration. The PR's stated scope and theorem descriptions
  were checked, not independently rebuilt. We use the regular
  finite-partition route with an arbitrary continuous deterministic
  clock and a fourth-integrable path envelope rather than its
  local-martingale infrastructure.

No external source code or dependency is used.
