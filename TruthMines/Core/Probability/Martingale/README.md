# Regular continuous-time martingales and deterministic quadratic variation

This directory gives a regular deterministic-clock specialization of
Lévy's characterization of Brownian motion. It does not construct the
quadratic variation of a general continuous local martingale and does
not claim the full local-martingale theorem.

## Main theorem

Let `M : ℝ → Ω → ℝ` be a real Mathlib `Martingale M F μ` under a
probability measure, with fourth integrable moments at each time.
Fix a bounded real time interval [a,b], a nondecreasing Lipschitz clock
v on that interval, and a constant C such that every increment
within the interval satisfies
$$
  \mathbf E[(M_t-M_s)^4]\leq C(t-s)^2.
$$
For all s≤t in the interval suppose that the literal squared increment
sum on the uniform partitions of [s,t] converges in mean square to
v(t)−v(s). The theorem `levy_deterministic_clock` proves for **every**
event A of the original past sigma-algebra F_s that
$$
  (M_t-M_s)_*(\mu|_A)
  =\mu(A)\,\mathcal N(0,v(t)-v(s)).
$$
It also proves Mathlib's `Indep` between the past filtration and the
increment sigma-algebra. The unconditional increment law is therefore
Gaussian, including the variance-zero Dirac case. The clock need not
be strictly increasing and the result does not depend on the initial
martingale value. These are conditional independent increments of the
actual process, not a substitute distribution or a moment-only proxy.

The stronger L⁴, mean-square deterministic variation, Lipschitz clock
and fourth-increment hypotheses are explicit. The classical real
continuous-local-martingale theorem needs less regularity; the present
proof relies on the stronger conditions instead of building an Itô
integral or a general stochastic quadratic variation.

## Proof modules

- `QuadraticVariation.lean`: actual process increments and uniform
  partition; martingale conditional first moment; set-integral
  Pythagoras over every event in the original past; genuine
  mean-absolute limit implies conditional second moment.
- `CharacteristicFunction.lean`: global imaginary-axis cubic Taylor
  remainder and real Gaussian exponential step remainder; real
  conditional expectation pulled through a bounded adapted complex
  test function.
- `Levy.lean`: one-step conditional characteristic-function estimate
  for arbitrary bounded complex past multiplier.
- `PartitionLimit.lean`: telescoping on a finite partition, exact
  clock and mesh sums; cubic increment errors controlled by the
  second and fourth moments.
- `GaussianLaw.lean`: the actual conditional characteristic identity
  from the fine-partition limit and then the auxiliary error parameter
  tending to zero.
- `ConditionalLaw.lean`: uniqueness of characteristic functions for
  finite measures yields the literal restricted Gaussian law, the
  unconditional law, and native filtration independence.
- `MeanSquare.lean`: actual L² integrability of squared-increment
  sums, mean-square deterministic convergence implies mean-absolute
  convergence, and the final combined `levy_deterministic_clock`.

No assumption of the characteristic function, Gaussianity, independent
increments, conditional variance or a stochastic integral is used.
The conditional variance is derived from the deterministic partition
limit using martingale orthogonality.

## Classical reference and existing formalization

I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*,
Theorem 3.3.16 (Lévy martingale characterization). See also B. Fehrman,
[Stochastic Differential Equations](https://www.math.lsu.edu/~fehrman/SDENotes.pdf),
§3.2 (Lévy's characterization) and §3.3 (time change).
The finite-partition proof here is specialized to the above stronger
moment hypotheses; it uses the standard conditional characteristic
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
  a general Lipschitz deterministic clock on a real interval, and
  the stronger fourth-moment assumptions above. It derives conditional
  restricted-measure laws without an external local-bracket or
  stochastic-integral infrastructure. We do not claim priority
  for the theorem or a stronger result than MathFinLib.

No code or dependency from these external Apache-2.0 projects is used.
