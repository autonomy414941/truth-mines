# Log-concavity, variance, and logarithmic Sobolev inequalities

This directory formalizes the finite-dimensional Prékopa–Leindler integral
inequality and the constant-positive-curvature case of the Brascamp–Lieb
variance inequality, together with the uniform-curvature logarithmic Sobolev
inequality (compactly supported C² square tests and exponential tests
with bounded Lipschitz derivative of the log-observable) and Herbst
concentration for differentiable observables with bounded Lipschitz
derivative.

## Mathematical scope

* `Real.lean`: construct increasing rearrangement of two strictly positive
  continuous probability densities using their cumulative integrals, prove
  its exact derivative, and deduce the one-dimensional Prékopa–Leindler
  inequality by weighted arithmetic–geometric mean.
* `FiniteDimensional.lean`: genuine product Lebesgue measure, Fubini induction,
  approximation of nonnegative inputs by positive ones under the same
  Gaussian envelope, and removal of the intermediate Gaussian domination
  by dominated convergence. `prekopaLeindler_fin` applies to arbitrary
  nonnegative continuous integrable inputs and majorant, with all
  interpolation weights in the open simplex.
* `Euclidean.lean`: `prekopaLeindler` transports the theorem by the canonical
  measure-preserving orthonormal coordinates of any finite-dimensional real
  inner-product space.
* `Variance.lean`: the midpoint interpolation argument with Lipschitz
  Fréchet derivative, followed by the actual cumulant-generating function
  limit and its variance derivative. `strongLogConcave_variance` proves
  the uniform-curvature Poincaré bound for a nonlinear test function.
* `Coercivity.lean`: the supporting quadratic bound and Gaussian
  integrability of exponential tilts remove the moment hypothesis for
  differentiable tests with bounded derivative.
* `Hessian.lean`: the actual operator Hessian lower bound implies strong
  convexity; `brascampLieb_uniform` applies to twice continuously
  differentiable potential and test, with bounded first and second
  test derivatives.
* `Normalized.lean`: positivity and finiteness of the true normalizing
  constant, the identity relating Mathlib's canonical `volume.tilted`
  to the shifted potential, and `brascampLieb_uniform_normalized` without
  a separate probability-normalization hypothesis.
* `LinearMetric.lean`: the exact linear-change-of-variables formula,
  including the determinant in the Boltzmann law, and
  `brascampLieb_uniform_metric`. If an invertible real continuous linear
  map $A$ satisfies
  $$
    D^2 V(x)[v,v]\geq \rho\|Av\|^2,\qquad \rho>0,
  $$
  then for the actual normalized law $d\mu=Z^{-1}e^{-V}\,dx$,
  $$
    \operatorname{Var}_\mu(f)\leq
      \frac1\rho\int\|Df(x)\circ A^{-1}\|^2\,d\mu.
  $$
  The test $f$ is $C^2$ with bounded first and second derivatives;
  the potential is $C^2$. No assumed variance estimate, generator
  solvability, or exponential moment premise enters the conclusion.

* `GaussianEquality.lean`: the quadratic tilt on the real line is
  Mathlib's real Gaussian of reciprocal curvature. The identity test
  achieves equality, so the universal coefficient cannot be reduced.

* `LogSobolev.lean`: asymmetric Prékopa–Leindler interpolation and
  the first derivative of the actual normalized tilted cumulant,
  proving `logSobolev_exp_normalized`:
  $$
    \mathrm{Ent}_\mu(e^f) \leq \frac{1}{2\rho}
      \int e^f\|Df\|^2\,d\mu.
  $$
  The potential is continuous, strongly convex with positive constant
  $\rho$, and differentiable at zero. The log-observable $f$ is
  differentiable with globally bounded, Lipschitz derivative; the derivative
  of $e^f$ need not be bounded. All needed
  moments of its exponential tilts follow from quadratic coercivity.
  Logarithmic regularization of a compactly supported $C^2$ function
  gives the standard square-test form `logSobolev_normalized`:
  $$
    \mathrm{Ent}_\mu(g^2) \leq \frac{2}{\rho}
      \int \|Dg\|^2\,d\mu.
  $$
  The proof allows zeros of $g$ through continuity of $s\log s$
  and dominated convergence. There is no assumed entropy estimate,
  diffusion semigroup, or PDE solvability.
* `Herbst.lean`: integrate the log-Sobolev cumulant differential
  inequality from zero. `herbst_subgaussian` gives Mathlib's
  `HasSubgaussianMGF` for the centered nonlinear observable under
  the actual Gibbs law; when $\|Df\|\le M$ its variance proxy is
  $M^2/\rho$. All real exponential moments are part of the conclusion.
  Mathlib's existing subgaussian tail lemmas apply directly. The
  regularity of $f$ is as above, not a claim
  for every measurable or Lipschitz observable.

The variance inequality above is the fixed positive-definite stiffness version;
in orthonormal coordinates its dual quadratic form is
$\nabla f^T (A^T A)^{-1}\nabla f$. The required global first- and second-derivative bounds must be
established independently. The result does **not** assert the
variable-pointwise inverse-Hessian Brascamp–Lieb inequality. No infinite-volume claim is made here. The Prékopa–Leindler theorem is stated for nonnegative continuous
integrable functions, not the full arbitrary-measurable form.

## Classical sources

* H. J. Brascamp and E. H. Lieb, “On extensions of the Brunn–Minkowski and
  Prékopa–Leindler theorems, including inequalities for log concave
  functions, and with an application to the diffusion equation,”
  *Journal of Functional Analysis* **22** (1976), 366–389,
  [doi:10.1016/0022-1236(76)90004-5](https://doi.org/10.1016/0022-1236(76)90004-5),
  Theorem 3.3 (zero power-mean parameter, the Prékopa–Leindler case)
  and Theorem 4.1, (4.5) (variance inequality), which is specialized
  here to a uniform positive-definite curvature bound.
* S. G. Bobkov and M. Ledoux, “From Brunn–Minkowski to Brascamp–Lieb and
  to logarithmic Sobolev inequalities,” *Geometric and Functional
  Analysis* **10** (2000), 1028–1052,
  [doi:10.1007/PL00001645](https://doi.org/10.1007/PL00001645),
  [author copy](https://www.math.univ-toulouse.fr/~ledoux/BrunnMinkowski.pdf),
  (1.1) (Prékopa–Leindler), (1.6) (uniform-curvature variance),
  §2, Proposition 2.1 and its interpolation argument (2.1–2.4);
  §3, Proposition 3.1 and (3.1–3.3) (logarithmic Sobolev),
  and (1.7); §4, Corollary 4.1 ($p=2$), for Herbst. The preceding
  calculation in §3 gives $1/(2\rho)$ in the exponential form (the final
  display omits the curvature denominator). The constant-curvature variance proof uses symmetric
  tilts, while the logarithmic Sobolev proof uses asymmetric tilts;
  both employ the elementary quadratic remainder bound.

## Existing formalizations and scope

* In this repository, [Quantization/Line.lean](../../../Results/Quantization/Line.lean)
  (`line_marginal`) already proves one-dimensional Prékopa–Leindler in
  logarithmic form, including endpoint weights and strictness; its
  [Tail.lean](../../../Results/Quantization/Tail.lean) (`line_transport`)
  supplies a decreasing tail quantile. The one-dimensional Core proof
  independently uses an increasing rearrangement between two entire
  probability densities and its derivative, in order to construct the
  higher-dimensional Lebesgue theorem without importing a Result.
  [Quantization/Prekopa.lean](../../../Results/Quantization/Prekopa.lean)
  (`gaussian_marginal`) is a Gaussian marginal theorem with bounded
  weights, not the arbitrary continuous Lebesgue integral theorem or
  the variance inequality proved here. The existing Quantization
  definitions and proofs are unchanged.
* [hojonathanho/isoperimetric](https://github.com/hojonathanho/isoperimetric)
  (public repository, Apache-2.0) states a more general measurable ENNReal
  Prékopa–Leindler theorem in rescaled coordinates, as well as
  Brunn–Minkowski and isoperimetry. Its published theorem statement was
  inspected on 2026-12-31, not independently rebuilt. No source or
  dependency from that repository is used.
* [mrdouglasny/markov-semigroups](https://github.com/mrdouglasny/markov-semigroups)
  (Apache-2.0) describes a variable-Hessian Brascamp–Lieb theorem and
  uniform-curvature corollary based on two analytical axioms (resolvent
  integration by parts and integrated Bochner identity). The project
  README was checked on 2026-12-31; its kernel proof was not independently
  audited. The same README describes an abstract Bakry–Émery criterion
  and a Herbst concentration conclusion using a textbook axiom. This
  directory's finite-dimensional logarithmic Sobolev and Herbst
  arguments use neither the external sources nor their axioms. This chapter instead proves the fixed-metric result directly
  by the integral inequality and cumulant limit without those axioms.
* [YuanheZ/lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory)
  (Apache-2.0) lists Gaussian and Bernoulli log-Sobolev results and
  Gaussian Lipschitz concentration, including `gaussian_logSobolev_W12_pi`
  and `gaussian_lipschitz_concentration`. Its README was checked on
  2026-12-31, not independently rebuilt. Those Gaussian/discrete laws
  differ from the general strongly convex potential here; no external
  code or dependency is used.
* Mathlib's `Measure.tilted` is used directly by the normalized headline
  theorems, including its probability normalization theorem. No alternate
  normalized tilt definition is introduced. The intermediate
  `expPotentialMeasure` results concern the raw Boltzmann density under
  an explicit probability-normalization premise.
* The positive-input real-line declaration `prekopaLeindler_real` is
  the transport step. For nonnegative continuous integrable real-line
  inputs, specialize the general `prekopaLeindler` to the real line.
  The Gaussian equality test is the admissible quadratic potential
  $V(x)=\rho x^2/2$ and identity observable (first derivative $1$,
  second derivative $0$).

This is classical foundation mathematics, not a new external result.
The proofs use Mathlib's Fréchet derivatives, strong convexity, real
integrals, probability variance and cumulants, and Lebesgue measure
change of variables directly.
