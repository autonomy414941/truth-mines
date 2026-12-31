# Log-concavity and variance inequalities

This directory formalizes the finite-dimensional Prékopa–Leindler integral
inequality and the constant-positive-curvature case of the Brascamp–Lieb
variance inequality.

## Mathematical scope

* `Real.lean`: construct increasing rearrangement of two strictly positive
  continuous probability densities using their cumulative integrals, prove
  its exact derivative, and deduce the one-dimensional Prékopa–Leindler
  inequality by weighted arithmetic–geometric mean.
* `FiniteDimensional.lean`: genuine product Lebesgue measure, Fubini induction,
  and removal of the intermediate Gaussian domination by dominated
  convergence. `prekopaLeindler_fin` applies to arbitrary strictly positive
  continuous integrable input densities and a nonnegative continuous
  integrable majorant, with all interpolation weights in the open simplex.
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
  constant, giving `brascampLieb_uniform_normalized` without a separate
  probability-normalization hypothesis.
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

The last inequality is the fixed positive-definite stiffness version;
in orthonormal coordinates its dual quadratic form is
$\nabla f^T (A^T A)^{-1}\nabla f$. It is useful, for example, for a
nonlinear, linear-subtracted score on the finite-dimensional transverse
subspace of a massive gauge-field model. It does **not** assert the
variable-pointwise inverse-Hessian Brascamp–Lieb inequality or a
logarithmic Sobolev inequality. No infinite-volume or physical screening
claim is made here. The Prékopa–Leindler theorem is stated in the strictly
positive continuous-input form, not the full arbitrary-measurable form.

## Classical sources

* H. J. Brascamp and E. H. Lieb, “On extensions of the Brunn–Minkowski and
  Prékopa–Leindler theorems, including inequalities for log concave
  functions, and with an application to the diffusion equation,”
  *Journal of Functional Analysis* **22** (1976), 366–389,
  [doi:10.1016/0022-1236(76)90004-5](https://doi.org/10.1016/0022-1236(76)90004-5),
  (classical Prékopa–Leindler and variance inequalities).
* S. G. Bobkov and M. Ledoux, “From Brunn–Minkowski to Brascamp–Lieb and
  to logarithmic Sobolev inequalities,” *Geometric and Functional
  Analysis* **10** (2000), 1028–1052,
  [doi:10.1007/PL00001645](https://doi.org/10.1007/PL00001645),
  [author copy](https://www.math.univ-toulouse.fr/~ledoux/BrunnMinkowski.pdf),
  (1.1) (Prékopa–Leindler), (1.6) (uniform-curvature variance),
  §2, Proposition 2.1 and its interpolation argument (2.1–2.4);
  §3, (3.1), uniform quadratic convexity.
  The constant-curvature specialization here uses symmetric tilts and
  the elementary quadratic remainder bound.

This is classical foundation mathematics, not a new external result.
The proofs use Mathlib's Fréchet derivatives, strong convexity, real
integrals, probability variance and cumulants, and Lebesgue measure
change of variables directly.
