# Directional statistics: the von Mises–Fisher law

The canonical probability law in every ambient dimension p ≥ 2 uses
the normalized Euclidean surface measure on S^(p−1), tilted by exp(t⟨V,x⟩)
for ‖V‖=1. See Mardia–Jupp, *Directional Statistics*, [Chapter 9, pp. 159–192,
§9.3.2 (von Mises–Fisher family), §9.6 (moments and limiting
distributions)](https://doi.org/10.1002/9780470316979.ch9), and the exact
equation-level account in [Kitagawa–Rowley, Proposition 2.1,
Eqs. (4), (7)–(10)](https://arxiv.org/pdf/2202.05192#page=6).
The exponential-family differentiation is the classical theorem in
[Wainwright–Jordan, Proposition 3.1](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf).
The real-order modified Bessel function uses the power series
[DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2).

* `TruthMines.Core.Probability.VonMisesFisher` uses the actual
  normalized surface probability and orthogonal invariance from the shared
  `SphereMeasure` module,
  and proves the radial partition, mean, and full bilinear covariance
  formulas by the native log-moment-generating function.
  The exact covariance trace implies the dimension-dependent Riccati
  and partition ODEs, and hence a recurrence for every axial moment.
* `TruthMines.Core.Probability.VonMisesFisherBessel` uses the standard
  real-order Bessel power series, the exact even moments, and absolute
  convergence under the sphere integral. For ν=p/2−1, t>0,
  R=I_(ν+1)(t)/I_ν(t), the integral relative to uniform sphere
  probability is Γ(p/2)(2/t)^ν I_ν(t). Relative to the ordinary sphere
  surface measure it is (2π)^(p/2) I_ν(t) / t^ν.
  The canonical bilinear covariance is
  (R/t)⟨A,B⟩ + (1−pR/t−R²)⟨V,A⟩⟨V,B⟩.
  At zero concentration the mean is zero and the covariance is ⟨A,B⟩/p.
* [SphereMeasure](../MeasureTheory/SphereMeasure.lean) is the neutral
  home of the existing generic sphere action and surface invariance,
  shared with the Boltzmann collision symmetry and normalized sphere
  probabilities.
* [ModifiedBessel](../Analysis/ModifiedBessel.lean) is the real-order
  absolutely convergent series. The existing angular-modified-Bessel
  expansion supplies its exact compatibility for every natural order
  and every real argument in
  [BesselLaurent](../MeasureTheory/GaugeTheory/SUNWilsonCharacter/BesselLaurent.lean).
* The theorem `vmf_eq_surface_density` states the textbook density
  relative to ordinary surface measure. The native Euclidean
  `covarianceBilin` and true vector mean are given by
  `vmf_vector_mean_covariance` and the uniform endpoint.

The physical application to exact Wilson updates is documented in
[SU2WilsonHeatBath](../MeasureTheory/GaugeTheory/SU2WilsonHeatBath/README.md).

The independent real-order series is needed because the pinned Mathlib
version has Bessel J but not Bessel I. The proposed [Mathlib PR 46596](https://github.com/leanprover-community/mathlib4/pull/46596)
adds a complex-order I API and was still open when checked on 2026-12-27;
this development does not depend on or copy that proposal. The existing
[oscillatory spherical average](../Geometry/SphericalRotationalAverage.lean)
is the Fourier counterpart of the real exponential partition, not a
substitute for the actual tilted measure.

* `TruthMines.Core.Probability.VonMisesFisher.Poincare` develops the
  sharp round-sphere Poincare inequality in every ambient dimension
  at least two and the uniform von Mises–Fisher bound in ambient
  dimensions at least three, with the true projected-gradient energy
  and exact zero-tilt optimality.
