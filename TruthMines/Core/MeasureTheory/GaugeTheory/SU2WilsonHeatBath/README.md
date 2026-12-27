# Wilson single-link conditional law and the Creutz sampling coordinate

The exact target law of the classical Creutz heat-bath update on the native Wilson measure:
Gattringer–Lang, *Quantum Chromodynamics on the Lattice*, LNP 788 (2010),
[§4.3.1, pp. 85–88, Eqs. (4.33)–(4.42)](https://doi.org/10.1007/978-3-642-01850-3_4);
[Creutz, Phys. Rev. D 21, 2308 (1980)](https://doi.org/10.1103/PhysRevD.21.2308);
[Bazavov–Berg, hep-lat/0503006, Eqs. (3)–(7)](https://arxiv.org/abs/hep-lat/0503006).

* [Staples](Staples.lean): quaternion sum closure including the zero sum,
  and single-link substitution for the actual plaquette holonomy at every
  rank. The canonical source-face set and its cardinality bound ensure
  that at most six staples meet each link. The existing half-trace and
  SU(2) conjugation relation are reused. Two-complex-coordinate quaternion
  calculation helpers remain private.
* [SingleLink](SingleLink.lean): Bazavov–Berg Eq. (3) is the general-rank probability
  measure equality `singleton_blockHeatBathMeasure_eq_staple`.
  `wilsonMeasure_condExp_singleton_staple` identifies its measurable-event
  conditional probability given the exterior, under the real Wilson law;
  `linkStapleMatrix_update_eq_self` verifies that only the exterior is
  used. Bazavov–Berg Eq. (5) is `su2StapleDirection_spec` with explicit
  `su2StapleScale` = √Re det A and `su2StapleDirection` equal to the
  normalized staple, taking identity at zero. Their measurability in
  the exterior sigma-algebra is proved, and
  `su2_singleton_blockHeatBathMeasure_eq_vmf` identifies the true
  normalized density at every real coupling.
* [RadialLaw](RadialLaw.lean): the existing class-angle Haar formula is
  changed to the half-trace coordinate, including both endpoints.
  The actual axial normalizer is I₀(K)−I₂(K), equivalently 2 I₁(K)/K for
  K ≠ 0 and 1 at zero, using the established Bessel coefficients.
  Bazavov–Berg Eq. (7) is stated as a measure pushforward directly on the actual
  Wilson block heat-bath probability in
  `su2_singleton_blockHeatBathMeasure_axial`: on [−1,1] the density is
  (2/π) √(1−u²)exp(Ku)/Z, with K equal to the native coupling times
  the actual exterior staple scale.

* [AngularLaw](AngularLaw.lean): The centred-variable law of Bazavov–Berg Eq. (6) is the full independent
  sampling law, `su2_vmf_independent_angular_axial_measure`. The
  normalized Euclidean sphere measure and the axial probability above
  are separate factors of the product measure. Using the established
  native quaternion ball parametrization, the map
  `(n,u) ↦ su2OfUnitBall (√((1−u)/2) • n)^2 * V` pushes that product
  exactly to the tilted and rotated SU(2) law, with generic rotation
  parameter V. For the physical staple A = s W, the exponent fixes
  the centred variable X = U W and the physical update U = X W⁻¹
  (Gattringer–Lang Eqs. (4.35)–(4.37)); the generic V here is W⁻¹,
  not W. Both the polar measure
  and the square-root change of coordinate are justified on the
  support. At u=-1 the named sampler uses the exact value -I, and
  changing the old open-ball default there has no effect on the law.
  The full configuration-valued transition is the independent sample law
  followed by the single-link update,
  `su2_singleton_blockHeatBathMeasure_full_samples`. The conditional
  Wilson probability of every Borel configuration event is
  `wilsonMeasure_condExp_singleton_full_samples`. Both the scalar and
  vector components in the usual quaternion form are explicit in
  `creutzSample_entries`.

The actual plaquette substitution requires every lattice period to be at least two, so an elementary plaquette has four distinct links. All real couplings are allowed. The theorem identifies the exact probability law; the inverse-CDF or accept/reject algorithm for generating its axial draw is not formalized.

The normalized link and both independent sampling probabilities are
exact; `isProbabilityMeasure_creutzAxial` and
`instIsProbabilityMeasureCreutzAngular` prove the marginal masses.
The existing block heat-bath API (#1798) and Wilson measure are unchanged.
No infinite-volume or continuum mass-gap conclusion is drawn.


## General von Mises–Fisher mean and covariance

The canonical probability law in every ambient dimension p ≥ 2 uses
the normalized Euclidean surface measure on S^(p−1), tilted by exp(t⟨V,x⟩)
for ‖V‖=1. See Mardia–Jupp, *Directional Statistics*, §§9.3, 9.6,
as well as [Kitagawa–Rowley, Proposition 2.1, Eqs. (7)–(10)](https://arxiv.org/pdf/2202.05192#page=6).
The exponential-family differentiation is the classical theorem in
[Wainwright–Jordan, Proposition 3.1](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf).
The real-order modified Bessel function uses the power series
[DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2).

* `TruthMines.Core.Probability.VonMisesFisher` constructs the actual
  normalized surface probability via Mathlib's `Measure.toSphere`,
  proves its invariance under all orthogonal changes of coordinates,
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
* [Covariance](Covariance.lean) applies the general theorem to the
  exact SU(2) singleton heat-bath law. The actual quaternion coordinate
  pushforward of normalized Haar is the uniform sphere measure in
  dimension four; its tilt agrees as an equality of probability
  measures. The matrix observable Re Tr(gA)/2 is the actual Euclidean
  linear statistic, with squared parameter norm Re det A for a
  quaternionic matrix. The two required integer-order Bessel values
  agree with the previously established angular integral convention.
  No separate nonsharp signed-staple lower bounds or flanked-trace
  estimates are included here.

All statements concern probability laws and their exact moments, not
the existence of an infinite-volume or continuum mass gap.
