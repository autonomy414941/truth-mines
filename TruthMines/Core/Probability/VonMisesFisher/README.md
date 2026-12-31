# Sharp Poincaré inequalities on round spheres and their exponential tilts

For ambient Euclidean dimension n ≥ 2,
`uniformSphere_poincare` proves the sharp round-sphere variance bound
with constant `1/(n-1)`. For n ≥ 3, `vmf_poincare` proves
that the same constant works for the native von Mises–Fisher law
`vmf n b` at **every** vector tilt b. The test is the restriction
of an ambient continuously differentiable function to the actual
round unit sphere. Its energy `roundGradientSq` is the squared norm
of its orthogonal tangential gradient on the sphere, extended
nonnegatively to the ambient Euclidean space.
`vmf_poincare_equality` and `vmf_poincare_optimal` prove that the
constant is best possible uniformly over tilts: at zero tilt a unit
coordinate has variance `1/n` and Dirichlet energy `(n-1)/n`.
The n = 4 instance is obtained by direct application of the general
theorem. Its metric is the unit round sphere; the Hilbert–Schmidt
normalization in Eriksson's Eq. (4) rescales the gap. In `Core/MeasureTheory/GaugeTheory/SU2WilsonHeatBath/DirectionalLaw.lean`, the existing
`su2_vmf_map_sphereCoordinate` maps
the actual SU(2) single-link law into the very same native vMF measure.
No separate SU(2) theorem or metric-isometry claim is needed.

## Canonical source and proof

The unweighted statement is the classical sharp spherical Poincaré
inequality (the round-sphere case of the Lichnerowicz spectral-gap
theorem). See Michel Ledoux, *The Geometry of Markov Diffusion
Generators*, Ann. Fac. Sci. Toulouse 9 (2000), 305–366,
[Eq. (1.18)](https://www.numdam.org/item/AFST_2000_6_9_2_305_0.pdf#page=19),
and Bakry–Gentil–Ledoux, *Analysis and Geometry of Markov Diffusion
Operators*, Springer 2014, Chapter 4. The actual Lean statement is
`uniformSphere_poincare`; optimality is proved directly in
`uniformSphere_poincare_equality` and `uniformSphere_poincare_optimal`,
using the existing identity `vmf_zero`.

The normalized vMF law and its spectral gap are considered by
Degond–Frouvelle–Liu, *Macroscopic limits and phase transition in a
system of self-propelled particles*, J. Nonlinear Sci. 23 (2013),
[arXiv:1109.2404](https://arxiv.org/abs/1109.2404), Eq. (3.9) and
Proposition 6.1 of the arXiv version. The precise uniform quantitative
bound is treated by the positive comparison method in
[*The Yang–Mills Mass Gap from One Bound at One Scale*, v1](https://www.preprints.org/manuscript/202611.1282/v1),
Lemma A1 and Appendices D.1–D.2; see also
[Eriksson, Theorem 2.1(a), fixed v1](https://airr.science/papers/ARR-2026-5P1FFB1NXD9KZSD7/versions/v1/).
Related weighted spherical and radial estimates are discussed in
[Li–Ma–Zhang (2021)](https://doi.org/10.1016/j.spl.2020.108963).
The 2026 quantitative-bound works are preprints, not the source of the classical
unweighted theorem. This development uses the same Barta positive
ground-state comparison but a direct real interval proof without
spectral decompositions or regularity assertions about eigenfunctions.

For an axial parameter, the actual polar law has density
`sin(θ)^d exp(κ cos(θ))`. The comparison function
`sin(θ) exp(-c κ cos(θ))`, where `c=(p+1)/(d+3)`, yields the
gap `d+1` for the angular component (`p=0`) and the differentiated
radial operator (`p=1`). A weighted primitive constructs the inverse
radial derivative explicitly; its sine-order endpoint bounds permit
integration by parts and a nonnegative-square argument. The angular
induction begins with the classical circle Wirtinger inequality using
Mathlib's Fourier/Parseval identities. The exact sphere disintegration,
native projected-gradient energy identity and conditional variance
decomposition prove the induction in every dimension. Orthogonal
invariance then covers every vector tilt. The hypotheses of the Lean statements are global ambient C¹, not
local-neighborhood C¹ or Sobolev regularity. The restriction n ≥ 3 for
arbitrary tilts belongs to this polar argument; no tilted-circle
estimate is asserted.

## Existing formalizations and scope

The native `uniformSphere`, `vmf`, orthogonal action, normalized Haar
measure, scalar partition, cap-volume geometry and zero-tilt linear
covariance are reused from Core. The existing
`YauMinimalHypersurfaceEigenvalue.SphericalPoincareHierarchy.circle_poincare_mean_zero`
and `InductiveSphericalPoincare.sphere_poincare_first` concern custom
continuous integrals, coordinate partial-derivative data and an
everywhere-periodic circle function; our proof uses Mathlib interval
and Bochner integrals, native Euclidean derivatives and genuine
probability measures (including endpoint-only periodicity for the
circle). The previously verified unweighted theorem is not claimed as
mathematically novel; the new native proof is needed in the same
polar/weighted induction, with no Core dependency on Results.

This package formalizes already established probability and geometric
analysis. It does not assert monotonicity or pointwise strict
improvement of the tilt-dependent gap, an interacting lattice
spectral gap, a Dobrushin forest bound, or a continuum Yang–Mills mass-gap
resolution.
