# Stationary spectral objects and strong convergence

Source: Jean-Louis Verdier, *Des catégories dérivées des catégories
abéliennes*, Astérisque 239 (1996), II, §4.4, Definition 4.4.2 and
Theorem 4.4.3, p. 155.
[Original monograph](https://www.numdam.org/item/AST_1996__239__R1_0/).

These modules prove the stationary convergence theorem in an arbitrary
abelian category for the native spectral object over extended integers.
The interval object H^n(a,b) is the value of its actual functor H^n
on the arrow a → b. The spectral term E^n(a,b,c,d) is the native
homology of the successive connecting maps, not a new construction
with assumed convergence.

## Source theorem and interface

- Definition 4.4.2: SpectralStationary means that in each degree n
  there are integer bounds u and v such that all intervals
  u ≤ a ≤ b or a ≤ b ≤ v have zero H^n(a,b).
- Theorem 4.4.3(a): spectralAbutmentFiltration is the increasing
  image-subobject filtration of H^n(-∞,+∞). The theorem
  spectralStationaryFiltration_finite proves that its lower stage is
  zero and its upper stage is the entire actual abutment.
- Theorem 4.4.3(b): spectralDifferential_zero_of_left_interval and
  spectralDifferential_zero_of_right_interval prove vanishing of the
  actual spectral differential when its intermediate interval object
  is zero. spectralStationarySequence_d_zero applies to every native
  spectral-sequence data instance and uses the adjacent-degree
  stationary bound for outgoing or incoming differentials.
- Theorem 4.4.3(c): spectralPageEndpointMap_isIso proves the endpoint
  comparison is an isomorphism under the relevant adjacent-degree
  interval vanishings. spectralPageLimitIso_natural proves coherence
  of the actual comparison maps. spectralStationaryPageGradedIso
  canonically identifies each sufficiently late term with the graded
  quotient, computed as the cokernel of the actual filtration
  inclusion.
- spectralStationaryE₂Converges applies the criterion to the native
  E₂ cohomological spectral sequence on integer bidegrees. For each
  bidegree the page terms are eventually the true graded abutment
  and both incoming and outgoing differentials vanish.
- spectralFirstQuadrantPageGradedIso specializes to the native
  first-quadrant sequence on natural-number bidegrees with explicit
  sufficient bound r ≥ max(p,q)+2. spectralFirstQuadrantFiltration_bounds
  gives the zero and full stages 0 and n+1; the two theorems
  spectralFirstQuadrantPage_d_out_zero and
  spectralFirstQuadrantPage_d_in_zero prove the corresponding
  differential vanishing.

## Proof organization

SpectralObjectIntervals uses the native three-term exact sequences
and map functoriality to identify E^n(a,b,c,d) with the categorical
image of H^n(a,c) → H^n(b,d). SpectralObjectFiltration constructs
the image filtration and proves the quotient complex exact by
exactness up to refinements; the resulting cokernel is the limiting
spectral term. SpectralObjectConvergence applies the adjacent-degree
zero-object criteria and compares actual spectral homology maps.
SpectralObjectPagesConvergence handles the genuine differential
factorizations and the page-index formulas for the existing
cohomological spectral sequences.

The native spectral-object construction, its exactness, page-data
construction, and first-quadrant instances already exist in
Mathlib.Algebra.Homology.SpectralObject. The new mathematical
content is the stationary convergence theorem and its graded
abutment and differential identifications. The theorem does not
construct Leray, Hochschild–Serre, or another particular spectral
object; it supplies their convergence theorem once the actual
spectral object and its stationary condition have been constructed.
