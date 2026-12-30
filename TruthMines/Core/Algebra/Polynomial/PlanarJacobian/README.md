# Planar Jacobian algebra

The bivariate polynomial and polynomial-Laurent infrastructure shared by
the existing planar Jacobian result packages.

- [Basic](Basic.lean): the native two-variable coefficient, bracket and
  Keller-pair vocabulary on Mathlib's multivariate polynomials.
- [Calculus](Calculus.lean): coordinate, additive, Leibniz, composition
  and power formulae for the polynomial bracket.
- [LaurentDefinitions](LaurentDefinitions.lean): the existing actual additive
  monoid algebra K[x±¹,y], its partial derivations, bracket and weighted
  homogeneous forms, cross-product face endpoints and coordinate shears.
- [LaurentWeightedAlgebra](LaurentWeightedAlgebra.lean): monomial/coefficients,
  derivation and bracket calculus, universal endomorphism chain rule,
  the injective polynomial embedding and extraction, weighted leading-form
  multiplication, Euler and dehomogenization identities, plus the ordered
  bracket endpoint comparison of Guccione–Guccione–Valqui, arXiv:1401.1784v3
  (Remark 1.9, Propositions 1.13 and 2.4, Remark 2.5).
- [CommutatorDefinitions](CommutatorDefinitions.lean): the exact recursively
  iterated Laurent Jacobian commutator.
- [LaurentCentralTheorem](LaurentCentralTheorem.lean): equal-weight commutation,
  Keller algebraic independence, homogeneous Joseph divisibility (Joseph 1975,
  Lemma 2.2), and the integral-exponent GGV central theorem (arXiv:1401.1784v3,
  Lemma 2.2 and Theorem 2.6), including endpoints, polynomial support and
  higher commutators. Directly used by the degree-column result and the original
  Laurent Jacobian result.
- [CoordinateChanges](CoordinateChanges.lean): native exchange of the two
  ordinary polynomial variables, Laurent shears and inversion-shears, their
  coefficient, composition, weight-preservation and Jacobian chain-rule
  identities, directly shared by the existing JacobianF11 and other packages.

The shared univariate core is [Wronskian](../Wronskian.lean), giving scalar
proportionality for zero Wronskians and the Euler–Wronskian UFD divisibility theorem.

The generic algebra uses the original Mathlib-backed types and proof
implementations. Problem-specific polygon regions, the negative-weight sharpness witness, ordinary polynomial specialization,
specific direction obstruction, special coordinate-cut and normal-form corollaries,
and exclusion arguments remain in their respective result packages.
Companion bracket, endpoint and coordinate-change facts without current
cross-package callers remain in their original result namespaces. No new result is claimed by this relocation.
