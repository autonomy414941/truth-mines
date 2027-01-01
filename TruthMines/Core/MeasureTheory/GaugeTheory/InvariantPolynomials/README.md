# Second gauge-prolongation jets and first-order Utiyama reduction

This is the formal standard-fiber construction of Kolář–Michor–Slovák,
*Natural Operations in Differential Geometry* (Springer, 1993),
[§52.1–52.4, pp. 399–401](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=403),
especially Proposition 52.3. See also [§13.1](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=130)
for invertible jet groups and [§28.1, p. 233](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=236)
for orbit descent. All constructions permit arbitrary finite coordinate dimension.

## The group and its action

* [CoordinateSecondJet](CoordinateSecondJet.lean): an invertible
  linear first derivative and a symmetric bilinear Hessian. The genuine
  second-order chain composition and its inverse give a group, taken
  in the opposite composition order so that pullback is a left action.
* [ConnectionFirstJet](ConnectionFirstJet.lean) and
  [GaugeJetKernel](GaugeJetKernel.lean): the actual coefficient and
  first derivative `(A,D)`, the logarithmic identity-gauge two-jet
  `(η,ζ)`, and its BCH multiplication and inverse. The proved
  `MulAction` has the inhomogeneous transformation
  `A'_i = A_i - η_i` and
  `D'_{ij} = D_{ij} + [η_i,A_j] - [η_i,η_j]/2 - ζ_{ij}`.
  Its value on any connection jet determines the gauge jet.
* [JetCoordinateAction](JetCoordinateAction.lean): the standard-basis
  Taylor coefficients are interpreted through Mathlib's linear basis
  equivalence, the coordinate pullback obeys composition, and
  `coordinateJetPullback_gaugeFirstJetAct` proves the exact compatibility
  with the inhomogeneous gauge action. In particular
  `coordinateGaugeAction` is an automorphism action of the invertible
  coordinate two-jet group on the BCH kernel.
* [GaugeProlongation](GaugeProlongation.lean): the specified gauge group
  acts by its bracket-preserving adjoint representation, not by all
  possible Lie automorphisms. Combining the commuting actions gives
  the native Mathlib semidirect product `GaugeProlongation2`, its
  residual group projection `gaugeProlongationProjection`, and
  the full connection and residual curvature actions with identity
  and composition laws.
* [UnitGaugeAdjoint](UnitGaugeAdjoint.lean): `unitGaugeAdjoint` uses the
  existing Core `CentralSimple.unitConjugationHom` and its algebra
  automorphism laws directly, in particular for the matrix general
  linear group.

## Genuine local realization and curvature descent

[LocalGaugeTransformation](LocalGaugeTransformation.lean) uses
the actual Fréchet derivatives of smooth local maps into real normed
associative algebras. With the convention
`A' = g A g⁻¹ − (dg)g⁻¹`, the logarithmic Hessian subtracts the
symmetrized quadratic product of first derivatives.
`localIdentityGaugeJet_product` derives the BCH product of the
formal identity jets by differentiating the product of actual C²
gauge maps. `localConnectionFirstJet_gaugeTransform` differentiates
the actual gauge transformation of connection coefficients and its
inverse term, obtaining the formal action rather than assuming it.

[JetRealization](JetRealization.lean) constructs the quadratic Taylor
polynomial with arbitrary prescribed first and symmetric second
derivatives. `CoordinateSecondJet.exists_localRealization` produces
a C² local diffeomorphism and C² local inverse. In a real complete normed
algebra, `IdentityGaugeSecondJet.exists_localRealization` produces
an actual C² invertible-valued gauge near the point and C² inverse,
realizing every prescribed logarithmic two-jet.

The curvature is the genuine skew array
`F_{ij} = D_{ij} − D_{ji} + [A_i,A_j]`.
Its kernel-gauge orbits are exactly its fibers
(`formalJetCurvature_eq_iff_gaugeFirstJetAct`); a normal representative
has `A = 0` and `D = F/2`.
`formalJetCurvature_gaugeProlongationAct` proves equivariance for
the full group and its residual projection.
The headline
`firstJetInvariant_equivariant_curvatureFactorization`
gives unique equivariant descent of any map of that full group
space to a residual group space through the exact curvature map.
This is Proposition 52.3 in formal coordinates, with the group laws,
the local realization, and the local identity-gauge transformation
and product rules checked. The coordinate transformation uses the
explicit second-order chain formulas. It does not
assert the global smooth natural-bundle theorem §52.4 for arbitrary
principal bundles; the actual smooth realization of gauge jets
here is for normed associative algebra units.

## Invariant symmetric forms

[CompactSimpleInvariantForms](../../../Algebra/Lie/CompactSimpleInvariantForms.lean)
proves `irreducible_invariant_symmetric_bilinForm_eq_smul`, the real
invariant symmetric form version of Schur's lemma for a finite-dimensional
irreducible real Lie module with a positive invariant reference form.
The compact-simple adjoint case is
`invariant_symmetric_bilinForm_eq_smul_inner`.
The previously established positive-form spectral theorem is directly
reused from [PositiveFormSpectral](../../../Analysis/FiniteDimensionalIsometry/PositiveFormSpectral.lean).

Compare M. Hamilton, *Mathematical Gauge Theory* (Springer, 2017),
[Theorem 2.5.1](https://doi.org/10.1007/978-3-319-68439-0).
The formal theorem is the infinitesimal Lie-module analogue, not a
claim about disconnected group representations or existence of the
compact Killing form.

The geometric Utiyama construction above is dimension-independent and
does not include an engineering-degree restriction.

## Four-dimensional pure-gauge polynomial classification

The classical pure-gauge operator basis underlying Symanzik improvement
has a single dimension-four scalar and no dimension-five scalar:
T. DeGrand and C. DeTar, *Lattice Methods for Quantum Chromodynamics*
(World Scientific, 2006), §10.2.1, p. 200, equation (10.3)
([text](https://www.maths.tcd.ie/~ngarron/doc/books/%5BThomas_Degrand%2C_Carleton_DeTar%5D_Lattice_Methods_f%28BookFi.org%29.pdf#page=217)).
The book treats lattice QCD; the formal algebraic statement here is for
any finite-dimensional simple real Lie algebra equipped with a positive
symmetric invariant form.

The theorem `compactSimple_marginal_polynomials_eq_span` in
[HypercubicMarginalSpace](HypercubicMarginalSpace.lean) identifies
the actual weighted-homogeneous degree-four polynomial subspace (on the
covariant curvature and first and second derivative slots) invariant
under both the infinitesimal adjoint action and the full signed-permutation
coordinate action, with the span of the nonzero curvature-square
polynomial. Its rank is one. `wb4_signed_matrices_card` checks the
384 distinct coordinate matrices; `hypercubic_homogeneous_five_zero`
excludes homogeneous degree-five invariants on those covariant slots.
[ConnectionClassification](ConnectionClassification.lean) proves the
constant-plus-curvature-square classification and full orthogonal
invariance for actual first connection jets by directly using the
existing Utiyama normal-form action. These statements allow no assumption
of continuous orthogonal symmetry as an input.

The distinction from the textbook's continuum effective-action discussion
is important: the formal result classifies the listed covariant polynomial
slots and actual first connection jets, not all higher connection jets,
quotients by total divergences or field equations, or an effective-action
expansion theorem. No renormalization or Yang–Mills mass-gap claim is made.
