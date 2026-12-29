# Compact-simple invariant forms and covariant curvature polynomials

The foundation is the classical uniqueness of the invariant symmetric
bilinear form on a compact simple real Lie algebra, and its application
to local scalar curvature-jet polynomials of engineering dimension at
most four. All color components are taken in an arbitrary finite
dimensional native Mathlib real simple Lie algebra; there is no
matrix-rank or group-series restriction.

## Main declarations

* `TruthMines.Core.Algebra.Lie.invariant_linearMap_eq_zero`: invariant
  linear functions on a simple real Lie algebra vanish. The kernel is
  an actual Lie ideal.
* `TruthMines.Core.Algebra.Lie.invariant_symmetric_bilinForm_eq_smul_inner`:
  an invariant symmetric bilinear form is a scalar multiple of a
  given positive definite invariant symmetric bilinear form. The
  latter is the standard algebraic compact-type hypothesis. The
  native nondegenerate bilinear-form dual equivalence constructs the
  self-adjoint operator, its nonzero eigenspace is a genuine Lie ideal,
  and simplicity forces that eigenspace to be the entire algebra.
* `evalJetPolynomial_le_four`: the polynomial ring is literally
  `MvPolynomial (JetVar ι) ℝ`, using a basis of the Lie algebra and
  coefficients of the antisymmetric curvature tensor and its first
  two covariant derivative tensors. Native
  `MvPolynomial.weightedTotalDegree` with weights 2, 3 and 4 gives
  the constant + linear in the full jet + symmetric quadratic in
  curvature decomposition from its actual weighted monomial support.
* `gaugeInvariant_evalJetPolynomial_le_four`: infinitesimal gauge
  invariance is a zero actual directional derivative in every
  adjoint direction. Comparing the values of this derivative on a
  jet and the negative jet separates the odd and even parts,
  annihilating the linear part. Polarization proves the remaining
  quadratic form is adjoint invariant.
* `hypercubic_invariant_quadratic_curvature`: an individual axis
  reflection reverses the sign of a two-form component exactly when
  the axis occurs in its pair. For any two distinct coordinate pairs,
  an axis distinguishes them, so the mixed bilinear contraction
  vanishes. Coordinate permutations identify all six diagonal
  coefficients, and the compact-simple invariant-form theorem
  identifies their color contractions.
* `curvature_contraction_orthogonal`: the actual
  `Matrix.orthogonalGroup (Fin 4) ℝ` tensor pullback on both covariant
  indices preserves the squared curvature contraction. The full
  double-index contraction is twice the independent-pair contraction.
* `compactSimple_hypercubic_polynomial_le_four` and
  `compactSimple_no_hypercubic_anisotropy_le_four`: every such
  gauge- and hypercubic-invariant scalar polynomial is a constant
  plus a scalar multiple of the invariant curvature-square
  contraction, and hence is invariant under every actual O(4)
  covariant tensor pullback. Full hypercubic symmetry includes the
  individual reflections; an orientation-odd density is not
  allowed by that hypothesis.

The jet variables are the actual independent two-form components and
the additional covariant indices of the first and second derivatives.
The classification is an equality of polynomial evaluations on those
tensor variables, not a formal model of the complete nonlinear space
of connections. In particular it does not assert that an arbitrary
connection-jet expression has already been put in covariant form
modulo identities or total derivatives, nor that invariance only on
the constrained space of realizable jets implies invariance on the
unrestricted polynomial variables. There is no claim about the
existence of a continuum measure, the renormalization group, or
rotational restoration of a limit.

## Standard mathematical sources

* M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to
  the Standard Model of Particle Physics*, Universitext, Springer,
  [DOI:10.1007/978-3-319-68439-0](https://doi.org/10.1007/978-3-319-68439-0),
  Theorem 2.5.1 (Schur's lemma for scalar products) and Theorem 2.5.3
  (uniqueness of the positive definite invariant scalar product for
  compact simple Lie algebras). The invariant-form declaration uses
  the actual adjoint Lie algebra and positive definite form, rather
  than requiring a separate integration to a Lie group.
* F. Niedermayer, P. Rufenacht and U. Wenger, *Fixed Point Gauge
  Actions with Fat Links: Scaling and Glueballs*, Nuclear Physics B
  597 (2001), 413–450, [arXiv:hep-lat/0007007v1](https://arxiv.org/abs/hep-lat/0007007v1),
  Appendix A, Eq. (A.8), records the unique parity-even scalar
  dimension-four continuum gauge operator in the standard Symanzik
  power counting. The formal classification above concerns the
  general compact-simple color algebra and the precise covariant
  tensor polynomial model, not a perturbative Symanzik expansion.

The native Lie algebra, bilinear form and invariant-form predicates,
multivariate polynomial weighted degree, rotational matrix group,
and real derivative notions are used directly. This package is a
formalization of classical mathematics, not a new result claim.
