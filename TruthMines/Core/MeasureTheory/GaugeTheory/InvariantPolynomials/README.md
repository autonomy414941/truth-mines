# First-order Utiyama reduction and hypercubic invariant polynomials

Classical real Lie-module invariant forms and the gauge-jet reduction,
with a four-dimensional degree-four consequence in the standard
engineering grading. The package uses native Mathlib Lie algebras, Lie
submodules, bilinear forms, multivariate polynomials and orthogonal
matrix groups, and the existing six coordinate-plane indices
`Wegner.PlaneAxes` (no new copy of the index type).

## Classical theorems

* [CompactSimpleInvariantForms](../../../Algebra/Lie/CompactSimpleInvariantForms.lean)
  — `irreducible_invariant_symmetric_bilinForm_eq_smul` is the real
  invariant-form version of Schur's lemma on an arbitrary
  finite-dimensional nonzero irreducible real Lie module with a positive
  invariant scalar product. The adjoint representation of a simple Lie
  algebra is the special case `invariant_symmetric_bilinForm_eq_smul_inner`.
  The proof uses the existing positive-form self-adjoint eigenvector
  theorem, factored into its own lightweight module
  [PositiveFormSpectral](../../../Analysis/FiniteDimensionalIsometry/PositiveFormSpectral.lean)
  with the original names and proofs unchanged; direct callers now
  import that module.
* [ConnectionFirstJet](ConnectionFirstJet.lean) — the local formal
  Utiyama theorem. A first connection jet in a trivialization has
  coordinates $A_i,D_{ij}=\partial_i A_j$. An identity-valued second
  gauge jet in logarithmic coordinates has first coefficients
  $\eta_i$ and symmetric second coefficients $\zeta_{ij}$.
  With the convention $A'=\operatorname{Ad}_g A-(dg)g^{-1}$, its
  action is
  $$
    A'_i=A_i-\eta_i,\qquad
    D'_{ij}=D_{ij}+[\eta_i,A_j]-\tfrac12[\eta_i,\eta_j]-\zeta_{ij}.
  $$
  The second-degree BCH composition and inverse act exactly as the
  iterated transformations. Curvature
  $F_{ij}=D_{ij}-D_{ji}+[A_i,A_j]$ is invariant, and
  $\eta=A,\ \zeta=(D+D^\mathsf{T})/2$ sends each jet to
  $A=0, D=F/2$. Thus
  `formalJetCurvature_eq_iff_gaugeFirstJetAct` identifies the exact
  orbits with curvature fibers and
  `firstJetInvariant_iff_unique_curvatureFactorization` proves unique
  factorization, with arbitrary target type, of every kernel-invariant
  first-jet function through the curvature. The residual coordinate
  second-jet transformation and Lie algebra automorphism action
  induce exactly the tensorial curvature transformation; the symmetric
  second-derivative contribution cancels. The theorem
  `firstJetInvariant_equivariant_curvatureFactorization` descends
  both equivariances to the unique factor, for the supplied transformation
  families (in particular invertible coordinate jets and a specified
  group's adjoint automorphisms). Equivariance under singular maps or
  unrelated Lie automorphisms is not assumed. These are the set-level
  formal-coordinate statements, not hypotheses postulating a reduction.
* [ConnectionClassification](ConnectionClassification.lean) gives the
  native polynomial substitution associated to this normal section.
  Its images are zero or weighted homogeneous of the original variable
  weights (1 for $A$, 2 for $D$). The theorem
  `restrictConnectionPolynomial_weightedTotalDegree_le` proves the
  degree bound for arbitrary polynomials, using the native monomial
  representation. Evaluation is exactly on the normal jet. This
  connects the genuine inhomogeneous gauge action to
  `compactSimple_firstJet_hypercubic_polynomial_le_four`: every
  polynomial in first connection jets of engineering degree at most 4
  invariant under these second gauge jets, under constant infinitesimal
  adjoint transformations, and under full signed coordinate permutations
  is
  $$
      c+a\sum_{i<j} G(F_{ij},F_{ij}).
  $$
  The companion
  `compactSimple_firstJet_no_hypercubic_anisotropy_le_four` proves
  invariance under actual O(4) linear coordinate pullback on both
  $A,D$, using the nonlinear curvature pullback theorem.

## Covariant tensor-jet consequence

The remaining modules treat the unrestricted formal **covariant**
curvature tensor variables with engineering weights
$2,3,4$ for $F,DF,D^2F$. They do not assume a decomposition of the
polynomial or a precomputed space of invariants:

* [Jets](Jets.lean): all actual covariant tensor slots, signed permutations,
  and infinitesimal adjoint directions.
* [PolynomialDegree](PolynomialDegree.lean): monomial power counting by
  weighted degree and constant + linear + symmetric quadratic
  curvature decomposition.
* [GaugeInvariance](GaugeInvariance.lean): the actual zero directional
  derivative condition along the Lie bracket; vanishing of linear
  terms and polarization of the quadratic invariant form.
* [HypercubicForms](HypercubicForms.lean): reflections separate distinct
  unordered coordinate pairs, permutations identify their diagonal
  coefficients, and the irreducible Lie-module theorem determines
  the color contraction.
* [OrthogonalCurvature](OrthogonalCurvature.lean): the usual tensor
  pullback by native O(4) and its quadratic contraction.
* [Classification](Classification.lean):
  `compactSimple_hypercubic_polynomial_le_four` and
  `compactSimple_no_hypercubic_anisotropy_le_four`, the exact
  degree-four classification and full rotation symmetry on these
  tensor variables.

Compact type is expressed by a given positive definite symmetric
adjoint-invariant form $G$ on the native finite-dimensional simple
real Lie algebra. Neither the compact Killing-form existence theorem
nor the full nonsymmetric invariant-form theorem is claimed. Full
hypercubic symmetry includes individual axis reflections; the
orientation-odd four-dimensional Pontryagin contraction is consequently
not invariant under these hypotheses.

The first-jet result is a formal-coordinate Utiyama factorization
with the inhomogeneous transformations of formal logarithmic gauge jets; it does not
claim the global smooth natural-operations theorem or a higher-order
connection-jet reduction. The independent covariant-jet classification
is on the **unrestricted** tensor-jet variables, not quotient
polynomials modulo realizability, Bianchi identities or total
derivatives. No renormalization theorem, lattice-to-continuum limit,
or mass gap follows without additional analysis.

## Standard references

* M. Hamilton, *Mathematical Gauge Theory: With Applications to the
  Standard Model of Particle Physics*, Springer 2017,
  [DOI 10.1007/978-3-319-68439-0](https://doi.org/10.1007/978-3-319-68439-0),
  Theorem 2.5.1 (invariant scalar products on real irreducible group
  representations). The theorem here is its infinitesimal Lie-module
  analogue, not a claim about irreducibility of disconnected-group
  representations. The proportionality result also allows a symmetric invariant form
  that is not positive definite. Theorem 2.5.3 and its erratum involve
  existence and the Killing form, beyond the scope proved here.
* I. Kolář, P. W. Michor, J. Slovák,
  *Natural Operations in Differential Geometry*, Springer 1993,
  [§52.1–52.3, pp. 399–400](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=403),
  especially Proposition 52.3, the first-order gauge-jet reduction by
  curvature, and [§28.1, p. 233](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=236),
  the orbit-reduction argument. The declarations implement the set-level
  formal fiber and residual equivariance arguments in coordinates;
  they do not establish the smooth natural-operator theorem on
  principal bundles or derive the Taylor formulas from an arbitrary
  smooth Lie-group chart.
* F. Niedermayer, P. Rufenacht, U. Wenger,
  [hep-lat/0007007v1](https://arxiv.org/pdf/hep-lat/0007007v1#page=31),
  Appendix A, (A.8), the dimension-four action-density contraction;
  the paper's higher-dimensional Symanzik classifications are not
  claimed here. The four-dimensional power-counting consequence is
  proved as an application of the Utiyama and real Schur theorems,
  not advertised as a separate foundational classification from that
  one display.
