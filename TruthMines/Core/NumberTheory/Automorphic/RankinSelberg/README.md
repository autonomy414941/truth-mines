# Unramified Rankin–Selberg coefficient positivity

**Foundation track:** [Core/README.md](../../../README.md) (formerly `gln-automorphic`, stage 2).
This is classical infrastructure, not a new result on an open problem.

For finite local multisets of complex Satake eigenvalues, the `localMatrix`
entries in degree $k$ are
$$
[T^k]\prod_{a\in A_i}\prod_{b\in A_j}(1-a\overline b T)^{-1}.
$$
Repeated eigenvalues count separately. For a nonzero integral ideal $I$ of
a number field, `idealMatrix` takes the entrywise product of these matrices at
the finite places dividing $I$, with the prime-power exponent given by the
multiplicity of that prime in $I$. It uses `Arith.FinPlace` rather than a new
type of places. Ordinary Satake parameters consisting of complex units enter
by forgetting the unit structure; different ranks can occur in one family.

**Exact scope.** At every prime dividing the ideal, the local factor for
the pair of representations must have the displayed unramified shape for
the result to apply. No temperedness is required. We do not construct
representations from arbitrary input, model ramified tensor products, or
assert analytic continuation or a functional equation. The second multiset
is complex conjugated, not inverted entry by entry. In the unitary
automorphic normalization, the conjugate multiset equals the Satake
multiset of the contragredient, up to permutation. This is not asserted
for arbitrary input multisets. The representation-level identification is
proved in [UnitarySatakeRoots](../Global/UnitarySatakeRoots.lean) and
[HilbertContragredient](../Global/HilbertContragredient.lean).
[RepresentedHermitian](RepresentedHermitian.lean) specializes local
coefficient positivity to independently labelled actual global Hilbert
contragredients of any finite family at a common unramified place.

**Proof.** Put $p_r(A)=\sum_{a\in A}a^r$.
The logarithmic derivative of the genuine local Euler product gives
$$
(k+1)L_{k+1}(i,j)=\sum_{r=0}^k
p_{r+1}(A_i)\,\overline{p_{r+1}(A_j)}\,L_{k-r}(i,j).
$$
Each summand is the entrywise product of a positive semidefinite rank-one
matrix and an earlier coefficient matrix. The constant coefficient is the
all-ones matrix, not the identity. Induction and the Schur product theorem
give local positivity. Applying that same theorem to the finite prime
factorization of the ideal gives the desired global coefficient matrix.

**Lean statements.** `localMatrix_posSemidef` proves positivity for every
prime-power degree; `idealMatrix_posSemidef` proves it at every nonzero
integral ideal. The global theorem uses Mathlib's prime-ideal multiplicity
and the existing number-field finite-place type. The resulting two-entry
and weighted-family Cauchy–Schwarz bounds are `norm_idealMatrix_sq_le` and
`weighted_idealMatrix_sq_le`. The polynomial identity
`eulerSeries_mul_polynomial` clears the genuine unramified Satake
denominator. None of these results uses a conjectural analytic input.

**Shared interface.** The local GL(n) interface in [the common foundation
draft](https://github.com/tomato414941/truth-mines/pull/1000) defines
`SatakeParameter n` with `a.eigenvalues : Multiset ℂˣ`. Its input here
is exactly `a.eigenvalues.map (fun z : ℂˣ => (z : ℂ))`. The same map is
applied at each `Arith.FinPlace K`. The arithmetic-Frobenius convention is
the convention of the shared interface; this coefficient module introduces
no new Satake, representation, or place type.

**Literature.** Humphries–Thorner, *Zeros of Rankin–Selberg L-functions in
families*, Compositio Math. 160 (2024), [equations (3.14)–(3.15)](https://arxiv.org/pdf/2103.05634#page=10),
express the unramified coefficients in terms of Schur polynomials. This is
the unramified positivity used in their proof of the mean-value Theorem 4.1,
not the statement of Theorem 4.1. Pascadi–Thorner,
[§4, Proposition 4.7 and the following remark](https://arxiv.org/html/2508.14888v1#S4),
prove a stronger positive-semidefinite cover statement covering ramified
primes and coefficients of the inverse and logarithm. Here the cover and
the covered function are the unramified Rankin–Selberg product itself.

## Normalized Weil integration on the actual unipotent quotient

[WeilQuotient.lean](WeilQuotient.lean) specializes the compact-open Weil
formula to every finite place of every number field and every rank. It uses
the existing unitriangular subgroup `Gn.N` and Mathlib's actual coset space,
with inversion for left quotients. The quotient measurable structure is
the Borel structure of the quotient topology, and its measure is regular
and invariant under the right group action without assumptions on
unimodularity in the concrete statement.

The unipotent Haar measure is transported from the existing longest-Weyl
inversion measure, with an integral transport theorem. Group Haar gives
the hyperspecial subgroup mass one and agrees with the determinant-weighted
matrix measure from Godement–Jacquet. Its right invariance uses the same
native left and right matrix Jacobians and one determinant density.

- `lintegral_unipotentWeil` and `integral_unipotentWeil` integrate,
  respectively, every nonnegative measurable test and every measurable
  integrable complex test.
- `leftUnipotentQuotientMeasure_restrict_integralGroup` identifies the
  measure on the hyperspecial image, of mass one, with the restricted
  group-Haar pushforward.
- `integral_leftUnipotentQuotient_hyperspecialOrbit` integrates on every
  hyperspecial orbit by Haar averaging on that subgroup with the reciprocal
  unipotent stabilizer mass. The test need not be right fixed.

The compact-open proof is in
[WeilIntegration.lean](../../../MeasureTheory/WeilIntegration.lean):
a single translated slice per double coset, weighted by the reciprocal
stabilizer mass, has fiber integral one. Tonelli and Bochner Fubini give
the integration identities; uniqueness shows independence from the
auxiliary compact-open subgroup. The common inverse-coset projection and descent are also the ones used by
the existing compact homogeneous Peter–Weyl construction. For a left
N-invariant local zeta integrand on the group, use
`InverseCoset.descend` and `InverseCoset.measurable_descend`;
`InverseCoset.descend_inverseCoset` identifies its values on the group.
The Haar transport equation lets this integrand use the existing
longest-Weyl Haar convention, while the matrix-density identity matches
the group-Haar convention used by Godement–Jacquet.

See Folland, *A Course in Abstract Harmonic Analysis*, second edition,
Lemma 2.49 for the averaging map and Theorem 2.51 for the invariant-measure
criterion and formula for G/H. Here inversion presents H\G, and the proof
constructs the compact-open quotient measure. General right invariance is
proved only for right-invariant group Haar, as is verified for finite-place
GL. The normalization at the base orbit is the one used below.

## Finite-place Iwasawa orbit formula

[IwasawaOrbitGeometry.lean](IwasawaOrbitGeometry.lean) proves, at every
finite place and rank, that the true left quotient is the disjoint union
of its open hyperspecial orbits $N(F_v)a_\ell K$, with
$\ell\in\mathbb Z^n$ and $a_\ell=\operatorname{diag}(\varpi_v^{\ell_i})$.
Existence uses the adopted Borel–hyperspecial factorization and uniqueness
uses the integral overlap.

[IwasawaStabilizerMass.lean](IwasawaStabilizerMass.lean) identifies the
normalized unipotent Haar with the entry product and evaluates the actual
stabilizer $N(F_v)\cap a_\ell K a_\ell^{-1}$. Its mass is
$q_v^{\sum_{i<j}(\ell_j-\ell_i)}$, where $q_v$ is the residue-field
cardinality, not the step of the topological norm. The inverse mass is
the inverse Borel modulus. In rank two the stabilizer for
$\operatorname{diag}(\varpi,1)$ has upper-right entry in $\varpi\mathcal O$
and mass $1/q_v$, so the orbit weight is $q_v$.

[IwasawaQuotientIntegral.lean](IwasawaQuotientIntegral.lean) uses those
weights to sum the hyperspecial compact averages. The nonnegative formula
`lintegral_leftUnipotentQuotient_iwasawa_arithmetic` works before integrability
is known. The complex Bochner formula
`hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic` requires a measurable
integrable test. Neither assumes right $K$-invariance. To unfold a local zeta
integrand, use `InverseCoset.descend` for its genuine left-invariant function
and then the relevant formula.

This is the complex-coefficient, discrete torus form of
[Kurinczuk–Matringe, Corollary 2.6](https://doi.org/10.1007/s00029-016-0258-6).
Normalize $\operatorname{vol}(A_n(\mathcal O))=\operatorname{vol}(K)
=\operatorname{vol}(N\cap K)=1$. Decompose the diagonal torus as
$\bigsqcup_{\ell\in\mathbb Z^n} a_\ell A_n(\mathcal O)$.
The diagonal units have modulus one and are absorbed into the
$K$-average by its Haar invariance, after the torus averaging which allows
one to lift the probability average on $(K\cap B_n)\backslash K$.
Thus the diagonal integral becomes counting measure in $\ell$ with the
inverse modulus above. The formal result goes beyond compactly supported
locally constant tests in its analytic class; it does not assert
arbitrary-coefficient integration or evaluate a Rankin–Selberg local factor.

The root coordinate shear proof in
[UnipotentCoordinates.lean](../UnipotentCoordinates.lean) is shared by the
finite-place comparison and the previously established adelic
[constant terms](../Global/ConstantTerm.lean). The real-specific
[longest-cell chart](../RealWhittaker/UnipotentCoordinates.lean) has its
own existing upper-index interface and is unchanged.

## Equal-rank JPSS rationality and absolute convergence

This package proves the equal-rank case of Jacquet–Piatetski-Shapiro–Shalika,
[*Rankin–Selberg Convolutions*, §2.7(i) and the rationality/common-denominator
part of (ii), pp. 390–392](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf#page=25).
Part (i) establishes absolute convergence for large real part; rationality
and the uniform denominator are in (ii) and its proof. The normalized
fractional-ideal generator in (ii) is proved by the
[normalized fractional ideal](#equal-rank-jpss-normalized-fractional-ideal) below.
Neither the unequal-rank integrals nor their additional test indices are
claimed here.

At every finite place of a Core number field and every positive rank,
for a pair of actual smooth admissible finitely generated representations
and arbitrary linear functionals with standard and inverse-standard
Whittaker covariance, the local zeta integrals have one right half-plane
of absolute convergence and one common ordinary polynomial denominator
$D$ in the local variable $q^{-s}$, with $D(0)=1$. The numerator is a
Laurent polynomial depending on the Whittaker vectors and Schwartz test.
This formulation allows the functionals to vanish and does not assume
Whittaker-model uniqueness; the Whittaker-type representations of JPSS
are the intended special case. The polynomial $D$ is a common
denominator, generally not minimal; it is not asserted to define the
normalized local L-factor.

[LocalZetaKernel.lean](LocalZetaKernel.lean) uses the adopted
`LeftUnipotentQuotient` and proves continuity of the genuine descended
kernel using the shared inverse-coset interface. It defines Laurent evaluation
at the existing `GodementJacquet.spectralUnit`;
[LocalSpectralParameter.lean](../LocalSpectralParameter.lean) proves the
arithmetic parameter's norm and half-plane convergence.
[JacquetChamberFinite.lean](JacquetChamberFinite.lean) proves a uniform
monic annihilator for each positive maximal-parabolic Jacquet
translation; it uses the actual Iwasawa decomposition, admissibility,
finite generation, and compact fixed vectors. The center is the final
cut with trivial radical. [WhittakerGrid.lean](WhittakerGrid.lean) proves
the true simple-root/central recurrences; [WhittakerGridSupport.lean](WhittakerGridSupport.lean)
gives the true one-sided support by smoothness and the nontrivial
additive character.

[ChamberRowTest.lean](ChamberRowTest.lean) gives the integer torus
reindexing and the actual last-row formula. The Schwartz row test has
uniform central lower/upper cutoffs on every compact nonzero-row
family. The separated recurrence grid and product of two actual
Whittaker coefficients have one common denominator and genuine
absolute convergence by [RecurrenceGridAnalytic.lean](RecurrenceGridAnalytic.lean)
and [WhittakerPairSeries.lean](WhittakerPairSeries.lean).

[CompactChamberData.lean](CompactChamberData.lean) proves finiteness of
the entire simultaneous compact-right data, with a single measurable
partition for both complex and norm averages. [ChamberWeights.lean](ChamberWeights.lean)
proves the determinant order $\sum_i(i+1)b_i$ and inverse modular
exponent $\sum_i(i+1)(n-i)b_i$ in integer chamber coordinates.
Here $q$ is the actual residue cardinality, through the Tate modulus,
not the norm-step parameter. [ChamberAveraging.lean](ChamberAveraging.lean)
supplies the absolutely summable actual weighted Haar integrals of
norms and the same common denominator for the complex compact averages.

[IwasawaConnection.lean](IwasawaConnection.lean) proves
`exists_equalRank_rationality` by directly applying the foregoing shared
nonnegative and Bochner Iwasawa orbit formulas to the actual quotient
kernel, without additional orbit-integration assumptions. The
normalized fractional-ideal generator in (ii) is proved below in
[EqualRankLFactor.lean](EqualRankLFactor.lean).
No functional equation or unramified factor comparison is asserted here.

**Dependency map and consolidation.** The genuine compact average on
ordinary Jacquet coinvariants, positive parabolic factorization, and
uniform annihilator yield the simple-root and central recurrences;
absolute Fubini and separated recurrence sums feed the paired chamber
series; the compact-right finite partition gives the actual weighted
averages; shared nonnegative and Bochner Iwasawa formulas close the
full local integral. The determinant-order, unit-determinant integral-membership converse and
entry-norm results are shared all-rank implementations with Godement–Jacquet,
minuscule integral matrix reduction, and the rank-two intertwining caller. The maximal parabolic pattern moves from
adelic constant terms to the common pattern module, preserving its
definitions and existing callers. The existing compact coinvariant
average uses the generalized linear-map version. Finite-product absolute
Fubini is shared with both existing norm-torus height summability proofs.
The repeated compact-open fixed-vector finiteness hypothesis is the
transparent `IsAdmissible` abbreviation; `IsSmooth` remains independent.

**Prior-art boundary.** The classical result and its Lean formalization
are not new. The external Langlands-lib project already contains
[`equalRankAnalytic`](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/AllField/Representation/RankinSelberg/EqualRankAnalyticProof.lean#L40),
which proves its genuine equal-rank convergence, rational continuation,
common denominator and normalized generator statement. Its
[all-field statement](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/AllField/Representation/RankinSelberg/AnalyticStatementSupplement.lean#L74)
allows a general specified nonarchimedean field, unitary additive
character, and compatible quotient measure. The
[analytic conclusion and Whittaker-type hypothesis](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/Representation/RankinSelberg/AnalyticStatement.lean#L58)
use a one-dimensional Whittaker functional space and nonzero functionals,
and quantify the convergence half-plane separately for each test.
The present theorem is more restricted in its local-field, character,
and Haar conventions but permits arbitrary smooth admissible finitely
generated representations with given covariant functionals (without
the Whittaker-type dimension hypothesis) and one common half-plane and
denominator chosen before all those functionals and tests. Its proof
uses the existing Core objects directly rather than requiring another
representation or measure model. The external source declarations and
their statement definitions were inspected at the pinned commit; their
transitive compilation and axiom audit were not run.

At the pinned
revision of the external Riemann-hypothesis project,
[IwahoriFactorization.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/a172c464fd4bcfc4f53e394dcba45d742b1409a6/src/GroundTheory/AutomorphicForms/IwahoriFactorization.lean#L336)
proves congruence subgroup Iwahori factorization for all block patterns
and, in
[`jacquetFixedMap_surjective_congruenceSubgroup`](https://github.com/leanprover-community/riemann-hypothesis/blob/a172c464fd4bcfc4f53e394dcba45d742b1409a6/src/GroundTheory/AutomorphicForms/IwahoriFactorization.lean#L521),
surjectivity of the Jacquet fixed-vector map. Its
[InductionJacquet.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/a172c464fd4bcfc4f53e394dcba45d742b1409a6/src/GroundTheory/AutomorphicForms/InductionJacquet.lean#L201)
also proves Jacquet translation, exactness and fixed-vector lifting
using smoothness and admissibility. These genuinely overlap ingredients
in the present positive parabolic and Jacquet shift construction.
The current theorem uses the native Core finite-place matrices, Mathlib
coinvariants and adopted quotient Haar, producing the common denominator
and absolute convergence of the genuine local zeta integrals.
We claim no novelty for these ingredients or the classical JPSS theorem,
and neither copy nor import the external files.

## Equal-rank JPSS normalized fractional ideal

This is the normalized-generator part of Jacquet–Piatetski-Shapiro–Shalika,
[*Rankin–Selberg Convolutions*, §2.7(ii), pp. 391–393](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf#page=25).
For a fixed pair of nonzero covariant Whittaker functionals of the same
actual smooth admissible finitely generated representations, the ordinary
complex-linear span of rational continuations of the genuine equal-rank
zeta integrals is the principal fractional ideal generated by the
reciprocal of one uniquely normalized ordinary polynomial $P$, with
$P(0)=1$. This is the factor for the fixed functionals; the theorem does
not assert independence of the functional choice outside Whittaker type,
a functional equation, or comparison with another construction of local
$L$-factors.

[EqualRankUnit.lean](EqualRankUnit.lean) constructs the actual unit test
using the native mirabolic compact realization, the last-row cut, and
the true normalized quotient Haar's restriction to the hyperspecial image.
It reuses the existing Godement–Jacquet integral trailing Levi inclusion and
shared determinant module on hyperspecial elements.
A single pair of Whittaker vectors and one locally constant compactly
supported Schwartz function give the integral one, absolutely
integrable for every complex parameter. [EqualRankLaurent.lean](EqualRankLaurent.lean)
gives the genuine simultaneous right translations of these three data,
realizing each Laurent monomial via determinant valuation of the existing
Iwasawa diagonal section and the shared general-linear determinant lemma.
The Schwartz data are translated using the existing Godement–Jacquet row
right equivalence and its continuous-linear homeomorphism; the quotient
change of variables directly uses Mathlib's `MeasurableEquiv.smul` and
`measurePreserving_smul` on the canonical invariant quotient measure.

[RationalGerm.lean](RationalGerm.lean) embeds the actual rational
function field into eventual germs along the positive real parameter
axis using the existing shared `GodementJacquet.spectralUnit`. The preceding
half-plane rationality theorem identifies each
continuation on its full complex convergence half-plane; injectivity
makes the rational continuation independent of the chosen numerator and
denominator. [ZetaRationalSpan.lean](ZetaRationalSpan.lean) uses the
ordinary complex span of actual rational continuations, not a
Laurent-module span by definition. It also defines the full complex
right-half-plane continuation set, including nonvanishing denominator
and absolute integrability; the final theorem identifies this set with
the real-germ description and states its result for the complex span. [ZetaFractionalIdeal.lean](ZetaFractionalIdeal.lean)
proves Laurent stability from actual right translations and contains one
by the unit test. [LaurentIdeal.lean](LaurentIdeal.lean) clears the common
ordinary denominator and uses the ordinary polynomial PID and Laurent
localization to give normalization and uniqueness. Finally,
[EqualRankLFactor.lean](EqualRankLFactor.lean) proves
`existsUnique_equalRank_LFactor` by using the preceding unconditional
rationality theorem directly. No additional classical assumptions enter.

**Prior-art precision.** Langlands-lib already proves its actual
equal-rank analytic theorem and normalized generator in the fixed
source cited above; its
[`equalRankUnitValue`](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/AllField/Representation/RankinSelberg/EqualRankUnitValueProof.lean#L31)
gives a genuine unit test for its compatible quotient measure.
Its [rational zeta span](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/Representation/RankinSelberg/RationalZeta.lean#L84)
is defined as a Laurent-coefficient submodule span, and it proves
[uniqueness of its normalized generator](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/Representation/RankinSelberg/RationalZeta.lean#L234).
Here the ordinary complex span is the initial actual zeta space and
its full Laurent closure is proved from simultaneous right translation,
within the existing Core representations and normalized quotient Haar.
In the algebra layer, the same pinned source also defines
[`laurentToRatFunc`](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/Representation/RankinSelberg/RationalZeta.lean#L27)
and its compatibility lemma with the same natural Mathlib evaluation at
the invertible rational indeterminate, and a normalized-generator
uniqueness proof. Our field-generic Laurent evaluation is the direct
Mathlib evaluation; the field-generic denominator-clearing proof starts
from the contraction of the Laurent ideal in the ordinary polynomial
PID and its extension back under localization. The match is explicitly
acknowledged; the external proof is not a dependency. The pinned
[Tau Ceti Laurent-to-rational map](https://github.com/TauCetiProject/TauCeti/blob/ab545a05a8f149e6a5c012f878b38163c490dc31/TauCeti/Algebra/Polynomial/Laurent/RatFunc.lean#L49)
also gives the algebra map over an arbitrary integral domain, including
injectivity and the fraction-field identification, a broader external
algebra result than the field-specific ring homomorphism needed here.
We use the pinned Mathlib APIs directly and neither copy nor import
that Apache-2.0 source.
This is a comparison of the exposed statements, not a claim that other
external files have not established closure. We claim no external
novelty and use no copied source or additional dependency.

## Unramified equal-rank Rankin–Selberg integral and Cauchy identity

[CauchySchur.lean](CauchySchur.lean) proves the algebraic Cauchy determinant
identity over any field (`cauchy_det_formula`), a uniform polydisk bound on
`Whittaker.Spherical.schurPolynomial` via coordinate-wise maximum modulus
(`schur_uniform_bound`), and the analytic Cauchy identity on the sharp open
polydisk `∀ i j, ‖x i * y j * t‖ < 1` including repeated and zero entries
(`cauchy_schur_summable_norm`, `cauchy_schur_hasSum`).

[UnramifiedEqualRank.lean](UnramifiedEqualRank.lean) evaluates the unramified
equal-rank local Rankin–Selberg integral over the actual left-unipotent
quotient `N_{n+1}(F_v) \ GL_{n+1}(F_v)` with Haar normalization
`leftUnipotentQuotientMeasure (n + 1) v` and integral row test
`basicVec (Fin (n + 1)) v`, for all ranks `n + 1 ≥ 1`, all finite places `v`,
all conductor-zero additive characters `ψ`, and all unramified Satake tuples
`α, β : Fin (n + 1) → ℂˣ` (including repeated eigenvalues) in the sharp
convergence chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`:

- `isConductorZero_inv`, `isConductorZero_standardGeneric_of_dualBall`,
  `eventually_isConductorZero_standardGeneric`, and
  `standardGenericCharacter_eq_upperUnipotent_comp_inclusion` connect the
  standard generic character to the unramified conductor-zero interface.
- `equalRankZeta_unramified_integrable` and `equalRankZeta_unramified` combine
  `hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic`, `casselmanShalika`,
  and `cauchy_schur_hasSum` to prove the classical formula of Jacquet–Shalika
  (1981, I, Prop. 2.3; Shintani 1976; JPSS 1981, §2.7).
- `casselmanShalikaEuler_ne_zero_of_jsBound`, `normalizedSphericalWhittaker`,
  `normalizedSphericalWhittaker_one`, `equalRankZeta_unramified_normalized`, and
  `equalRankZeta_unramified_mul_eulerPolynomial` normalize the spherical
  Whittaker vectors to `1` at the identity and clear the inverse Euler
  polynomial directly via `SatakeParameter.tensor`.
- `equalRankUnramifiedIntegrand_eq_equalRankZetaKernel` and
  `equalRankZeta_unramified_eq_localZeta` connect the normalized unramified
  integrand and integral directly to `RankinSelberg.equalRankZetaKernel` and
  `RankinSelberg.equalRankZeta` on `unramifiedPrincipalSeries` and
  `normalizedSphericalVector`.
- `equalRankZeta_unramified_witness_rankOne` and
  `equalRankZeta_unramified_witness_rankTwo` provide non-vacuous witnesses in
  ranks one and two.

**Literature.** H. Jacquet and J. A. Shalika, *On Euler products and the
classification of automorphic representations I*, Amer. J. Math. 103 (1981),
Prop. 2.3; T. Shintani, *On an explicit formula for class-1 "Whittaker
functions" on $\mathrm{GL}_n$ over $\mathfrak{p}$-adic fields*, Proc. Japan
Acad. 52 (1976); H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika,
*Conducteur des représentations du groupe linéaire*, Math. Ann. 256 (1981),
§2.7; D. Bump, *Automorphic Forms and Representations*, Theorem 4.6.7.

[GL2TracePolynomials.lean](GL2TracePolynomials.lean) supplies the shared pointwise normalized adjoint, fourth-power and doubled-parameter trace polynomials for the fourfold and mixed tensor systems.
