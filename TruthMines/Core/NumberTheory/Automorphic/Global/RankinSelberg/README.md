# The global equal-rank integral and its poles

**Theorem.** Over every number field and in every positive rank, the equal-rank integral of two rationally invariant functions, continuous on the norm-one group and with all square height moments, continues meromorphically, satisfies the Fourier functional equation, and has explicit signed residues at zero and one. It is not an Euler factorization.

**Reference.** H. Jacquet and J. A. Shalika, [On Euler products and the classification of automorphic representations I, §4, (4.1)–(4.4)](https://www.math.columbia.edu/~hj/On%20Euler%20products%20I.pdf#page=51): the Eisenstein kernel at one, the full-center integral, and its Petersson pole criterion in the right half-plane. The two-sided continuation, functional equation and residue at zero here follow from adelic Poisson summation for that kernel. We treat finite-order characters times imaginary powers of the norm, not every unitary Hecke character.

* [FullCenterPairing](FullCenterPairing.lean) identifies the meromorphic
  pairing away from its possible poles with integration over
  $Z(\mathbb A)\mathrm{GL}_n(F)\backslash\mathrm{GL}_n(\mathbb A)$.
  For two unitary central characters whose ratio is the finite-order Hecke
  character in the integral, the quotient integrand is exactly the product
  of the cusp form, the conjugate cusp form and the Eisenstein kernel.
  In particular a common central character need not have finite order.
  [CentralDisintegration](CentralDisintegration.lean) normalizes the
  norm-one idele class fiber to have Haar probability one and proves the
  disintegration. The measure on the full-center quotient is locally finite
  and invariant under translation by every adelic general linear matrix.
  The two quotient spaces are not identified. The compact fiber uses the
  [arithmetic norm-one idele class theorem](../../../Arith/NormOneIdeleClass.lean),
  also used by the toric compactification.
* [PairingContinuation](PairingContinuation.lean) proves meromorphic
  continuation, entire continuation for nontrivial finite-order character,
  and the inverse-transpose/Fourier functional equation. The analytic input
  is not an assertion of the functional equation:
  [RapidInput](RapidInput.lean) requires all weighted square moments on the
  rational norm-one quotient. It explains how compact support on the
  quotient or pointwise rapid decrease with absolute integrability supplies
  these moments. It does **not** infer arbitrary height moments from bare
  square integrability on a noncompact quotient.
* [PeterssonResidue](PeterssonResidue.lean) computes both residues. At zero the sign is negative and the test itself is evaluated at zero; at one its Fourier transform is evaluated at zero.
  The Hilbert inner product is conjugate in its first argument, so the
  coefficient for $f\overline h$ uses $\langle h,f\rangle$. For arbitrary
  Schwartz–Bruhat test, its Fourier value at zero and this inner product
  decide whether the pole is present. A nonzero diagonal Petersson vector
  with the standard test has a simple pole. Over every number field and in every positive rank, a compactly supported automorphic quotient test realizes nonzero residues at one and at the Fourier-dual zero boundary; such a test is not asserted cuspidal. Orthogonal pairs are entire.
* [RankOneCharacters](RankOneCharacters.lean) constructs the cuspidal vectors
  attached to any two finite-order idele-class characters. In rank one
  their normalized pairing is exactly Tate's scalar continuation on the
  whole plane, scaled by the actual quotient Haar mass. With the standard
  test its pole at one occurs if and only if the two characters are equal.
* [UnitaryTwist](UnitaryTwist.lean) also permits any real imaginary-norm
  parameter. It identifies the twist with the actual shifted Mellin kernel.
  Its poles are characterized at every spectral parameter by the two translated boundary points, the Petersson form and the two test values. This does not recover an arbitrarily assigned central character from the norm-one restriction.

For cuspidal vectors in rank at least two the Petersson corollaries assume the stated decay; no nonzero cuspidal witness is constructed in that range. A pole criterion for equivalence of two independently given representations is not asserted.

The compact-vector averaging is expressed separately from the analytic
kernel. The global Whittaker unfolding below is a separate theorem;
Euler product factorization, arbitrary exceptional-place nonvanishing,
the strong multiplicity-one theorem and converse theorems are not
consequences of the meromorphic pairing alone.

The integrated numerator and initial height estimates are adapted from the
[MIT-licensed formalization](https://github.com/autonomy414941/truth-mines/blob/3c6fb717cd2b2e3564ee78ec2c31c21de7f97818/TruthMines/Core/NumberTheory/Automorphic/Global/RankinSelberg.lean).

## Global unfolding, partial Euler products, and Hilbert Schur dichotomy

The following modules build directly on the package above, `Global/WhittakerPeriod.lean`,
`Global/CompressedCharacter.lean`, `Global/CuspidalSummand.lean`,
`RankinSelberg/UnramifiedEqualRank.lean`, and `SatakeEulerUniqueness.lean`:

* [WhittakerUnfolding](WhittakerUnfolding.lean) proves the classical global
  unfolding theorems of Jacquet–Shalika (1981, I, §4.4–4.5):
  - **All-rank mirabolic unfolding** (`mirabolicDomain_integrable_ae`,
    `globalRankinSelberg_mirabolic_unfolding`): for every rank `n + 1 ≥ 1`,
    Schwartz–Bruhat test `Φ`, Hecke character `ω`, rapid-input functions
    `φ₁, φ₂`, and `s : ℂ` with `3 < s.re`, the global pairing unfolds from
    `GL_{n+1}(K) \ GL_{n+1}^1(𝔸_K)` to
    `P_{n+1}(K) \ GL_{n+1}^1(𝔸_K) × (K^× \ 𝔸_K^×)` using the explicit
    fundamental domain `mirabolicDomain` (`isFundamentalDomain_mirabolicDomain`)
    and the unconditional small-idele absolute majorant
    `tsum_norm_rowScaleRight_le_one_le`. The threshold `3 < s.re` comes from
    the `|t|^{-3n}` majorant, not from the natural convergence range `1 < s.re`.
  - **Rank-two Whittaker unfolding**
    (`rankTwo_inner_unipotent_eq_whittaker_tsum`,
    `globalRankinSelberg_rankTwo_whittaker_unfolding`): for `GL_2`, combining
    mirabolic unfolding with an unconditional `L²(K \ 𝔸_K)` Fourier–Parseval
    expansion built from `Arith.Thesis.span_dense` and `Adele.psi_separates`,
    Bessel's inequality and AM–GM on the diagonal tiles, and general Weil
    integration unfolds the pairing unconditionally (with no external
    integrability or summability hypotheses) to the global Whittaker integral
    over `K^× \ 𝔸_K^× × N_2(𝔸_K) \ GL_2^1(𝔸_K)` with exact Haar constant `1`.
  - **Witness:** `globalRankinSelberg_mirabolic_unfolding_witness_rankOne`.

* [AllRankWhittakerUnfolding](AllRankWhittakerUnfolding.lean) closes the
  full compact-column descent in every positive rank, over every number
  field, in the same norm-one formulation of the global integral:
  - `globalRankinSelberg_whittaker_unfolding` uses mixed compact Fourier
    Parseval on the actual rational stages, with the first form cuspidal
    and the second continuous and rationally left invariant. The norm-one
    forms are the existing rapid inputs, and the first form's cuspidality
    is the existing genuine vanishing-constant-term condition.
  - `lintegral_whittakerQuotient_diagonal_eq` is exact weighted Parseval
    for the cuspidal diagonal; `lintegral_whittakerQuotient_pair_le_diagonals`
    gives the absolute mixed bound by two terminal diagonal integrals
    even for general continuous, rationally invariant inputs. The
    normalized compact rational radical averages induce the exact
    closed-subgroup Weil measure, without a freely chosen section measure.
  - `integrable_globalRankinSelberg_whittaker` proves joint absolute
    convergence, and `globalRankinSelberg_whittaker_product_integral`
    identifies the original zeta pairing with a single Bochner integral
    on `N(𝔸_K) \ GL_n^1(𝔸_K)` times the chosen principal-idele
    fundamental-domain slice in the idele group, with the existing normalized
    unipotent Haar and restricted multiplicative Haar measure. The row test is
    not asserted invariant under changing the idele representative alone. The inherited conservative
    range is `3 < s.re`. This is the normalized unfolding of
    Jacquet–Shalika I, §4.4–4.5, pp. 550–551, (4)–(5), not a pointwise
    absolutely convergent Fourier expansion, the full-group Euler
    factorization, a natural-half-plane improvement, or the spectral
    nonvanishing/strong-multiplicity-one theorem.

* [EulerProductAndSchur](EulerProductAndSchur.lean) establishes two foundation
  components connecting `Global/RankinSelberg/`,
  `RankinSelberg/UnramifiedEqualRank`, `Global/WhittakerPeriod`,
  `Global/CompressedCharacter`, `Global/CuspidalSummand`, and
  `SatakeEulerUniqueness`:
  - **Partial Rankin–Selberg Euler products** (`partialRankinSelbergL`):
    defined as a raw `∏'`, valid as an Euler product only in its half-plane of
    absolute convergence `Re(s) > σ₀ + τ₀ + 1` (not a meromorphic continuation;
    outside convergence Mathlib's `tprod_eq_one_of_not_multipliable` returns
    `1`). Within that half-plane we prove agreement outside `S`
    (`partialRankinSelbergL_eq_of_eq_outside`), absolute convergence and
    nonvanishing (`partialRankinSelbergL_hasProd_and_ne_zero`), holomorphy
    (`partialRankinSelbergL_analyticAt`), positivity for Hermitian self-pairs
    on real `σ > 2 σ₀ + 1` (`partialRankinSelbergL_self_real_ge_one`),
    restriction compatibility between `globalGenericChar` and
    `StandardCharacter.standardGenericCharacter`
    (`globalGenericChar_comp_placeUnipotentEmbed_eq_standardGeneric`), and
    local–global matching of each unramified factor with the normalized local
    equal-rank integral (`equalRankZeta_unramified_represented`,
    `partialRankinSelbergL_eq_prod_unramifiedEqualRank`).
  - **Unconditional Hilbert Schur dichotomy**
    (`cuspidalSummand_unitaryEquiv_or_orthogonal`,
    `adelicSatake_iff_of_unitaryEquiv`): any two nonzero closed irreducible
    `cuspHilbertAction`-invariant subspaces of `cuspHilbert μ` are either
    unitarily equivalent as `AdelicGL (n + 1) K`-representations (sharing
    identical `IsAdelicSatakeParameter`s at every finite place) or orthogonal
    in the Petersson inner product.
  - **Witnesses:** `partialRankinSelbergL_witness_trivial` and
    `cuspidalSummand_dichotomy_witness_rankOne` (the one-dimensional closed
    `cuspHilbertAction`-invariant irreducible line spanned by `rankOneUnitCusp μ`
    for every unitary central character `χ : Multiplicative ℝ →* Circle`).

* [IntrinsicFactorization](../Whittaker/IntrinsicFactorization.lean) and
  [IntrinsicWhittakerEuler](IntrinsicWhittakerEuler.lean) prove the actual
  good-place Whittaker factorization and the convergent partial product, rather
  than assuming a principal-series realization or separately chosen local
  labels:
  - `IsSphericalWhittaker.casselmanShalika` proves the intrinsic
    Casselman–Shalika formula on the native finite-place group, with arbitrary
    value at the identity, including zero, repeated roots, and all integral
    torus weights. `IsSphericalWhittaker.eq_of_one_eq` gives uniqueness for
    the actual native Hecke eigenfunctions with fixed identity value.
    `intrinsicEqualRankZeta_tensor` and
    `intrinsicEqualRankZeta_normalized_hermitian` evaluate the corresponding
    genuine quotient integrals with the existing Haar and additive-character
    normalizations.
  - `cuspConstituent_exists_intrinsicWhittakerFactorization` constructs a
    nonzero rapid Petersson representative in every nonzero irreducible
    cuspidal summand, fixed simultaneously by the hyperspecials on a
    cofinite set. Its actual global Whittaker function is the product of
    the normalized local factors there and its actual restriction to the
    remaining places. The parameters are the intrinsic Satake parameters
    of the representation. The proof uses the native Hecke action and
    continuity on the actual restricted product, not a presumed global
    tensor-product presentation.
  - `IsAdelicSatakeParameter.eigenvalue_growth` derives the uniform coarse
    root bound `|α| ≤ q^(N + N² + 1)` at the good places directly from the
    unitary Hecke action, Schubert-cell cardinalities and Mathlib's Cauchy
    root bound, with no Ramanujan hypothesis.
    `partialRankinSelbergL_hasProd_intrinsicWhittaker` identifies the
    convergent product of normalized Hermitian local integrals with the
    nonzero partial Euler product for the actual contragredient on
    `Re(s) > 2(N + N² + 1) + 1`. This conservative convergence range
    is not the sharp analytic range.
  - **Literature:** Casselman–Shalika,
    [Theorem 5.4 and Lemma 5.1](https://numdam.org/item/CM_1980__41_2_207_0.pdf#page=22);
    Jacquet–Shalika, *On Euler products and the classification of automorphic
    representations*, I (1981), Proposition 2.3, and II (1981),
    [§1.3, §1.4(3), pp. 780–781](https://www.math.columbia.edu/~hj/On%20Euler%20products%20II.pdf#page=5),
    [§2.2, p. 792](https://www.math.columbia.edu/~hj/On%20Euler%20products%20II.pdf#page=17).
    These normalized local factors now enter the actual global product
    comparison below.

* [GlobalEulerProduct](GlobalEulerProduct.lean) and
  [CuspidalEulerProduct](CuspidalEulerProduct.lean) connect the established
  global unfolding directly to the convergent partial Euler product:
  - [FullGroupTransport](FullGroupTransport.lean) identifies the norm-one
    unipotent quotient times the logarithmic real line with integration
    using the product of genuine local Weil cutoffs on the full adelic
    group. [CentralLineTransport](CentralLineTransport.lean) proves the
    requisite positive finite normalization of the idele class Mellin
    direction, including its scalar translation of the unipotent quotient.
  - `exists_globalRankinSelberg_fullWhittakerIntegral` in
    [FullWhittakerKernel](FullWhittakerKernel.lean) proves the exact
    full-group integral identity, with a normalization independent of
    the test, forms and complex parameter.
  - `globalRankinSelberg_partial_euler_product` proves the actual global
    integral is that fixed Haar constant times the finite joint exceptional
    Haar integral times the intrinsic partial Rankin–Selberg L-function
    on the above conservative convergence half-plane. The exceptional
    integral is absolutely convergent; its factor need not be assumed
    nonzero, nor need it decompose into individually selected local
    integrals.
  - `cuspidalConstituents_exists_euler_product` gives this identity for
    nonzero rapid Petersson representatives of any two genuine nonzero
    irreducible cuspidal constituents with finite-order central-character
    ratio. The good-place data and the Satake parameters are derived from
    the actual unitary actions, not supplied as a global factorization
    assumption. The finite-order ratio restriction matches the current
    `CFT.Hecke` integration interface.
  - **Literature:** Jacquet–Shalika, II (1981), Proposition 3.6,
    [proof, pp. 802–804](https://www.math.columbia.edu/~hj/On%20Euler%20products%20II.pdf#page=27).
    This formalizes the global product comparison on the stated convergence
    half-plane, retaining a joint finite exceptional factor, not the
    subsequent meromorphic pole theorem.

* [CuspidalCompactMirabolicTests](CuspidalCompactMirabolicTests.lean)
  constructs a simultaneous compact mirabolic realization of two genuine
  nonzero irreducible Petersson cuspidal constituents over any number field
  and at any positive rank. The principal declaration
  `cuspidalConstituents_exists_compact_mirabolic_tests` derives the cofinite
  intrinsic Satake and spherical Whittaker data, allowing any prespecified
  finite exclusions. For the same two normalized actual global cusp vectors,
  it constructs common compactly supported multipliers modulo the upper
  unipotent subgroup on the genuine mirabolic groups at **every** excluded
  place, not just one local model at a time.
  - [WeightedQuotientHeight](WeightedQuotientHeight.lean) and
    [WeightedHeightComparison](WeightedHeightComparison.lean) give a
    submultiplicative symmetric adelic matrix height and its rational
    quotient infimum, with polynomial comparisons to the existing
    quotient height.
  - [WeightedCuspidalGraph](WeightedCuspidalGraph.lean),
    [WeightedCuspidalAction](WeightedCuspidalAction.lean), and
    [WeightedCuspidalContinuity](WeightedCuspidalContinuity.lean) equip
    the actual bounded representatives with closed Banach graphs of
    their weighted pointwise values. Compact averaging preserves rapid
    decay at every power of the quotient height.
  - [WeightedArchimedeanSynthesis](WeightedArchimedeanSynthesis.lean) and
    [RapidMirabolicPlaceFactors](RapidMirabolicPlaceFactors.lean) show
    that the same full Archimedean compact averaging and row Fourier
    synthesis retain smoothness in every graph norm. The local compact
    tests retain both constituents and all previously imposed closed
    factor conditions. [RapidMirabolicSystem](RapidMirabolicSystem.lean)
    imposes the conditions at the entire finite exceptional block and
    at all infinite places, preserving the smooth finite-place vectors.
  - `IsRapidBoundedCusp.hasQuotientHeightMoments` returns all the existing
    weighted square-integrability moments of the same representatives.
  - **Literature:** Jacquet–Shalika, *On Euler Products and the
    Classification of Automorphic Forms II* (1981), §1(1.2), p. 780
    (non-Archimedean compact mirabolic realization), §2, pp. 787–788
    (Archimedean row Fourier construction), and the choice of global and
    local tests in the proof of Proposition 3.6, pp. 802–804
    ([paper](https://www.math.columbia.edu/~hj/On%20Euler%20products%20II.pdf)).
    This is the simultaneous actual realization with rapid and smooth
    representatives, not a meromorphic continuation or pole theorem.

* [CuspidalCompactRowEuler](CuspidalCompactRowEuler.lean) proves the
  genuine partial equal-rank Rankin–Selberg meromorphic continuation
  of Jacquet–Shalika II, Remark 3.8, p.804, for all positive ranks and
  number fields with finite-order central-character ratio. The actual
  cofinal finite exception set and its intrinsic Satake parameters are
  constructed from the nonzero irreducible unitary cuspidal constituents.
  The ordinary Euler product on the guaranteed conservative half-plane
  `Re(s) > 2σ+1`, with `σ=N+N²+1` for rank `N` (not the natural
  abscissa of convergence), continues to a normalized meromorphic
  function on the entire complex plane.
  - The supporting compact joint test uses the native mirabolic row
    section and the actual rapid cuspidal representatives. Its global
    joint integral unfolds and factors into the true partial Euler
    product times the exceptional Mellin factor. The latter is entire
    and strictly positive on the real axis; it is not assumed nonzero.
    For the original classical fixed-vector argument see
    [Jacquet–Shalika II, pp.802–804](https://www.math.columbia.edu/~hj/On%20Euler%20products%20II.pdf#page=27).
  - `cuspidalConstituents_exists_partialL_continuation_on_cofinal`
    supplies the genuine functions on every sufficiently large common
    finite exclusion set, regular at every real point other than 0 and
    1 for the trivial central ratio and at every real point for the
    nontrivial finite-order ratio.

* [CuspidalPartialPoleDichotomy](CuspidalPartialPoleDichotomy.lean),
  `cuspidalConstituents_partialL_exact_order_on_cofinal`, completes the
  genuine real-one pole and nonvanishing dichotomy for the same finite-order
  central-character-ratio scope. For every sufficiently large common finite
  exclusion set, the meromorphic order of the genuine partial equal-rank
  Rankin–Selberg function at 1 is −1 for identical constituents and 0 for
  distinct constituents (holomorphic and nonzero). Constituents are actual
  minimal nonzero invariant closed subspaces of the cuspidal Hilbert space
  with their split-central characters, not abstract Satake labels.
  - The positive nonzero exceptional Mellin factor preserves the
    Petersson residue. [VariablePeterssonResidue](VariablePeterssonResidue.lean)
    and [VariablePartialPole](VariablePartialPole.lean) prove the criterion
    from the actual global integral, using the same-vector diagonal pair
    and orthogonality of distinct constituents with the same center.
  - [CuspidalCompactRowSystems](CuspidalCompactRowSystems.lean) constructs
    the two diagonal systems and the cross system on one common cofinal
    finite exclusion set. No nonvanishing or continuation assumption is
    imposed on their local or global factors.
  - [HermitianCombinedEuler](HermitianCombinedEuler.lean) proves
    `CuspidalPartialRSSystems.cross_ne_zero`. The two genuine diagonal
    functions and the cross function and its reflection are the Hermitian
    four-pair Euler product. Its nonnegative logarithmic prime-power
    coefficients and local determinant of modulus one force a finite
    strictly positive abscissa; Landau's theorem prevents a holomorphic
    continuation at that abscissa. A zero of the cross function at one would
    cancel the two diagonal poles and contradict this obstruction.
  - Classical source: [Jacquet–Shalika II](https://www.math.columbia.edu/~hj/On%20Euler%20products%20II.pdf#page=27),
    Proposition 3.6 (printed pp. 802–804) for the Petersson residue, and
    §3.7 (p. 804) for Shahidi's nonvanishing theorem. The real-one proof
    uses the four-product positivity argument described by
    [Sarnak, *Nonvanishing of L-functions on Re(s)=1*, §1, (5)](https://publications.ias.edu/sites/default/files/ShalikaBday2002.pdf#page=3),
    rather than Shahidi's Eisenstein-series proof.

**Scope boundaries.** The arbitrary infinite-order central-character-ratio
extension, nonvanishing on the entire line Re(s)=1, unequal ranks, completed
local factors, and converse theorems remain separate steps. Strong
multiplicity one is established independently in
[Global/Whittaker/StrongMultiplicityOne.lean](../Whittaker/StrongMultiplicityOne.lean).
