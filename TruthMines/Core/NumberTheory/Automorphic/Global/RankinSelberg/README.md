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
kernel. Full global Whittaker unfolding (§4.5), Euler products, general
archimedean twists, the strong multiplicity-one theorem and converse
theorems are not consequences of this package alone.

The integrated numerator and initial height estimates are adapted from the
[MIT-licensed formalization](https://github.com/autonomy414941/truth-mines/blob/3c6fb717cd2b2e3564ee78ec2c31c21de7f97818/TruthMines/Core/NumberTheory/Automorphic/Global/RankinSelberg.lean).

## Global unfolding, partial Euler products, and Strong Multiplicity One

Two modules build directly on the package above, `Global/WhittakerPeriod.lean`,
`Global/CompressedCharacter.lean`, `Global/CuspidalSummand.lean`,
`RankinSelberg/UnramifiedEqualRank.lean`, `SatakeEulerUniqueness.lean`, and
`Arith/Thesis/L`:

* [WhittakerUnfolding](WhittakerUnfolding.lean) proves the classical global
  unfolding theorems of Jacquet–Shalika (1981, I, §4.4–4.5):
  - **All-rank mirabolic unfolding** (`globalRankinSelberg_mirabolic_unfolding`):
    for every rank `n + 1 ≥ 1`, Schwartz–Bruhat test `Φ`, Hecke character `ω`,
    rapid-input functions `φ₁, φ₂`, and `s : ℂ` with `3 < s.re`, the global
    pairing unfolds from `GL_{n+1}(K) \ GL_{n+1}^1(𝔸_K)` to
    `P_{n+1}(K) \ GL_{n+1}^1(𝔸_K) × (K^× \ 𝔸_K^×)` using the explicit
    fundamental domain `mirabolicDomain` (`isFundamentalDomain_mirabolicDomain`)
    and the unconditional small-idele absolute majorant
    `tsum_norm_rowScaleRight_le_one_le`.
  - **Rank-two Whittaker unfolding**
    (`rankTwo_inner_unipotent_eq_whittaker_tsum`,
    `globalRankinSelberg_rankTwo_whittaker_unfolding`): for `GL_2`, combining
    mirabolic unfolding with `WhittakerPeriod.rankTwo_fourierWhittaker_expansion`,
    Parseval on `N_2(K) \ N_2(𝔸_K)`, and general Weil integration unfolds the
    pairing to the global Whittaker integral over
    `K^× \ 𝔸_K^× × N_2(𝔸_K) \ GL_2^1(𝔸_K)` with exact Haar constant `1`.
  - **Witness:** `globalRankinSelberg_mirabolic_unfolding_witness_rankOne`.

* [EulerProductAndSMO](EulerProductAndSMO.lean) establishes four components
  towards Jacquet–Shalika (1981, II, Theorem 4.4):
  - **Partial Rankin–Selberg Euler products** (`partialRankinSelbergL`):
    agreement outside `S` (`partialRankinSelbergL_eq_of_eq_outside`), absolute
    convergence and nonvanishing (`partialRankinSelbergL_hasProd_and_ne_zero`),
    holomorphy on `Re(s) > σ₀ + τ₀ + 1` (`partialRankinSelbergL_analyticAt`),
    positivity for Hermitian self-pairs on real `σ > 2 σ₀ + 1`
    (`partialRankinSelbergL_self_real_ge_one`), and local–global matching with
    the normalized unramified equal-rank local integral for the restricted
    `globalGenericChar` (`equalRankZeta_unramified_represented`,
    `partialRankinSelbergL_eq_prod_unramifiedEqualRank`).
  - **Unconditional Hilbert Schur dichotomy**
    (`cuspidalSummand_unitaryEquiv_or_orthogonal`,
    `adelicSatake_iff_of_unitaryEquiv`): any two nonzero closed irreducible
    `cuspHilbertAction`-invariant subspaces of `cuspHilbert μ` are either
    unitarily equivalent as `AdelicGL (n + 1) K`-representations (sharing
    identical `IsAdelicSatakeParameter`s at every finite place) or orthogonal
    in the Petersson inner product.
  - **Jacquet–Shalika II Theorem 4.4 pole-contradiction criterion**
    (`cuspidalSummand_equiv_of_euler_factorization`): combining
    `cuspPair_self_simplePole`, `cuspPair_entire_of_orthogonal`,
    `partialRankinSelbergL_eq_of_eq_outside`, and the Hilbert Schur dichotomy,
    cofinite agreement of unramified Satake parameters together with
    meromorphic factorization of the self- and cross-pairings through
    `partialRankinSelbergL T` at `s = 1` forces unitary equivalence and hence
    equality of Satake parameters at every unramified finite place.
  - **Unconditional `GL_1` Strong Multiplicity One** (`rankOneHecke_smo_tfae`):
    a 5-way `List.TFAE` equating Hecke-character equality, the rank-one
    global Rankin–Selberg pole at `s = 1`, cofinite agreement of unramified
    Satake parameters, cofinite agreement of inverse Euler polynomials, and the
    pole at `s = 1` of a partial Hecke `L`-function.
  - **Witnesses:** `partialRankinSelbergL_witness_trivial`,
    `rankOneHecke_smo_witness`, and
    `cuspidalSummand_dichotomy_witness_rankOne`.

**Scope boundaries.** These modules do not yet close unconditional Strong
Multiplicity One for `n ≥ 2`: `cuspidalSummand_equiv_of_euler_factorization`
takes meromorphic Euler factorization at `s = 1` (and quotient height moments
of the chosen cusp forms) as explicit hypotheses. The remaining gaps for
unconditional `n ≥ 2` are automatic rapid decay of `K_∞`-finite cusp forms,
the global Fourier–Whittaker expansion for `n ≥ 3`, local multiplicity one and
factorizability of global Whittaker functionals, and nonvanishing/analyticity
of the ramified and archimedean local Rankin–Selberg factors at `s = 1`.
