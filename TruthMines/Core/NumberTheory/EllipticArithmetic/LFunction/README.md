# Elliptic-Curve and Weight-Two Cusp-Form L-Functions

This directory contains `TruthMines/Core` infrastructure for rational elliptic-curve local Euler
factors, number-field Hasse–Weil L-series Euler products and half-plane convergence/non-vanishing,
additive and primitive Dirichlet twists of weight-two cusp forms, Mazur–Tate elements, Iwasawa
cyclotomic coordinates and Amice Mellin transforms on `ℤ_[p]ˣ`, and the analytic continuation,
functional equation, and root-number parity of weight-two cusp-form L-functions.

## Quadratic number-field base change

[QuadraticBaseChange/](QuadraticBaseChange/README.md) proves the actual good-place and corrected
global Euler identities. [FinitePlaceAnalyticUnit](FinitePlaceAnalyticUnit.lean) proves that every
finite Euler factor is a meromorphic function and an analytic unit on Re(s) > 1/2.

## Analytic Continuation, Functional Equation, and Root-Number Parity

The modules below provide standalone graduate-level `TruthMines/Core` infrastructure for the
analytic continuation, functional equation, and root-number parity of weight-two cusp-form
L-functions, building directly on Mathlib's `ModularForm.Λ`, `ModularForm.L`,
`ModularForm.mul_slash_SL2`, `UpperHalfPlane.qExpansion_eq_zero_iff`,
`Complex.differentiable_Gammaℂ_inv`, `CuspFormClass.qExpansion_coeff_zero`,
`CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le`,
`LSeries_eventually_eq_zero_iff'`, `DirichletCharacter.isPrimitive_one_level_one`,
`UpperHalfPlane.coe_specialLinearGroup_apply`, `ModularGroup.denom_apply`,
`ModularGroup.SL_neg_smul`, `ZMod.χ₄`, `MulChar.ringHomComp`, and `Nat.Coprime.mul_gcd`,
and Core's `WeightTwoPrimitiveTwist`, `Automorphic/WeilConverse` (including
`primitive_of_prime_nonprincipal`), and `LargeSieve.norm_gaussSum_sq`:

- **`WeightTwoAnalyticL.lean`**: For any level `N ≥ 1` and native Mathlib cusp form
  `f : CuspForm (Gamma0 N) 2`:
  - `weightTwo_pos`: positivity of the weight `2`.
  - `lseriesSummable_of_mean_sq_bound`, `lseriesSummable_weightTwoCoeffs`,
    `lseriesSummable_twist_weightTwoCoeffs`: absolute convergence on `{s : ℂ | 3 / 2 < s.re}`
    from Mathlib's mean-square cusp-form bound
    `CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le` via dyadic Cauchy–Schwarz (no
    Ramanujan–Petersson or Hasse bound assumed).
  - `completedL`, `analyticL`, `normalizedCompletedL`: entire functions on `ℂ` reusing
    `ModularForm.Λ` and `ModularForm.L`, with `analyticL_eq_LSeries` (for uncompleted `analyticL`)
    and `completedL_eq_dirichletCompletion` (for completed `completedL`) on
    `{s : ℂ | 3 / 2 < s.re}`.
  - `normalizedCompletion_one_eq_completedL`, `completedL_functionalEquation`,
    `completedL_functionalEquation_of_fricke`,
    `normalizedCompletedL_functionalEquation_of_fricke`: Fricke functional equation
    `Λ(f, s) = (-ε) * N^(1 - s) * Λ(f, 2 - s)` and
    `Λ*(f, 2 - s) = (-ε) * Λ*(f, s)` for `IsFrickeEigenform f ε` (`ε ∈ {1, -1}`,
    `frickeMate f = ε • f`, global root number `frickeRootNumber ε = -ε`).
  - `analyticL_eq_zero_iff` (using Mathlib's `LSeries_eventually_eq_zero_iff'`),
    `rootNumber_parity_of_fricke`, `even_analyticOrderAt_iff_of_fricke`,
    `odd_analyticOrderAt_iff_of_fricke`, `analyticL_one_eq_zero_of_rootNumber_neg_one`: for
    `f ≠ 0`, `analyticOrderAt (analyticL f) 1` is finite and satisfies
    `(-1 : ℂ) ^ (analyticOrderAt (analyticL f) 1).toNat = -ε`.
  - `twistedCompletedL`, `twistedAnalyticL`, `twistedNormalizedCompletedL`,
    `twistedFrickeRootNumber`, `twistedCompletedL_eq_dirichletCompletion`,
    `twistedAnalyticL_eq_LSeries`, `twistedCompletedL_functionalEquation_of_fricke`,
    `twistedNormalizedCompletedL_functionalEquation_of_fricke`,
    `norm_twistedFrickeRootNumber_eq_one` (reusing Core's `LargeSieve.norm_gaussSum_sq`),
    `twistedFrickeRootNumber_quadratic`,
    `twistedNormalizedCompletedL_functionalEquation_quadratic`,
    `twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_neg_one`,
    `analyticOrderAt_twistedAnalyticL_one_eq_inv`, `twisted_rootNumber_parity_of_quadratic`:
    entire continuation, `3 / 2 < s.re` Dirichlet-series agreement, functional-equation-scaled
    reflection, unit-modulus root numbers, and quadratic twist root-number parity for primitive
    Dirichlet characters `ψ : DirichletCharacter ℂ q` with `q.Coprime N`. Finite quadratic-twist
    parity (`twisted_rootNumber_parity_of_quadratic`) takes an explicit nonvanishing coprime
    coefficient hypothesis `hnz : ∃ n : ℕ, n.Coprime q ∧ weightTwoCoeffs f n ≠ 0`.

- **`WeightTwoCuspWitness.lean`**: Constructs the explicit cusp form
  `f24(z) = (1 / 4) (θ(2z)² θ(12z)² - θ(4z)² θ(6z)²) : CuspForm (Gamma0 24) 2` directly from
  Mathlib's `jacobiTheta` (with `ZMod.χ₄` lifted via `MulChar.ringHomComp` for the weight-one
  theta transformation character) and proves unconditionally:
  - `f24_apply`, `weightTwoCoeffs_f24_one` (`= 1`), and `f24_ne_zero`;
  - `isFrickeEigenform_f24` (`ε = -1`, global root number `+1`);
  - `completedL_f24_functionalEquation`, `normalizedCompletedL_f24_functionalEquation`, and
    `even_analyticOrderAt_f24_one` (finite even analytic order of `analyticL f24` at `s = 1`);
  - for the primitive quadratic character `chi13 : DirichletCharacter ℂ 13` (defined via
    `MulChar.ringHomComp` of `quadraticChar (ZMod 13)`, with `chi13_apply`, `chi13_inv`, and
    `chi13 (-24) = -1`), `twistedAnalyticL_f24_chi13_one_eq_zero` and
    `odd_analyticOrderAt_f24_chi13_one` (discharging `hnz` explicitly at `n = 1`).

  This witness demonstrates non-vacuousness of `WeightTwoAnalyticL` without proving modularity
  of an elliptic curve. Outside `Core`, the legacy package
  `TruthMines/Results/CyclicCubicTwoPartBsd/X024ModularFormAndPeriod.lean` (lines 1003–1589, with
  `x024CuspForm` at line 1502) contains the same underlying level-24 theta-product formula and
  parallel helper names, plus a conditional elliptic continuation helper
  (`hasEntireHasseWeilL_of_cuspForm_Gamma0`); `Core` cannot import that package.

## Other Modules in This Directory

- `RationalEuler.lean`, `RationalEulerCoefficients.lean`, `LocalMinimalPolynomials.lean`,
  `LocalEulerMass.lean`: rational elliptic-curve Euler factors and canonical `ℤ_[p]` local
  minimal-model power series.
- `HasseWeilLSeries.lean`: number-field Hasse–Weil `L`-series on Mathlib's
  `WeierstrassCurve.LFunction` / `WeierstrassCurve.LSeries`, proving adic-completion residue-field
  identification (`adicCompletionResidueFieldEquiv`,
  `card_residueField_adicCompletionIntegers_eq_absNorm`,
  `northcott_card_residueField_adicCompletionIntegers`), uniform local Euler coefficient bounds
  from `LocalReduction/HasseBound.lean` (`abs_localPowerSeries_coeff_le`,
  `hasSum_localPowerSeries_eval`), global coefficient bounds and `{3 / 2 < s.re}` analyticity
  (`abs_numberField_LFunction_le_zeta_pow_mul_sqrt`, `abs_LFunction_le_card_divisors_mul_sqrt`,
  `abscissaOfAbsConv_numberField_LFunction_le`, `analyticOnNhd_numberField_LSeries`), and the
  convergent Euler product and non-vanishing on `{3 / 2 < s.re}`
  (`numberFieldEulerFactor`, `summable_norm_numberFieldEulerFactor_sub_one`,
  `hasProd_numberFieldEulerFactor_LSeries`, `weierstrassLSeries_eq_tprod_numberFieldEulerFactor`,
  `weierstrassLSeries_ne_zero`).
- `WeightTwoAdditiveTwist.lean`, `WeightTwoPrimitiveTransport.lean`,
  `WeightTwoPrimitiveTwist.lean`: additive and primitive Dirichlet twists of weight-two cusp
  forms, Mellin completions, and twisted Fricke functional equations.
- `WeightTwoComplexPeriods.lean`, `WeightTwoCuspTransport.lean`, `WeightTwoFrickePeriods.lean`,
  `WeightTwoHeckePeriods.lean`, `WeightTwoPStabilization.lean`: complex periods, positive-determinant
  rational `GL₂(ℚ)` period covariance (`cuspPeriodValue_rationalTranslate`,
  `cuspPeriodValue_diff_rationalTranslate`), analytic-integral Fricke period compatibility and
  involution (`complexPeriodSymbol_frickeMate`, `complexPeriodSymbol_fricke_eigenvalue_iff`,
  `frickeMate_frickeMate`), unramified Hecke periods, and `p`-stabilization with ramified `U_p`
  period compatibility (`complexPeriodMap_cuspFormUp`).
- `OrdinarySymbolMeasure.lean`, `OrdinaryCharacterInterpolation.lean`, `MazurTateElements.lean`,
  `MazurTateConductorNorms.lean`, `MazurTateBirch.lean`, `MazurTateCharacterFunctorial.lean`,
  `MazurTateImprimitive.lean`, `MazurTatePrimitiveReduction.lean`,
  `MazurTateAnalyticReduction.lean`, `MazurTateFricke.lean`, `MazurTateParity.lean`: ordinary
  modular-symbol measures, Mazur–Tate elements, arbitrary-conductor good and ramified norm laws
  (`projectTheta_good_coprimeConductor`, `projectTheta_good_dvdConductor`,
  `projectTheta_ramified_coprimeConductor`, `projectTheta_ramified_dvdConductor`), Birch's complex
  interpolation formula (`complexCharacterEvaluation_thetaAtConductor_eq_gauss_mul`), character
  functoriality and imprimitive recurrences, universal Hecke-algebra reduction to the primitive
  conductor (`exists_symbolPrimeAlgebra_reduce_to_conductor`,
  `complexCharacterEvaluation_theta_eq_primitive_twist_of_analytic_transform`), Fricke reciprocity,
  and augmentation-filtration parity.
- `CyclotomicCoordinate.lean`, `UnitsMellin.lean`: standalone Iwasawa cyclotomic coordinates on
  principal `p`-adic units (`bijective_principalHom`, `principalMulEquiv`, `principalHomeomorph`,
  `generator_topologically_generates`, handling both odd `p` with `γ = 1 + p` and `p = 2` with
  `γ = 5`), convergent character evaluation of Mathlib's Amice transform
  (`hasSum_amiceTransform_character`), clopen coset charts on `ℤ_[p]ˣ` (`residueHomeomorph`), and
  the Amice power-series Mellin transform formula
  for continuous multiplicative characters on `ℤ_[p]ˣ` (`residueMeasure`, `hasSum_residueAmice`,
  `mellin_eq_sum_residueAmice`).

## References

- K. Martin, *Modular Forms*, Theorem 7.3.6 (entire continuation and Fricke functional equation:
  `completedL_functionalEquation`, `completedL_functionalEquation_of_fricke`,
  `normalizedCompletedL_functionalEquation_of_fricke`).
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Springer (2005), §5.10
  (Proposition 5.10.1: Mellin representation, `analyticL_eq_LSeries`,
  `completedL_eq_dirichletCompletion`; Theorem 5.10.2: analytic continuation and functional
  equation, `completedL_functionalEquation_of_fricke`).
- T. Miyake, *Modular Forms*, Springer (1989), §4.3 (Theorem 4.3.12: functional equation for
  primitive Dirichlet twists, `twistedCompletedL_functionalEquation_of_fricke`,
  `twistedNormalizedCompletedL_functionalEquation_of_fricke`).
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  §§14.5, 14.7–14.8 (Hecke `L`-functions, root numbers, and Dirichlet twists:
  `rootNumber_parity_of_fricke`, `twistedFrickeRootNumber_quadratic`,
  `twisted_rootNumber_parity_of_quadratic`).
- J.-P. Serre, *A Course in Arithmetic*, GTM 7, Springer (1973), Ch. II, §3.2, Proposition 8
  (principal-unit structure of `ℤ_[p]ˣ`: `bijective_principalHom`, `principalMulEquiv`,
  `generator_topologically_generates`).
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer (1997),
  §§5.1, 7.1, 12.1–12.2 (Theorem 12.4) (cyclotomic coordinates on `ℤ_[p]ˣ` and power-series representation of
  `p`-adic measures: `bijective_principalHom`, `hasSum_amiceTransform_character`,
  `mellin_eq_sum_residueAmice`).
- Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180, and P. Colmez,
  *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.2 (Amice transform character
  evaluation: `hasSum_amiceTransform_character`).
- B. Mazur, J. Tate, and J. Teitelbaum, *On p-adic analogues of the conjectures of Birch and
  Swinnerton-Dyer*, Invent. Math. 84 (1986), §§I.8 (8.6), I.11–I.13 (Birch interpolation formula
  `complexCharacterEvaluation_thetaAtConductor_eq_gauss_mul`; Mellin transform of a `p`-adic
  measure on `ℤ_[p]ˣ` by residue cosets: `hasSum_residueAmice`, `mellin_eq_sum_residueAmice`).
- B. Mazur and J. Tate, *Refined conjectures of the "Birch and Swinnerton-Dyer type"*, Duke Math.
  J. 54 (1987), §1.2, and K. Ota, *On the rank-part of the Mazur–Tate refined conjecture for higher
  weight modular forms*, Ann. Inst. Fourier 68 (2018), Proposition 2.2(1) (arbitrary-conductor
  Mazur–Tate norm laws and primitive-conductor character reduction:
  `projectTheta_good_coprimeConductor`, `projectTheta_good_dvdConductor`,
  `projectTheta_ramified_coprimeConductor`, `projectTheta_ramified_dvdConductor`,
  `exists_symbolPrimeAlgebra_reduce_to_conductor`,
  `complexCharacterEvaluation_theta_eq_primitive_twist_of_analytic_transform`).
- W. Stein, *Modular Forms: A Computational Approach*, AMS GSM 79 (2007), Proposition 1.38 and
  §§2.4, 8.3 (change of variables for the period pairing, Fricke compatibility, and ramified `U_p`:
  `cuspPeriodValue_diff_rationalTranslate`, `complexPeriodSymbol_frickeMate`, `weightTwoUp`,
  `complexPeriodMap_cuspFormUp`).
- H. Hasse, *Zur Theorie der abstrakten elliptischen Funktionenkörper. I–III*, J. Reine Angew.
  Math. 175 (1936), 55–62, 69–88, 193–208, and J. H. Silverman, *The Arithmetic of Elliptic
  Curves*, 2nd ed., GTM 106, Springer (2009), Ch. V, Theorem 1.1 (characteristic-free Hasse bound:
  `LocalReduction/HasseBound.lean` `hasse_bound_finiteField`, `hasse_bound_primeField_strict`).
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009),
  Appendix C, §16, and J.-P. Serre, *Facteurs locaux des fonctions zêta des variétés algébriques*,
  Séminaire Delange–Pisot–Poitou (1969/70), Exp. 19 (number-field Hasse–Weil `L`-series Euler
  product, absolute convergence, analyticity, and non-vanishing on `{3 / 2 < s.re}`:
  `abs_numberField_LFunction_le_zeta_pow_mul_sqrt`, `abscissaOfAbsConv_numberField_LFunction_le`,
  `analyticOnNhd_numberField_LSeries`, `hasProd_numberFieldEulerFactor_LSeries`,
  `weierstrassLSeries_eq_tprod_numberFieldEulerFactor`, `weierstrassLSeries_ne_zero`).


### Elliptic permutation Artin formalism

Given an equality of characters of finite sums of induced trivial
representations of actual intermediate number fields, the corresponding
local Artin polynomials determine equal multisets of residue degrees.
At each place where the chosen integral equation has unit discriminant,
the actual elliptic Euler factors are therefore equal, by the isomorphism
of finite residue extensions of equal degree.
For arbitrary elliptic equations over number fields this gives a
global product relation up to a finite central analytic unit, and exact
identities of the central orders of any meromorphic continuations.

* [ArtinResidueRelation](../../Arith/Artin/ArtinResidueRelation.lean):
  residue degrees of native Artin permutation representations.
* [CosetFixedPoints](../../Arith/Artin/CosetFixedPoints.lean): shared fixed
  coset counts and their transport through a surjection, also used by
  the existing zeta-order arguments.
* [ActualGaloisPermutation](../../Arith/Artin/ActualGaloisPermutation.lean):
  exact fixed-subfield permutation characters through the native subgroup identities.
* [GoodFactorByDegree](GoodFactorByDegree.lean) and
  [EllipticPermutationEuler](EllipticPermutationEuler.lean): the
  actual good reduction and local elliptic product comparison.
* [PermutationGlobalEuler](PermutationGlobalEuler.lean) and
  [PermutationOrders](PermutationOrders.lean): global central-unit
  correction (exposed as the quotient of two finite products at primes
  dividing the discriminant of a chosen integral equation) and exact
  weighted central-order relations.
* [PermutationFixedFieldDescent](PermutationFixedFieldDescent.lean):
  direct central-order relations for genuine finite Galois fixed fields,
  and construction of the base meromorphic continuation by a
  coefficient-one trivial-character relation using just the indicated fields.
* [AnalyticGerm](../BSD/AnalyticGerm.lean): shared finite-order and
  normal-form continuation lemmas, valid before central holomorphy.

The classical reference is T. and V. Dokchitser,
*Regulator constants and the parity conjecture*, Example 2.6
([arXiv:0709.2852](https://arxiv.org/abs/0709.2852)); see also T. Dokchitser,
*Notes on the parity conjecture*, Definition 3.4, the Artin formalism
immediately following it, and Remark 4.3
([arXiv:1009.5389](https://arxiv.org/abs/1009.5389)).
The current order identities need only the corrected Euler relation;
the stronger uncorrected equality at all bad primes, potential
automorphy, and group-specific non-solvable holomorphy thresholds are
not claimed by this chapter.

### Characteristic roots over finite extensions

[LocalReduction/FrobeniusTrace](../LocalReduction/FrobeniusTrace.lean)
proves the genuine finite-field elliptic point-count formula of
Silverman, *The Arithmetic of Elliptic Curves*, second edition, Chapter
V, Theorem 2.3.1(a), in every characteristic. For every elliptic
Weierstrass curve over a finite field of cardinality q and every
finite extension of degree n, the actual point count is q^n + 1 minus
the nth power sum of the two conjugate roots of the Frobenius
quadratic. Their absolute values are both the square root of q;
repeated roots are allowed. The proof uses exact function-field
degree multiplicativity, the Hasse-point-count polarization and its
degree-zero radical, and the actual coefficient extension. The
integral power sum is the evaluation of the first-kind Dickson
polynomial already defined in Mathlib.

[GoodFiniteFieldEulerRoots](GoodFiniteFieldEulerRoots.lean) identifies
the native inverse good Euler polynomial of the actual base-changed
curve with the product (1-α^n X)(1-β^n X). Over the complex numbers
the powers α^n, β^n are its reciprocal roots. This is an arbitrary finite extension, not just a
quadratic or fixed-degree comparison. The result does not assert
the endomorphism-ring identity of Silverman's part (b), an equality
of bad-reduction local factors, or global analytic continuation.


### Abelian elliptic Euler products

[AbelianBaseChange/README](AbelianBaseChange/README.md) describes the
actual all-good-prime abelian Hecke-twist factorization and the exact
finite central-unit corrections, normal convergence in the Hasse
half-plane, and central-order additivity for genuine continuations.
No bad-prime tensor identity or unconditional analytic continuation
is assumed or claimed.
