# Elliptic-Curve and Weight-Two Cusp-Form L-Functions

This directory contains `TruthMines/Core` infrastructure for rational elliptic-curve local Euler
factors, additive and primitive Dirichlet twists of weight-two cusp forms, Mazur–Tate elements,
and the analytic continuation, functional equation, and root-number parity of weight-two
cusp-form and modular rational elliptic-curve L-functions.

## Analytic Continuation, Functional Equation, and Root-Number Parity

The modules below implement Track 2 (`elliptic-iwasawa`, item 2) from
`TruthMines/Core/FOUNDATIONS.md` on top of Mathlib's `WeierstrassCurve.LFunction`,
`WeierstrassCurve.LSeries`, `ModularForm.Λ`, and `ModularForm.L`, and Core's
`WeightTwoPrimitiveTwist` and `RationalEulerCoefficients`:

- **`WeightTwoAnalyticL.lean`**: For any level `N ≥ 1` and native Mathlib cusp form
  `f : CuspForm (Gamma0 N) 2`:
  - `lseriesSummable_of_mean_sq_bound`, `lseriesSummable_weightTwoCoeffs`,
    `lseriesSummable_twist_weightTwoCoeffs`: absolute convergence on `{s : ℂ | 3 / 2 < s.re}`
    from Mathlib's mean-square cusp-form bound
    `CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le` via dyadic Cauchy–Schwarz (no
    Ramanujan–Petersson or Hasse bound assumed).
  - `completedL`, `analyticL`, `normalizedCompletedL`: entire functions on `ℂ` reusing
    `ModularForm.Λ` and `ModularForm.L`, with `analyticL_eq_LSeries` and
    `completedL_eq_dirichletCompletion` on `{s : ℂ | 3 / 2 < s.re}`.
  - `normalizedCompletion_one_eq_completedL`, `completedL_functionalEquation`,
    `completedL_functionalEquation_of_fricke`,
    `normalizedCompletedL_functionalEquation_of_fricke`: Fricke functional equation
    `Λ(f, s) = (-ε) * N^(1 - s) * Λ(f, 2 - s)` and
    `Λ*(f, 2 - s) = (-ε) * Λ*(f, s)` for `IsFrickeEigenform f ε` (`ε ∈ {1, -1}`,
    `frickeMate f = ε • f`, global root number `frickeRootNumber ε = -ε`).
  - `analyticL_eq_zero_iff`, `rootNumber_parity_of_fricke`,
    `even_analyticOrderAt_iff_of_fricke`, `odd_analyticOrderAt_iff_of_fricke`,
    `analyticL_one_eq_zero_of_rootNumber_neg_one`: for `f ≠ 0`, `analyticOrderAt (analyticL f) 1`
    is finite and satisfies `(-1 : ℂ) ^ (analyticOrderAt (analyticL f) 1).toNat = -ε`.
  - `twistedCompletedL`, `twistedAnalyticL`, `twistedNormalizedCompletedL`,
    `twistedFrickeRootNumber`, `twistedAnalyticL_eq_LSeries`,
    `twistedCompletedL_functionalEquation_of_fricke`,
    `twistedNormalizedCompletedL_functionalEquation_of_fricke`,
    `norm_twistedFrickeRootNumber_eq_one`, `twistedFrickeRootNumber_quadratic`,
    `twistedNormalizedCompletedL_functionalEquation_quadratic`,
    `twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_neg_one`,
    `analyticOrderAt_twistedAnalyticL_one_eq_inv`, `twisted_rootNumber_parity_of_quadratic`:
    entire continuation, `3 / 2 < s.re` Dirichlet-series agreement, functional equation,
    unit-modulus root numbers, and quadratic twist root-number parity for primitive Dirichlet
    characters `ψ : DirichletCharacter ℂ q` with `q.Coprime N`.

- **`ModularEllipticLFunction.lean`**: Packages an explicit modularity datum
  `ModularEllipticWitness E` attaching `E : WeierstrassCurve ℚ` (`[E.IsElliptic]`) to a cusp form
  `f : CuspForm (Gamma0 N) 2` matching `E.LFunction` on all positive integers and carrying its
  Fricke eigenvalue `ε ∈ {1, -1}`. **Scope note:** this module takes modularity as an explicit
  input structure and does *not* prove the Modularity Theorem itself. From that datum it proves:
  - `weightTwoCoeffs_eq_LFunction` and `weightTwoCoeffs_prime_pow_eq_padic` (connecting directly
    to `RationalEuler.ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff`);
  - `differentiable_completedL`, `differentiable_normalizedCompletedL`,
    `differentiable_analyticL`, `lseriesSummable_of_three_halves_lt_re`,
    `analyticL_eq_LSeries` (`M.analyticL s = E.LSeries s` for `3 / 2 < s.re`), and
    `eq_analyticL_of_entire_eqOn_LSeries`;
  - `completedL_functionalEquation`, `normalizedCompletedL_functionalEquation`,
    `analyticL_one_eq_zero_of_rootNumber_eq_neg_one`, `analyticOrderAt_analyticL_one_ne_top`,
    `rootNumber_parity`, `even_analyticOrderAt_iff`, `odd_analyticOrderAt_iff`;
  - `twistedAnalyticL_eq_LSeries`, `twistedCompletedL_functionalEquation`,
    `twistedNormalizedCompletedL_functionalEquation`,
    `twistedNormalizedCompletedL_functionalEquation_quadratic`,
    `twistedAnalyticL_one_eq_zero_of_quadratic_rootNumber_eq_neg_one`,
    `analyticOrderAt_twistedAnalyticL_one_eq_inv`, and `twisted_rootNumber_parity_of_quadratic`
    (with no extra nonvanishing assumption, since `E.LFunction 1 = 1`).

- **`WeightTwoCuspWitness.lean`**: Constructs the explicit cusp form
  `f24(z) = (1 / 4) (θ(2z)² θ(12z)² - θ(4z)² θ(6z)²) : CuspForm (Gamma0 24) 2` directly from
  Mathlib's `jacobiTheta` and proves unconditionally:
  - `weightTwoCoeffs_f24_one` (`= 1`) and `f24_ne_zero`;
  - `isFrickeEigenform_f24` (`ε = -1`, global root number `+1`);
  - `completedL_f24_functionalEquation`, `normalizedCompletedL_f24_functionalEquation`, and
    `even_analyticOrderAt_f24_one`;
  - for the primitive quadratic character `chi13 : DirichletCharacter ℂ 13` with
    `chi13 (-24) = -1`, `twistedAnalyticL_f24_chi13_one_eq_zero` and
    `odd_analyticOrderAt_f24_chi13_one`.

  This witness demonstrates non-vacuousness of `WeightTwoAnalyticL` without proving modularity
  of an elliptic curve.

## Other Modules in This Directory

- `RationalEuler.lean`, `RationalEulerCoefficients.lean`, `LocalMinimalPolynomials.lean`,
  `LocalEulerMass.lean`: rational elliptic-curve Euler factors and canonical `ℤ_[p]` local
  minimal-model power series.
- `WeightTwoAdditiveTwist.lean`, `WeightTwoPrimitiveTransport.lean`,
  `WeightTwoPrimitiveTwist.lean`: additive and primitive Dirichlet twists of weight-two cusp
  forms, Mellin completions, and twisted Fricke functional equations.
- `WeightTwoComplexPeriods.lean`, `WeightTwoHeckePeriods.lean`, `WeightTwoPStabilization.lean`:
  complex/Hecke periods and `p`-stabilization of weight-two cusp forms.
- `OrdinarySymbolMeasure.lean`, `OrdinaryCharacterInterpolation.lean`, `MazurTateElements.lean`,
  `MazurTateFricke.lean`, `MazurTateParity.lean`: ordinary modular-symbol measures and Mazur–Tate
  elements.
