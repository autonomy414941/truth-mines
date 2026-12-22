# Unconditional Nonvanishing, Transcendence, and Joint Algebraic Independence of Supersingular `p`-adic BSD Regulators

This package (`TruthMines/SupersingularPadicBsdRegulator`) formalizes in Lean 4 the unconditional
resolution of the arbitrary-rank supersingular `p`-adic Birch–Swinnerton-Dyer regulator nonvanishing
and transcendence conjectures over `ℚ` across all Mordell–Weil ranks `r ≥ 1` and all odd primes
`p ≥ 3` of good supersingular reduction (`HasGoodSupersingularReductionAt W p`, covering both
`a_p(W) = 0` and the exceptional characteristic-`3` supersingular traces `a₃(W) ∈ {0, ±3}`).

## Headline Results (`Main.lean`)

1. **`algebraicIndependent_bernardi_and_strict_regulators` (Joint Algebraic Independence of
   Bernardi's `σ`-Regulator and the Strict `p`-adic BSD Regulator)**:
   For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd prime `p ≥ 3`
   with `HasGoodSupersingularReductionAt W p`, every `r ≥ 1`, and every `ℤ`-linearly independent
   `r`-tuple `P : Fin r → W.toAffine.Point`, Bernardi's canonical `σ`-height regulator
   `bernardiRegulator W p P` and the Perrin-Riou / Wuthrich / Castella strict `p`-adic regulator
   `strictPadicRegulator W p P` are jointly algebraically independent over `cpAlg p`
   (`ℚ̄ ⊂ ℂ_[p]`) and over `ℚ` (natively inside `ℚ_[p]`).
2. **`perrinRiou_and_bernardi_supersingular_regulator_nonvanishing` (Bernardi–Perrin-Riou's 1993
   Conjecture)**:
   Resolves the supersingular `p`-adic regulator nonvanishing conjecture of D. Bernardi and
   B. Perrin-Riou (*C. R. Acad. Sci. Paris Sér. I Math.* **317** (1993), no. 3, 227–232;
   B. Perrin-Riou, *Ann. Inst. Fourier* **43** (1993), §3.3; F. Sprung, *Compos. Math.* **153**
   (2017), `arXiv:1512.09362v1`, Question 1.3; X. Chang & Y. Xiao, `arXiv:2611.38422v1` (2026),
   where published/arXiv results covered rank `r = 1` via Bertrand 1984 and rank `r = 2` on CM
   curves `y² = x³ + D x` at inert primes; cf. also the recent unreviewed non-Lean Hexagon preprint
   `hexagon:2612.03870v1`, Dec 18, 2026):
   `perrinRiouRegulator W p P ≠ 0`, `Transcendental ℚ (bernardiRegulator W p P)`, and
   `bernardiRegulator W p P ≠ 0` across all `r ≥ 1` and all odd supersingular primes `p ≥ 3`.
3. **`strict_supersingular_regulator_and_gram_determinant_nonvanishing` (Perrin-Riou / Wuthrich /
   Castella Strict Mordell–Weil Regulator Nonvanishing)**:
   Resolves the strict (fine) `p`-adic regulator nonvanishing conjecture (B. Perrin-Riou,
   *Invent. Math.* **115** (1994); C. Wuthrich, *J. Algebraic Geom.* **16** (2007), 201–228;
   F. Castella, `arXiv:2502.19618v2`, Definition 2.3.2, Theorem 2.4.1 & Theorem A; Kundu–Ray
   Conjecture 3.15), unconditionally removing the `Reg_p^str ≠ 0` hypothesis from supersingular
   `p`-adic BSD across all ranks `r = m + 1 ≥ 1` and all odd supersingular primes `p ≥ 3`:
   `Transcendental ℚ (strictPadicRegulator W p P)`, `strictPadicRegulator W p P ≠ 0`, and the
   splitting-invariant `m × m` strict-kernel height Gram determinant on a unimodular `ℤ_[p]`-basis
   of `ker(log_ω : ℤ_[p]^{m+1} → ℚ_[p])` is unconditionally nonzero.
4. **`sprung_tandem_supersingular_regulator_nonvanishing` (Sprung's Chromatic Tandem `♯ / ♭`
   Regulator Nonvanishing)**:
   Proves `sprungTandemRegulator W p φ P ≠ 0` (F. Sprung, *Compos. Math.* **153** (2017),
   `arXiv:1512.09362v1`, Definition 2.4 & Theorem 1.5) for every crystalline Frobenius operator
   `φ` satisfying `IsSupersingularCrystallineFrobenius W p φ`.
5. **`curve37a1_supersingular_regulators_at_three` (Concrete Non-CM Exceptional-Trace Witness)**:
   Unconditionally instantiates Theorems 1–4 on non-CM Cremona `37a1` (`y² + y = x³ - x`,
   `j = 110592 / 37`) with non-torsion point `point37a1 = (0, 0)` at supersingular `p = 3`
   (`apTrace curve37a1 3 = -3`).

## Module Architecture

1. `BorderedDeterminantAndStrictRegulator.lean`: Unimodular `p`-adic strict-kernel basis
   extraction (`GL_r(ℤ_[p])`), bordered-determinant factorization
   `det(H_{p, ν}|_{E_0 × E_0}) · (log_ω P_{i_0})² = qᵀ adj(F) q`, and characteristic-free
   two-polynomial algebraic independence of `(det F, qᵀ adj(F) q)` from joint algebraic
   independence of the upper-triangular symmetric entries `(F_{ij})_{i ≤ j}` and vector `q_i`.
2. `UnramifiedCmGaussManinTransport.lean`: Explicit algebraic Picard–Fuchs / Gauss–Manin connection
   on the universal short-Weierstrass family, convergent `p`-adic horizontal de Rham transport
   `B_p ∈ GL₂(ℂ_[p])` across any unramified `p`-adic disk (`‖(B_p - I₂)_{ij}‖ ≤ p⁻¹ < 1`), and
   characteristic-`3` explicit CM lifting modulo `3` for supersingular curves at `p = 3`.
3. `DefsAndBernardiHeight.lean`: Global minimal `ℤ`-integral Weierstrass model
   `globalMinimalModel W`, formal infinity-chart `p`-adic elliptic logarithm and Bernardi two-integral
   `log(σ(T)/T)` power series on `‖t‖ < 1`, global formal-kernel subgroup, `ellFormalLog`,
   `bernardiSigmaHeight`, `perrinRiouRegulator`, `strictPadicRegulator`, `sprungTandemRegulator`,
   Eisenstein nondegeneracy of supersingular crystalline Frobenius across all odd `p ≥ 3`
   (including `p = 3, a₃ ∈ {0, ±3}`), and algebraic deduction of all regulator theorems.
4. `PoincareJetsAndHeightIndependence.lean`: `1`-motivic Poincaré biextension `p`-adic jets,
   unramified CM / Gauss–Manin unit `η`-slope transport, and joint `(cpAlg p)`-algebraic
   independence of upper-triangular Bernardi `σ`-height pairings and elliptic formal logarithms.
5. `Main.lean`: Public headline theorems and concrete non-CM `37a1` (`p = 3, a₃ = -3`) witness.
