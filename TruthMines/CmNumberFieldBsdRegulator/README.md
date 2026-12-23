# Multi-Place Period–Regulator Algebraic Independence and Canonical-Height Transcendence for Sextic- and Quartic-Twist CM Elliptic Curves (`j ∈ {0, 1728}`) Over Arbitrary Number Fields

## Problem & External Context

J. H. Silverman asked whether the canonical Néron–Tate height `ĥ_E(P)` of any non-torsion point `P ∈ E(K)` on an elliptic curve `E` over a number field `K` is transcendental over `ℚ` ([MathOverflow #56331](https://mathoverflow.net/questions/56331/transcendence-of-canonical-heights), 2011; *Arizona Winter School 2024 Lecture Notes*, Question 5.8), and whether the positive-rank elliptic regulator `Reg(E/K)` is transcendental over `ℚ` ([MathOverflow #291723](https://mathoverflow.net/questions/291723/regulator-of-an-elliptic-curve-rational-irrational-transcendental), 2018).

In the classical literature, transcendence of `ĥ_E(P)` even for CM elliptic curves (Bertrand 1983) was restricted to rank `1` over fields with a single archimedean place (`ℚ` or imaginary quadratic fields), where Baker–Wüstholz linear forms apply to a single elliptic logarithm without non-holomorphic Riemann-form summation across distinct embeddings or higher-rank Gram determinants. On `TruthMines` `main`:
- `TruthMines.UniversalBsdRegulatorAndPeriods` (PR #899) covers `K = ℚ` (`W(ℚ)` points only).
- `TruthMines.NumberFieldBsdRegulatorAndPeriods` (PR #931) covers arbitrary number fields `K`, but requires a prime `p` with `1 < ‖j₀‖_p` (`j₀ ∈ ℚ` non-integral), which forces `j₀ ∉ {0, 1728}` and excludes all CM curves over `ℚ`, all sextic twists `y² = x³ + d` (`j = 0`), and all quartic twists `y² = x³ + d x` (`j = 1728`) over `K`.

Unlike the non-integral-`j` case of PR #931, three phenomena occur simultaneously on `j ∈ {0, 1728}` over number fields `K`:
1. **CM period relation (`complexPeriod` algebraic over `realPeriod`)**: `τ ∈ ℚ(√-3)` or `ℚ(i)` makes `(complexPeriod W)² ∈ ℚˣ · (realPeriod W)⁴`, so 4-tuple independence fails and the sharp universal period–regulator tuple is the 3-tuple `![realPeriod W, Real.pi, numberFieldBsdRegulator (C • W.baseChange K) P]`.
2. **Abelian Cartan Galois image over `L`**: Over any Galois closure `L ⊇ K(i, ω₃)`, `ρ_{W, ℓ}(GK L)` commutes with `𝒪_CM = End_L(W)` (`ℤ[ω₃]` or `ℤ[i]`) and has `𝔽_ℓ`-span of dimension `2 < 4` at every prime `ℓ`, so `SL₂(𝔽_ℓ) ⊈ ρ_{W, ℓ}(GK L)`.
3. **`ℤ`-independence vs. `𝒪_CM`-independence in multi-place Kummer theory**: `ℤ`-linearly independent `K`-points (such as `![P, [i] P]` over `ℚ(i)`) can be `𝒪_CM`-linearly dependent, so `GK L` cannot shift one division point while fixing the other (`h([i] Q) - [i] Q = [i](h(Q) - Q)`), and the Heisenberg perturbation determinant `det(H + T B_CM)` can have degree `≥ 2` in `T` (cf. Geiger, Zenodo `10.5281/zenodo.25254737`).

## Target Lean 4 Theorem Signatures

1. **3-Tuple Multi-Place Period–Regulator Algebraic Independence for `j ∈ {0, 1728}`**:
   ```lean
   theorem algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
       (W : WeierstrassCurve ℚ) [W.IsElliptic]
       (hCM : W.j = 0 ∨ W.j = 1728)
       (K : Type*) [Field K] [NumberField K] [DecidableEq K]
       (C : VariableChange K)
       {r : ℕ} (hr : 0 < r)
       {P : Fin r → (C • (W.baseChange K)).toAffine.Point}
       (hP : LinearIndependent ℤ P) :
       AlgebraicIndependent ℚ
         ![realPeriod W,
           Real.pi,
           numberFieldBsdRegulator (C • (W.baseChange K)) P]
   ```
   (together with the `C = 1` specialization `algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm`).

2. **Silverman's Canonical-Height and BSD-Regulator Transcendence for All `K`-Curves With `j(E) ∈ {0, 1728}` (All Sextic and Quartic Twists Over Arbitrary Number Fields `K`)**:
   ```lean
   theorem transcendental_numberFieldBsdRegulator_of_j_zero_or_1728
       {K : Type*} [Field K] [NumberField K] [DecidableEq K]
       (E : WeierstrassCurve K) [E.IsElliptic]
       (hCM : E.j = 0 ∨ E.j = 1728)
       {r : ℕ} (hr : 0 < r)
       {P : Fin r → E.toAffine.Point} (hP : LinearIndependent ℤ P) :
       Transcendental ℚ (numberFieldBsdRegulator E P)

   theorem transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728
       {K : Type*} [Field K] [NumberField K] [DecidableEq K]
       (E : WeierstrassCurve K) [E.IsElliptic]
       (hCM : E.j = 0 ∨ E.j = 1728)
       {P : E.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
       Transcendental ℚ (numberFieldNeronTateHeight E P)
   ```

3. **Explicit Multi-Place Witnesses**:
   - Intrinsic mixed-signature sextic twist `E : y² = x³ + (1 + ∛2)` (`j = 0`, `N_{K/ℚ}(1 + ∛2) = 3`, not `K`-isomorphic to any rational curve) over `K = ℚ(∛2)` (`(r₁, r₂) = (1, 1)`) at `P_K = (1 + ∛2 + ∛4, 2 + 2∛2 + 2∛4)`.
   - Rank-`2` `ℤ[i]`-dependent / `ℤ`-independent quartic-CM pair `![(2, 2), (-2, 2 i)] = ![P₁, [i] P₁]` on `y² = x³ - 2 x` (`j = 1728`) over `ℚ(i)`.
