# Hypothesis-Free Full Effective Thue Bounds and Quadratic `NoIntPairing` / `NotOntoNat`

Pure-kernel Lean 4 formalization (`TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing`)
advancing two open Diophantine problems from Levent Alpöge's December 7, 2026 release
(`EffectiveRoth.lean` and `FueterPolyaConjecture.lean`):

1. **Unconditional Liouville Complex-Root Separation and Hypothesis-Free Full-Coordinate `(x, y)`
   Effective Thue Theorem from `EffectiveRothStatement` Alone**
   (`LiouvilleDerivativeAndFullEffectiveThue.lean`):
   - Proves Cauchy's complex root bound `complex_root_norm_le_one_add_polyOneNorm`
     (`‖ζ‖ ≤ 1 + polyOneNorm f`) and complete linear factorization over `ℂ`
     (`exists_complex_linear_factorization`) for all `f ∈ ℤ[X]`.
   - Proves unconditionally — purely from `f : Polynomial ℤ` with `2 ≤ f.natDegree` and
     `Irreducible (f.map (Int.castRingHom ℚ))`, with **zero** externally supplied factorization,
     residual-factor lower bound, or root-separation hypothesis — the explicit Liouville derivative
     lower bound `liouville_complex_root_deriv_lower_bound`
     (`0 < liouvilleDerivLowerBound f ≤ ‖Polynomial.aeval ζ f.derivative‖` at every complex root
     `ζ ∈ ℂ` of `f`) via algebraic integrality of `a_d^{d-1} f'(θ)` in
     `AdjoinRoot (f.map (Int.castRingHom ℚ))` and the field-norm product over complex embeddings
     (`Algebra.norm_eq_prod_embeddings`), together with pairwise complex root separation
     `liouville_complex_root_separation` (`0 < liouvilleRootSeparation f ≤ ‖α i - α j‖` for all
     `i ≠ j`, and `Function.Injective α`).
   - Combines nearest-root selection over `ℂ`, complex-conjugate root separation for non-real
     nearest roots (`2 |Im(α_k)| = ‖α_k - conj(α_k)‖ ≥ liouvilleRootSeparation f`),
     `EffectiveRothStatement` at `n = 1` (exponent `-5/2`) for real nearest roots, sign symmetry
     `thueBinaryForm f (-x) (-y) = (-1)^d thueBinaryForm f x y`, and unconditional Cauchy
     `x`-coordinate control `abs_x_le_of_thueBinaryForm_le`
     (`|(x : ℝ)| ≤ (1 + polyOneNorm f) |(y : ℝ)| + m + 1` for all `(x, y) ∈ ℤ × ℤ`, including
     `y = 0`) to prove `effectiveRoth_implies_full_thue_coordinate_bound` and
     `effectiveRoth_implies_finite_thue_solutions`: assuming **only** `EffectiveRothStatement`,
     for every `ℚ`-irreducible `f ∈ ℤ[X]` with `3 ≤ f.natDegree`, every `m : ℕ`, and **every**
     `(x, y) ∈ ℤ × ℤ` satisfying `|thueBinaryForm f x y| ≤ m`,
     $$\max(|x|, |y|) \le \mathrm{explicitFullThueCoordBound}(f, m),$$
     confining all integer solutions to the finite box
     $[-\lfloor B \rfloor_+, \lfloor B \rfloor_+]^2$ with
     $B = \mathrm{explicitFullThueCoordBound}(f, m)$.

2. **Unconditional Resolution of Quadratic `NoIntPairing` (`totalDegree ≤ 2`) and Non-Positive-Definite
   Quadratic `NotOntoNat`** (`FueterPolyaQuadraticNoIntPairing.lean`):
   - Extracts the exact half-integral representation
     `2 · integerEvaluation f (x, y) = A x² + 2 B x y + C y² + D x + E y + 2 n₀₀`
     (`A, B, C, D, E, n₀₀ ∈ ℤ`, discriminant `Δ = B² - A C`) for every `ℤ`-valued
     `f : BinaryPolynomial` with `f.totalDegree ≤ 2` (`exists_halfIntQuad_of_int_valued`).
   - Proves `noIntPairing_of_totalDegree_le_two` unconditionally across **all five** arithmetic
     regimes of `(A, B, C)` and `Δ = B² - A C`:
     1. *Affine / degenerate bilinear (`A = 0 ∧ C = 0`)*: explicit kernel vector (`B = 0`) or
        `(1 + 2 B²)(1 + 4 B²)` factor swap (`B ≠ 0`) violates injectivity;
     2. *Elliptic (`Δ < 0`)*: double square completion bounds `64 (-Δ) A · 2 f(x, y)` below by
        `16 (-Δ) (8 A n₀₀ - D²) - (4 A E - 4 B D)²`, violating surjectivity onto `ℤ`;
     3. *Parabolic (`Δ = 0`)*: explicit polynomial collision along `(B t, -A t)` or
        `(L_y + 4 B (A L_y + D), -4 A (A L_y + D))` violates injectivity on `ℤ × ℤ`;
     4. *Split hyperbolic (`Δ = r² > 0`)*: difference-of-squares factorization combined with a
        division-free `(1 + 16 A² r²)(1 + 32 A² r²)` factor swap violates injectivity;
     5. *Non-square hyperbolic (`Δ > 0, ¬ IsSquare Δ`)*: `Pell.exists_of_not_isSquare` combined
        with pigeonhole modulo `|8 A Δ|` (`exists_congruent_pell_unit`) produces a nontrivial
        principal congruence Pell automorphism fixing `f` on `ℤ × ℤ`.
   - Proves the exact degree-3 equivalence `noIntPairing_iff_totalDegree_ge_three`, reducing
     Alpöge's full `NoIntPairing` conjecture to `3 ≤ f.totalDegree`.
   - Proves `notOntoNat_of_totalDegree_le_two_nonPosDef` and
     `notOntoNat_iff_posDef_quadratic_and_totalDegree_ge_three`: every `f : BinaryPolynomial` with
     `f.totalDegree ≤ 2` that is not strictly positive definite elliptic
     (`0 < f_{2,0}`, `0 < f_{0,2}`, `f_{1,1}² < 4 f_{2,0} f_{0,2}`) satisfies
     `Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)`.

## Explicit Bounds

For `f ∈ ℤ[X]` of degree `d = f.natDegree`, leading coefficient `a_d = f.leadingCoeff`, and
`H = polyOneNorm f = ∑_{i ∈ f.support} |f_i|`:

$$\mathrm{liouvilleDerivLowerBound}(f) = \frac{1}{|a_d|^{d(d-1)} \left(d H (1 + H)^{d-1}\right)^{d-1}},$$

$$\mathrm{liouvilleRootSeparation}(f) = \frac{\mathrm{liouvilleDerivLowerBound}(f)}{|a_d| \cdot (2(1 + H))^{d-2}},$$

$$\mathrm{explicitThueYBound}(f, m) = \max\!\left(\exp\!\big(\mathrm{rothExplicitThreshold}(d, 1)\cdot(1 + \log H)\big),\ \left(\frac{m}{|a_d| (\delta(f)/2)^{d-1}}\right)^2,\ \frac{m}{|a_d| (\delta(f)/2)^d}\right),$$

$$\mathrm{explicitFullThueCoordBound}(f, m) = (1 + H)\,\mathrm{explicitThueYBound}(f, m) + m + 1.$$

## Module Inventory

- `LiouvilleDerivativeAndFullEffectiveThue.lean`: Cauchy complex root bound, complete complex
  linear factorization, unconditional Liouville derivative and pairwise complex root-separation
  bounds via `AdjoinRoot` integrality and complex embeddings, unconditional `x`-coordinate Cauchy
  domination, and hypothesis-free full-coordinate `(x, y)` effective Thue bounds from
  `EffectiveRothStatement`.
- `FueterPolyaQuadraticNoIntPairing.lean`: half-integral quadratic extraction, 5-regime
  unconditional proof of `noIntPairing_of_totalDegree_le_two` (including principal congruence Pell
  automorphisms), `noIntPairing_iff_totalDegree_ge_three`, and unconditional elimination of
  non-positive-definite quadratics from `NotOntoNat`.
- `Questions.lean`: `@[open_question]` frontier declarations, machine-checked settlement theorems,
  and open frontier targets (`EffectiveRothStatement`, degree-`≥ 3` `NoIntPairing`, and
  positive-definite elliptic quadratic `NotOntoNat`).

## Verification

All modules compile in pure-kernel Lean 4 (`-DwarningAsError=true`) with narrow Mathlib imports,
zero `sorry`, zero `native_decide`, and depend solely on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
