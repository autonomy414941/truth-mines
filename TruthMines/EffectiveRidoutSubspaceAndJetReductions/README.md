# Degree-`d ≥ 2` `EffectiveRidout`, Galois-Orbit `EffectiveSubspace` Reduction, and Arbitrary-Order Maurer–Cartan `LogForms` Jets

## Problem Statement and Relationship to Prior Work

In Levent Alpöge's December 7, 2026 release of 41 Lean 4 statement files
([`nielsr/alpoge-lean-statements`](https://huggingface.co/datasets/nielsr/alpoge-lean-statements);
compiled statements [`alpoge-statements.pdf`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf);
companion analysis [`forty-one-statements-detective.pdf`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf), §10):

- **`EffectiveRidout.lean` (`EffectiveRidout.Statement`)** asserts `RidoutWith ridoutExplicit` across all degrees `2 ≤ d` and approximation parameters `t : ℕ` (`ε = 1 / (t + 1)`), with the height-3 exponential tower
  $$\mathrm{ridoutExplicit}(d, t) = 2^{((d + t + 2)^{(2d + 4)^{24(t + 1)^2 + 2}} + 2)^{16000}},$$
  restricted to nonzero coprime integer pairs `(x, y)` (`x ≠ 0`, `0 < y`, `IsCoprime x y`).
- **`EffectiveSubspace.lean` (`EffectiveSubspace.Statement`)** asserts an effective number-field Schlickewei Subspace Theorem with the single-exponential threshold `singleBound`.
- **`EffectiveRoth.lean` (`EffectiveRoth.Statement`)** asserts an effective Roth inequality over **all** integer pairs `(x, y)` (`0 < y`) without `x ≠ 0` or `IsCoprime x y` hypotheses.
- **`EffectiveFaltingsCosets.lean` (`Corollaries.LogCotangent.LogForms`)** axiomatizes logarithmic `1`-form systems with `InChart`, `Spanning`, `Closed`, and `IsGenericPoint`.

Earlier work in `TruthMines.MaurerCartanRidoutSkolemReductions` studied only (a) a hypothetical `d = 1` extension `RidoutBound 1 ε C` (outside `EffectiveRidout.Statement`'s `2 ≤ d` quantifier) and (b) two-derivation commutation `D (D' (aeval x P)) = D' (D (aeval x P))` on evaluated polynomials (which does not by itself survive re-application of a third derivation because `D' (aeval x P)` need not remain an evaluated coordinate polynomial in `x`).

This package resolves both degree-`d ≥ 2` `EffectiveRidout` reductions and arbitrary-order `LogForms` Maurer–Cartan jet permutation invariance in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Verified Main Results

### 1. Galois-Orbit Splitting-Field Deduction `EffectiveSubspace.Statement → EffectiveRidout.Statement` (`SplittingFieldSubspaceToRidout.lean`)

- **Product-Formula Valuation & Prime-Norm Identities Above Rational Primes (`prod_primesAbove_finset`, `sum_log_absNorm_primesAbove_finset`)**:
  For every number field `K` (`D = Module.finrank ℚ K`), finite set `S` of rational primes, and `T_S = primesAboveFinset K S`:
  $$\prod_{v \in T_S} v(x)\, v(y) = \left(\prod_{l \in S} |x|_l\, |y|_l\right)^D \quad (x \neq 0,\; y \neq 0), \qquad \sum_{v \in T_S} \log \mathrm{absNorm}(\mathfrak{p}_v) \le D \cdot \mathrm{logSum}(S).$$
- **Exact Projective Height & Zero-Search Exceptional Hyperplane Elimination (`affineHeight_coprime_intPair`, `affineHeight_orthogonal_eq_of_coprime`)**:
  For coprime integers `x ≠ 0`, `0 < y`, `affineHeight ![(x : K), (y : K)] = Real.log (max |x| y)`, and **every** nonzero orthogonal vector `u : Fin 2 → K` (`u ⬝ᵥ ![(x : K), (y : K)] = 0`) has `affineHeight u = Real.log (max |x| y)`. Above `singleBound > 144`, the Subspace hyperplane bound `affineHeight u ≤ 144 * (1 + listHeight L)` is contradicted immediately without finite exception enumeration.
- **Splitting-Field Degree, Integral-Monomial Discriminant Bound, Form Height & Conjugate Root Matching (`splittingField_finrank_le_pow_self`, `splittingField_log_abs_discr_le`, `listHeight_ridoutForms_le`, `exists_root_image_eq_real_root`)**:
  On `E = (f.map (Int.castRingHom ℚ)).SplittingField` (`f ∈ ℤ[X]`, `f.natDegree = d ≥ 2`, `Irreducible (f.map (Int.castRingHom ℚ))`), integral monomials `∏ j : Fin d, ((f.leadingCoeff : E) * r_j) ^ (ν j)` span `E` over `ℚ`, yielding `[E : ℚ] ≤ d ^ d`,
  $$\log |\mathrm{discr}(E)| \le 4 d^{d + 2}\bigl(1 + \log \|f\|_1\bigr), \qquad \mathrm{listHeight}(L) \le 2 \log \|f\|_1,$$
  and simultaneous conjugate matching `∃ j : Fin d, w.embedding (r_j) = (α : ℂ)` at every `w : InfinitePlace E`.
- **Single-Exponential-in-`t` Schedule & Verbatim Deduction (`effectiveSubspace_implies_ridoutWith_subspaceBound`, `subspaceRidoutBound_le_ridoutExplicit`, `effectiveSubspace_implies_effectiveRidout`)**:
  With `subspaceRidoutBound d t = singleBound 2 (d + 2) (d ^ d) (2 * t + 1) * (4 * d ^ (d + 2) + 12 * (t + 1) + 16)`, proves `EffectiveSubspaceStatement → RidoutWith subspaceRidoutBound` (collapsing the `t`-dependence from `ridoutExplicit`'s doubly-exponential exponent `(2d + 4)^{24(t + 1)^2 + 2}` to polynomial-in-`t` exponent `(2t + 2)^6 (\lfloor \log_2((d^d + 1)(2t + 2))\rfloor + 1)^7`), proves `subspaceRidoutBound d t ≤ ridoutExplicit d t` for all `2 ≤ d` and `t : ℕ`, and deduces `EffectiveSubspaceStatement → EffectiveRidoutStatement`.

### 2. Non-Coprime / `x = 0` Deduction `RidoutWith → EffectiveRothWith`, `S`-Unit Growth, and All-Degree `ε ≤ 0` Refutation (`RidoutToRothAndSUnitApproximation.lean`)

- **Cauchy Root Bound & Quantitative Algebraic Liouville Separation (`norm_complex_root_le_coefficientNorm`, `liouville_lower_bound_of_irreducible_int`)**:
  For every `f ∈ ℤ[X]` with `2 ≤ f.natDegree` and `Irreducible (f.map (Int.castRingHom ℚ))`, every complex root `z ∈ ℂ` satisfies `‖z‖ ≤ coefficientNorm f` and every real root `α ∈ ℝ` satisfies `((f.natDegree : ℝ) * (2 * coefficientNorm f) ^ f.natDegree)⁻¹ * (y₀ : ℝ) ^ (-(f.natDegree : ℝ)) ≤ |α - x₀ / y₀|` for all `(x₀, y₀ : ℤ)` (`0 < y₀`).
- **Unconditional Non-Coprime & `x = 0` Deduction (`ridoutWith_implies_effectiveRothWith`, `effectiveRidout_implies_effectiveRothWith`)**:
  Combining `RidoutWith C` at `S = ∅` on reduced pairs `(x / gcd(x, y), y / gcd(x, y))` with Liouville separation whenever `x = 0` or `y / gcd(x, y)` falls below threshold yields the all-pair bound `EffectiveRothWith (rothFromRidoutSchedule C)` for every `C : ℕ → ℕ → ℕ`.
- **Mahler–Ridout `S`-Unit Linear Form Growth & Gap Height Bound (`ridoutBound_s_unit_linear_form_growth`, `effectiveRidout_implies_s_unit_gap_bound`)**:
  For coprime `S`-supported integers `x ≠ 0`, `0 < y` (`x.natAbs.primeFactors ⊆ S`, `y.natAbs.primeFactors ⊆ S`), `RidoutBound d ε C` forces `|(x : ℝ)| * (y : ℝ) ^ (-ε) < |(x : ℝ) - α * (y : ℝ)|` above threshold, and `EffectiveRidoutStatement` implies `Real.log y ≤ max ((ridoutExplicit f.natDegree 1 : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S)) (2 * Real.log (2 * M / min |α| 1))` whenever `|(x : ℝ) - α * (y : ℝ)| ≤ M` (`1 ≤ M`).
- **All-Degree (`2 ≤ d`) Refutation at `ε ≤ 0` (`not_ridoutBound_of_real_root_and_nonpos`, `not_ridoutBound_of_nonpos_all_degrees`)**:
  Proves `∀ d ≥ 2, ∀ ε ≤ 0, ∀ C : ℝ, ¬ RidoutBound d ε C` unconditionally using `S = {2, 3}`, `y = 3 ^ b`, dyadic bracket numerators `x ∈ {± 2 ^ a, ± 2 ^ (a + 1)}` around `|α| * 3 ^ b`, and Eisenstein irreducibility of `X ^ d - 2` at prime `2`.

### 3. Arbitrary-Order Characteristic-Free Maurer–Cartan `LogForms` Jet Permutation Invariance (`MaurerCartanArbitraryOrderJetIdentity.lean`)

- **Vertical-Derivation Invariant Intermediate Field (`verticalInvariantField`, `verticalInvariantField_stable_of_baseFieldPairing`, `commute_on_verticalInvariantField_of_baseFieldPairing`)**:
  Defines `verticalInvariantField k x : IntermediateField k L`, the subfield of elements of `L` annihilated by every `k`-derivation vanishing on all coordinates `x l`. Under `ω.Closed`, `ω.Spanning`, and `ω.InChart o x`, proves that every base-field-paired derivation `D` (`HasBaseFieldPairing ω o x D`) satisfies `[D, τ](x l) = 0` for every vertical derivation `τ`, hence stabilizes `verticalInvariantField k x` (`D z ∈ verticalInvariantField k x`), and any two base-field-paired derivations commute on all of `verticalInvariantField k x`.
- **Arbitrary-Order Jet Permutation Invariance & Multi-Index Semigroup Law (`iteratedJet_perm_eq_on_verticalInvariantField`, `iteratedJet_perm_eq_aeval`, `iteratedJet_perm_eq_on_adjoin`, `iteratedJet_perm_eq_globally_of_isGenericPoint`, `multiIndexJet_add_eq`)**:
  Because `verticalInvariantField k x` is closed under every `D ∈ π₁`, induction on `List.Perm π₁ π₂` yields `iteratedJet π₁ z = iteratedJet π₂ z` at **arbitrary jet order** (and in arbitrary characteristic, without `1 / n!` division) for all `z ∈ verticalInvariantField k x`, including all evaluated polynomials `MvPolynomial.aeval x P`, all rational coordinate functions `IntermediateField.adjoin k (Set.range x)`, and **all** `z ∈ K` globally at `ω.IsGenericPoint o ξ`, together with `multiIndexJet D α (multiIndexJet D β z) = multiIndexJet D (fun i => α i + β i) z`.
- **Sharpness of `Closed` at Order `2` (`chartSpanning_without_closed_noncommuting_aeval`)**:
  Constructs an explicit spanning non-closed `2`-form frame (`dX₁`, `dX₂ - X₂ dX₁`) on `ℚ[t₀, t₁]` with two constant-paired `ℚ`-derivations failing to commute on an evaluated coordinate polynomial already at order `2` (`0 ≠ 1`).

## Module Layout

| File | Role |
| --- | --- |
| `MaurerCartanArbitraryOrderJetIdentity.lean` | `verticalInvariantField`, arbitrary-order `List.Perm` jet invariance, `IsGenericPoint` global commutation, `multiIndexJet_add_eq`, and non-closed order-2 counterexample |
| `RidoutToRothAndSUnitApproximation.lean` | Cauchy/Liouville root bounds, `RidoutWith → EffectiveRothWith` (`gcd`/Liouville reduction), `S`-unit linear form growth & gap bound, and all-degree `ε ≤ 0` refutation |
| `SplittingFieldSubspaceToRidout.lean` | Splitting-field integral monomial discriminant/height bounds, product-formula prime-above identities, and `EffectiveSubspaceStatement → RidoutWith subspaceRidoutBound → EffectiveRidoutStatement` |
| `Questions.lean` | `@[open_question]` registration of 4 settled structural results and 3 open Alpöge frontier questions |
