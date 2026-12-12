# SkolemPositivityClassFormCollapse

Pure-kernel Lean 4 structural formalization and non-weakening 10-to-3 equivalence collapse of
`SkolemPositivity.lean` in Levent Alpöge's December 2026 41-statement release.

## Modules

- `ExponentialPolynomialShiftCalculus.lean`:
  1. **Twisted forward differences, exponential-polynomial linear independence, and canonical
     `IsClassForm` uniqueness (`expPolySum_eq_zero_imp_all_zero`,
     `isClassForm_unique_up_to_equiv`)**: proves over any characteristic-zero field `F` that
     `∑_i Q_i(m) β_i^m = 0` for all `m : ℕ` (with `β` injective and `β_i ≠ 0`) forces `Q_i = 0` for
     all `i`, implying that any two representations `IsClassForm u L r β₁ Q₁` and
     `IsClassForm u L r β₂ Q₂` agree up to a bijection `σ : Fin s₁ ≃ Fin s₂` (`β₂ ∘ σ = β₁` and
     `Q₂ ∘ σ = Q₁`).
  2. **Shift-operator Bézout splitting, falling-factorial discrete antiderivatives, and generalized
     eigenfunctions (`exists_expPolySum_of_monic_shift_ker`,
     `exists_isClassForm_with_roots_and_count`, `listRecurrence_isLinearRecurrence`)**: proves that
     every `v : ℕ → ℂ` annihilated by a monic polynomial `χ(S)` with `χ(0) ≠ 0` decomposes into an
     `expPolySum` over distinct nonzero roots of `χ` with `∑_j (deg P_j + 1) ≤ deg χ` (and
     `deg P_j = 0` when `χ` is separable), and bridges `listRecurrence` to `IsLinearRecurrence`.
  3. **Unconditional proofs of three conjuncts of `SkolemPositivity.Statement`
     (`classFormExists_holds`, `classFormCount_holds`, `simpleListDominant_holds`)**: settles
     `ClassFormExists`, `ClassFormCount`, and `simpleListDominant` unconditionally.
- `SkolemCyclotomicPeriodAndThreeCoreCollapse.lean`:
  1. **Elementary totient bound `m ≤ 2 φ(m)^2` and cyclotomic root-of-unity non-degeneracy at
     `skolemPeriod k` (`odd_le_totient_sq`, `nat_le_two_mul_totient_sq`,
     `totient_le_sq_imp_dvd_skolemPeriod`, `skolemPeriod_kills_charPoly_root_ratios`,
     `isClassForm_skolemPeriod_no_root_of_unity_ratio`)**: proves `m ≤ 2 * (Nat.totient m)^2` for
     all `m : ℕ`, uses `[ℚ(α₁, α₂) : ℚ] ≤ k^2` and `Polynomial.cyclotomic.irreducible_rat` to show
     that any root-of-unity ratio between nonzero roots of a degree-`≤ k` rational polynomial has
     order dividing `skolemPeriod k`, and deduces that no `IsClassForm u (skolemPeriod k) r β Q` of
     an order-`k` recurrence has distinct bases `β_i ≠ β_j` with `(β_i / β_j)^n = 1` (`n ≥ 1`).
  2. **Unconditional bounded-window computability & non-weakening 10-to-3 collapse of
     `SkolemPositivity.Statement` (`classDichotomyEffective_implies_decisions_unconditional`,
     `positivityTame_implies_positivityOrderFive_unconditional`,
     `positivitySimpleDominant_implies_simple_decisions_unconditional`,
     `skolemPositivityStatement_iff_three_core_clauses`)**: eliminates 7 of the 10 conjuncts of
     `SkolemPositivity.Statement` unconditionally, proving
     `SkolemPositivityStatement ↔ SignThresholdEffective ∧ ClassDichotomyEffective IsTameClass ∧ PositivitySimpleDominant`.
  3. **Explicit order-6 critical-class escape from `IsTameClass`
     (`criticalSix_escapes_tame_stratification`)**: constructs the explicit 3-base order-6
     rational-Gaussian witness `β = (1, (3 + 4i)/5, (3 - 4i)/5)` with `dominantCount = 6` and
     `IsCriticalClass 7`, proving via mod-5 Gaussian arithmetic (`pythUnit_pow_im_ne_zero`) and
     two-step unit-circle pigeonhole approximation that it is neither `IsStableClass` nor
     `IsOscillatingClass`, and hence refutes `IsTameClass`.
- `Questions.lean`: registers four settled theorems and the three-clause open frontier
  `AlpogeSkolemPositivityThreeCoreConjecture`.
