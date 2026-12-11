import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TruthMines.PiPlusEAndHermiteLindemann.HermiteLindemannAndTranscendence

/-!
# Unconditional Transcendence Disjunctions, At-Most-One-Exception Algebraic Pencils, and Multivariate Reductions for `π + e` and `π · e`

Building unconditionally on the pure-kernel proofs of `hermite_lindemann_complex`,
`hermite_lindemann_real`, `transcendental_eulerNumber`, and `transcendental_pi`, this module proves:

1. **General `n`-Tuple Elementary Symmetric Transcendence Disjunction**:
   For any `n`-tuple `x : Fin n → E` in a characteristic-zero field extension `E / ℚ`, if at least
   one coordinate `x i` is transcendental over `ℚ`, then at least one coefficient of the monic
   annihilating product `∏ i : Fin n, (X - C (x i))` (equivalently, at least one elementary
   symmetric value `esymm (Fin n) ℚ k` evaluated at `x` for `1 ≤ k ≤ n`) is transcendental over `ℚ`.
2. **Complete Matrix of Unconditional Pairwise Disjunctions for `π` and `e`**:
   - `transcendental_piPlusE_or_piTimesE` and `irrational_piPlusE_or_piTimesE`:
     at least one of `π + e` and `π · e` is transcendental (and irrational);
   - `transcendental_piMinusE_or_piTimesE` and `irrational_piMinusE_or_piTimesE`:
     at least one of `π - e` and `π · e` is transcendental (and irrational);
   - `transcendental_piPlusE_or_piMinusE` and `irrational_piPlusE_or_piMinusE`:
     at least one of `π + e` and `π - e` is transcendental (and irrational);
   - `transcendental_piTimesE_or_piDivE` and `irrational_piTimesE_or_piDivE`:
     at least one of `π · e` and `π / e` is transcendental (and irrational);
   - `transcendental_piPlusE_or_piDivE` and `irrational_piPlusE_or_piDivE`:
     at least one of `π + e` and `π / e` is transcendental (and irrational);
   - `transcendental_piPlusE_or_sq_sum`:
     at least one of `π + e` and `π² + e²` is transcendental.
3. **At-Most-One-Exception Algebraic Pencil Theorems (Unconditional)**:
   - `subsingleton_algebraic_linear_pencil`: across **all** real algebraic slopes
     `α ∈ ℝ` (`IsAlgebraic ℚ α`), **at most one** `α` fails to make `π + α · e` transcendental;
     consequently, either `π + e` is transcendental (and irrational) or `π + α · e` is
     transcendental (and irrational) for **every** real algebraic `α ≠ 1`;
   - `card_transcendental_linear_pencil_ge`: for any finite set `S ⊂ ℝ` of algebraic slopes, at
     least `S.card - 1` members of `S` make `π + α · e` transcendental (and irrational);
   - `subsingleton_algebraic_exp_scaled_pi`: across **all** real algebraic exponents `α ∈ ℝ`,
     **at most one** `α` fails to make `π · e^α` transcendental (proved via the full real
     Hermite–Lindemann theorem `hermite_lindemann_real`, with `α = 0` already excluded by
     `transcendental_pi`).
4. **Simultaneous Transcendence of Every Nonconstant Polynomial `P(e, π)` under Algebraic Independence**:
   `AlgebraicIndependentEulerPi` implies that `MvPolynomial.aeval ![e, π] P` is transcendental over
   `ℚ` (and irrational) for **every** nonconstant bivariate polynomial `P ∈ MvPolynomial (Fin 2) ℚ`
   (`1 ≤ P.totalDegree`), uniformly settling `π + e`, `π · e`, `π - e`, and `π² + e²` (plus `π / e`).
-/

set_option autoImplicit false

noncomputable section

open scoped Polynomial

namespace TruthMines.PiPlusEAndHermiteLindemann

/-! ## General `n`-Tuple Elementary Symmetric Transcendence Disjunction -/

/-- If every coefficient of a monic polynomial `P : E[X]` over a field extension `E / ℚ` is
algebraic over `ℚ`, then every root `x ∈ E` of `P` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_eval_eq_zero_of_all_coeffs_algebraic
    {E : Type*} [Field E] [Algebra ℚ E]
    (P : E[X]) (hP_ne : P ≠ 0)
    (hcoeffs : ∀ k : ℕ, IsAlgebraic ℚ (P.coeff k))
    {x : E} (hx : P.eval x = 0) :
    IsAlgebraic ℚ x := by
  let L := algebraicClosure ℚ E
  let PL : L[X] :=
    ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial k ⟨P.coeff k, (mem_algebraicClosure_iff_isAlgebraic _).mpr (hcoeffs k)⟩
  have hPL_map : PL.map (algebraMap L E) = P := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp only [PL]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ Finset.range (P.natDegree + 1)
    · rw [Finset.sum_eq_single k
        (fun b _ hb => by simp [hb])
        (fun hnot => absurd hk hnot)]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by
        have hbk : b ≠ k := fun hEq => hk (hEq ▸ hb)
        simp [hbk])]
      simp only [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  have hPL_ne : PL ≠ 0 := by
    intro h0
    apply hP_ne
    rw [← hPL_map, h0, Polynomial.map_zero]
  have haeval_L : Polynomial.aeval x PL = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hPL_map, hx]
  have hxL : IsAlgebraic L x := ⟨PL, hPL_ne, haeval_L⟩
  exact (Algebra.IsAlgebraic.isAlgebraic_iff ℚ L).mpr hxL

/-- **General `n`-Tuple Root-Coefficient Transcendence Disjunction**:
If `x : Fin n → E` has at least one coordinate `x i` transcendental over `ℚ`, then at least one
coefficient of `∏ j : Fin n, (X - C (x j))` of degree `< n` is transcendental over `ℚ`. -/
theorem exists_transcendental_coeff_prod_X_sub_C
    {E : Type*} [Field E] [Algebra ℚ E]
    {n : ℕ} (x : Fin n → E) (i : Fin n) (hi : Transcendental ℚ (x i)) :
    ∃ k < n, Transcendental ℚ ((∏ j : Fin n, (Polynomial.X - Polynomial.C (x j))).coeff k) := by
  by_contra hnone
  push Not at hnone
  let P : E[X] := ∏ j : Fin n, (Polynomial.X - Polynomial.C (x j))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (x j))
  have hP_deg : P.natDegree = n := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (x j))]
    simp
  have hcoeffs : ∀ k : ℕ, IsAlgebraic ℚ (P.coeff k) := by
    intro k
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have hnot_tr : ¬ Transcendental ℚ (P.coeff k) := hnone k hlt
      unfold Transcendental at hnot_tr
      push Not at hnot_tr
      exact hnot_tr
    · have hlead : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
      rw [hP_deg] at hlead
      rw [hlead]
      exact isAlgebraic_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt)]
      exact isAlgebraic_zero
  have heval_zero : P.eval (x i) = 0 := by
    dsimp only [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact hi (isAlgebraic_of_eval_eq_zero_of_all_coeffs_algebraic P hP_monic.ne_zero hcoeffs heval_zero)

/-- **Quadratic Sum–Product Algebraic Closure**:
If `x + y` and `x * y` are both algebraic over `ℚ`, then both `x` and `y` are algebraic over `ℚ`. -/
theorem isAlgebraic_of_sum_and_prod
    {E : Type*} [Field E] [Algebra ℚ E] {x y : E}
    (hsum : IsAlgebraic ℚ (x + y)) (hprod : IsAlgebraic ℚ (x * y)) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  have hleft : ∀ {u v : E}, IsAlgebraic ℚ (u + v) → IsAlgebraic ℚ (u * v) → IsAlgebraic ℚ u := by
    intro u v hs hp
    let P : E[X] := (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v)
    have hP_eq : P = Polynomial.X ^ 2 - Polynomial.C (u + v) * Polynomial.X + Polynomial.C (u * v) := by
      dsimp only [P]; simp only [map_add, map_mul]; ring
    have hP_monic : P.Monic :=
      (Polynomial.monic_X_sub_C u).mul (Polynomial.monic_X_sub_C v)
    have hP_deg : P.natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C u).natDegree_mul (Polynomial.monic_X_sub_C v)]
      simp
    have hcoeffs : ∀ k : ℕ, IsAlgebraic ℚ (P.coeff k) := by
      intro k
      match k with
      | 0 =>
        have hc0 : P.coeff 0 = u * v := by
          rw [hP_eq]; simp
        rw [hc0]; exact hp
      | 1 =>
        have hc1 : P.coeff 1 = -(u + v) := by
          rw [hP_eq]
          simp [pow_two, Polynomial.coeff_X]
        rw [hc1]; exact isAlgebraic_neg hs
      | 2 =>
        have hc2 : P.coeff 2 = 1 := by
          have := hP_monic.leadingCoeff
          rw [Polynomial.leadingCoeff, hP_deg] at this
          exact this
        rw [hc2]; exact isAlgebraic_one
      | k + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP_deg]; omega)]
        exact isAlgebraic_zero
    have heval : P.eval u = 0 := by dsimp [P]; simp
    exact isAlgebraic_of_eval_eq_zero_of_all_coeffs_algebraic P hP_monic.ne_zero hcoeffs heval
  exact ⟨hleft hsum hprod, hleft (add_comm x y ▸ hsum) (mul_comm x y ▸ hprod)⟩

/-! ## Complete Matrix of Unconditional Pairwise Disjunctions for `π` and `e` -/

/-- **Unconditional Transcendence Disjunction for `π + e` and `π · e`**:
At least one of `π + e` and `π · e` is transcendental over `ℚ`. -/
theorem transcendental_piPlusE_or_piTimesE :
    Transcendental ℚ piPlusE ∨ Transcendental ℚ piTimesE := by
  by_contra hboth
  push Not at hboth
  unfold Transcendental at hboth
  push Not at hboth
  have halg := isAlgebraic_of_sum_and_prod hboth.1 hboth.2
  exact transcendental_pi halg.1

/-- **Unconditional Transcendence Disjunction over `ℤ` for `π + e` and `π · e`**. -/
theorem transcendental_int_piPlusE_or_piTimesE :
    Transcendental ℤ (Real.pi + Real.exp 1) ∨ Transcendental ℤ (Real.pi * Real.exp 1) := by
  rcases transcendental_piPlusE_or_piTimesE with h | h
  · exact Or.inl (transcendental_int_iff_rat.mpr h)
  · exact Or.inr (transcendental_int_iff_rat.mpr h)

/-- **Unconditional Irrationality Disjunction for `π + e` and `π · e`**:
At least one of `π + e` and `π · e` is irrational. -/
theorem irrational_piPlusE_or_piTimesE :
    Irrational piPlusE ∨ Irrational piTimesE := by
  rcases transcendental_piPlusE_or_piTimesE with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- **Unconditional Transcendence Disjunction for `π - e` and `π · e`**:
At least one of `π - e` and `π · e` is transcendental over `ℚ`. -/
theorem transcendental_piMinusE_or_piTimesE :
    Transcendental ℚ piMinusE ∨ Transcendental ℚ piTimesE := by
  by_contra hboth
  push Not at hboth
  unfold Transcendental at hboth
  push Not at hboth
  have hsum : IsAlgebraic ℚ (Real.pi + -Real.exp 1) := by
    simpa [piMinusE, sub_eq_add_neg] using hboth.1
  have hprod : IsAlgebraic ℚ (Real.pi * -Real.exp 1) := by
    have : Real.pi * -Real.exp 1 = -piTimesE := by unfold piTimesE; ring
    rw [this]
    exact isAlgebraic_neg hboth.2
  exact transcendental_pi (isAlgebraic_of_sum_and_prod hsum hprod).1

/-- **Unconditional Irrationality Disjunction for `π - e` and `π · e`**. -/
theorem irrational_piMinusE_or_piTimesE :
    Irrational piMinusE ∨ Irrational piTimesE := by
  rcases transcendental_piMinusE_or_piTimesE with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- **Unconditional Transcendence Disjunction for `π + e` and `π - e`**:
At least one of `π + e` and `π - e` is transcendental over `ℚ`. -/
theorem transcendental_piPlusE_or_piMinusE :
    Transcendental ℚ piPlusE ∨ Transcendental ℚ piMinusE := by
  by_contra hboth
  push Not at hboth
  unfold Transcendental at hboth
  push Not at hboth
  have htwo_pi : IsAlgebraic ℚ (piPlusE + piMinusE) := isAlgebraic_add hboth.1 hboth.2
  have hpi : Real.pi = (piPlusE + piMinusE) / 2 := by
    unfold piPlusE piMinusE; ring
  have htwo_alg : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_natCast 2
  have hpi_alg : IsAlgebraic ℚ Real.pi := by
    rw [hpi]
    exact isAlgebraic_div htwo_pi htwo_alg
  exact transcendental_pi hpi_alg

/-- **Unconditional Irrationality Disjunction for `π + e` and `π - e`**. -/
theorem irrational_piPlusE_or_piMinusE :
    Irrational piPlusE ∨ Irrational piMinusE := by
  rcases transcendental_piPlusE_or_piMinusE with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- **Unconditional Transcendence Disjunction for `π · e` and `π / e`**:
At least one of `π · e` and `π / e` is transcendental over `ℚ`. -/
theorem transcendental_piTimesE_or_piDivE :
    Transcendental ℚ piTimesE ∨ Transcendental ℚ piDivE := by
  by_contra hboth
  push Not at hboth
  unfold Transcendental at hboth
  push Not at hboth
  have hpi_sq_eq : Real.pi ^ 2 = piTimesE * piDivE := by
    unfold piTimesE piDivE
    have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    field_simp [he]
  have hpi_sq_alg : IsAlgebraic ℚ (Real.pi ^ 2) := by
    rw [hpi_sq_eq]
    exact isAlgebraic_mul hboth.1 hboth.2
  exact transcendental_pi (IsAlgebraic.of_pow (by decide : 0 < 2) hpi_sq_alg)

/-- **Unconditional Irrationality Disjunction for `π · e` and `π / e`**. -/
theorem irrational_piTimesE_or_piDivE :
    Irrational piTimesE ∨ Irrational piDivE := by
  rcases transcendental_piTimesE_or_piDivE with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- **Unconditional Transcendence Disjunction for `π + e` and `π / e`**:
At least one of `π + e` and `π / e` is transcendental over `ℚ`. -/
theorem transcendental_piPlusE_or_piDivE :
    Transcendental ℚ piPlusE ∨ Transcendental ℚ piDivE := by
  by_contra hboth
  push Not at hboth
  unfold Transcendental at hboth
  push Not at hboth
  have he_eq : eulerNumber = piPlusE / (1 + piDivE) := by
    unfold eulerNumber piPlusE piDivE
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hden_pos : 0 < 1 + Real.pi / Real.exp 1 := by positivity
    field_simp [he_pos.ne', hden_pos.ne']
    ring
  have he_alg : IsAlgebraic ℚ eulerNumber := by
    rw [he_eq]
    exact isAlgebraic_div hboth.1 (isAlgebraic_add isAlgebraic_one hboth.2)
  exact transcendental_eulerNumber he_alg

/-- **Unconditional Irrationality Disjunction for `π + e` and `π / e`**. -/
theorem irrational_piPlusE_or_piDivE :
    Irrational piPlusE ∨ Irrational piDivE := by
  rcases transcendental_piPlusE_or_piDivE with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- **Unconditional Transcendence Disjunction for `π + e` and `π² + e²`**:
At least one of `π + e` and `π² + e²` is transcendental over `ℚ`. -/
theorem transcendental_piPlusE_or_sq_sum :
    Transcendental ℚ piPlusE ∨ Transcendental ℚ (Real.pi ^ 2 + eulerNumber ^ 2) := by
  by_contra hboth
  push Not at hboth
  unfold Transcendental at hboth
  push Not at hboth
  have hprod_eq : piTimesE = (piPlusE ^ 2 - (Real.pi ^ 2 + eulerNumber ^ 2)) / 2 := by
    unfold piTimesE piPlusE eulerNumber; ring
  have hprod_alg : IsAlgebraic ℚ piTimesE := by
    rw [hprod_eq]
    have hsq : IsAlgebraic ℚ (piPlusE ^ 2) := by
      rw [sq]; exact isAlgebraic_mul hboth.1 hboth.1
    exact isAlgebraic_div (isAlgebraic_sub hsq hboth.2) (isAlgebraic_natCast 2)
  exact transcendental_pi (isAlgebraic_of_sum_and_prod hboth.1 hprod_alg).1

/-! ## At-Most-One-Exception Algebraic Pencil Theorems -/

/-- **Unconditional At-Most-One-Exception Linear Pencil Theorem (`π + α · e`)**:
Across the entire field of real algebraic numbers `α ∈ ℝ` (`IsAlgebraic ℚ α`), **at most one**
slope `α` can make `π + α · e` algebraic over `ℚ`. -/
theorem subsingleton_algebraic_linear_pencil :
    {α : ℝ | IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (Real.pi + α * eulerNumber)}.Subsingleton := by
  rintro α₁ ⟨hα₁, h₁⟩ α₂ ⟨hα₂, h₂⟩
  by_contra hne
  have hdiff_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  have he_eq : eulerNumber = ((Real.pi + α₁ * eulerNumber) - (Real.pi + α₂ * eulerNumber)) / (α₁ - α₂) := by
    field_simp [hdiff_ne]; ring
  have he_alg : IsAlgebraic ℚ eulerNumber := by
    rw [he_eq]
    exact isAlgebraic_div (isAlgebraic_sub h₁ h₂) (isAlgebraic_sub hα₁ hα₂)
  exact transcendental_eulerNumber he_alg

/-- **Dichotomy for `π + e` vs. All Other Algebraic Linear Combinations `π + α · e`**:
Unconditionally, either `π + e` is transcendental over `ℚ` (and hence irrational), OR for
**every** real algebraic number `α ≠ 1`, `π + α · e` is transcendental over `ℚ` (and irrational). -/
theorem piPlusE_transcendental_or_all_other_algebraic_slopes_transcendental :
    Transcendental ℚ piPlusE ∨
      (∀ α : ℝ, IsAlgebraic ℚ α → α ≠ 1 → Transcendental ℚ (Real.pi + α * eulerNumber)) := by
  by_cases h : Transcendental ℚ piPlusE
  · exact Or.inl h
  · right
    unfold Transcendental at h
    push Not at h
    have hmem_one : (1 : ℝ) ∈ {α : ℝ | IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (Real.pi + α * eulerNumber)} := by
      refine ⟨isAlgebraic_one, ?_⟩
      simpa [piPlusE, eulerNumber] using h
    intro α hα hne halg_α
    exact hne (subsingleton_algebraic_linear_pencil ⟨hα, halg_α⟩ hmem_one)

open scoped Classical in
/-- **Finite Algebraic Pencil Counting Bound**:
For any finite set `S : Finset ℝ` of real algebraic slopes (`∀ α ∈ S, IsAlgebraic ℚ α`), at least
`S.card - 1` slopes `α ∈ S` make `π + α · e` transcendental over `ℚ` (and irrational). -/
theorem card_transcendental_linear_pencil_ge (S : Finset ℝ)
    (hS : ∀ α ∈ S, IsAlgebraic ℚ α) :
    S.card - 1 ≤
      (S.filter (fun α => Transcendental ℚ (Real.pi + α * eulerNumber))).card := by
  let bad := S.filter (fun α => ¬ Transcendental ℚ (Real.pi + α * eulerNumber))
  have hpart :
      (S.filter (fun α => Transcendental ℚ (Real.pi + α * eulerNumber))).card + bad.card =
      S.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad_le_one : bad.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro α₁ h₁ α₂ h₂
    simp only [bad, Finset.mem_filter, Transcendental, not_not] at h₁ h₂
    exact subsingleton_algebraic_linear_pencil ⟨hS α₁ h₁.1, h₁.2⟩ ⟨hS α₂ h₂.1, h₂.2⟩
  omega

/-- **Unconditional At-Most-One-Exception Exponentially-Scaled Pencil Theorem (`π · e^α`)**:
By the full real Hermite–Lindemann theorem (`hermite_lindemann_real`), across **all** real
algebraic exponents `α ∈ ℝ` (`IsAlgebraic ℚ α`), **at most one** exponent `α` can make
`π · exp(α)` algebraic over `ℚ` (and `α = 0` is already excluded by `transcendental_pi`). -/
theorem subsingleton_algebraic_exp_scaled_pi :
    {α : ℝ | IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (Real.pi * Real.exp α)}.Subsingleton := by
  rintro α₁ ⟨hα₁, h₁⟩ α₂ ⟨hα₂, h₂⟩
  by_contra hne
  have hdiff_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_alg : IsAlgebraic ℚ (α₁ - α₂) := isAlgebraic_sub hα₁ hα₂
  have hexp_eq : Real.exp (α₁ - α₂) = (Real.pi * Real.exp α₁) / (Real.pi * Real.exp α₂) := by
    rw [Real.exp_sub]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have he₂_ne : Real.exp α₂ ≠ 0 := Real.exp_ne_zero α₂
    field_simp [hpi_ne, he₂_ne]
  have hexp_alg : IsAlgebraic ℚ (Real.exp (α₁ - α₂)) := by
    rw [hexp_eq]
    exact isAlgebraic_div h₁ h₂
  exact hermite_lindemann_real (α₁ - α₂) hdiff_alg hdiff_ne hexp_alg

/-! ## Universal Polynomial Transcendence under Algebraic Independence of `(e, π)` -/

private lemma mvPolynomial_pow_totalDegree {σ : Type*} (P : MvPolynomial σ ℚ) (hP : P ≠ 0) :
    ∀ k : ℕ, P ^ k ≠ 0 ∧ (P ^ k).totalDegree = k * P.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hne, hdeg⟩ := mvPolynomial_pow_totalDegree P hP k
    refine ⟨mul_ne_zero hne hP, ?_⟩
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain hne hP, hdeg]
    ring

private lemma mvPolynomial_poly_aeval_ne_zero {σ : Type*}
    (P : MvPolynomial σ ℚ) (hdeg_pos : 1 ≤ P.totalDegree)
    (q : ℚ[X]) (hq : q ≠ 0) :
    Polynomial.aeval P q ≠ 0 := by
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hdeg_pos; omega
  let m : ℕ := q.natDegree
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
    rw [hq_eq] at hq ⊢
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    intro h0
    apply hq
    have hc0 : q.coeff 0 = 0 := by simpa using congrArg (fun f : MvPolynomial σ ℚ => f.coeff 0) h0
    simp [hc0]
  · intro haeval_zero
    let lead : MvPolynomial σ ℚ := MvPolynomial.C (q.coeff m) * P ^ m
    let rest : MvPolynomial σ ℚ :=
      ∑ k ∈ Finset.range m, MvPolynomial.C (q.coeff k) * P ^ k
    have hsplit : Polynomial.aeval P q = lead + rest := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self m), Finset.sum_range_succ, add_comm]
      simp only [lead, rest, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hlc_ne : q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hPm := mvPolynomial_pow_totalDegree P hP_ne m
    have hC_ne : (MvPolynomial.C (q.coeff m) : MvPolynomial σ ℚ) ≠ 0 := by
      simpa using hlc_ne
    have hlead_deg : lead.totalDegree = m * P.totalDegree := by
      dsimp only [lead]
      rw [MvPolynomial.totalDegree_mul_of_isDomain hC_ne hPm.1, MvPolynomial.totalDegree_C,
        zero_add, hPm.2]
    have hrest_deg_lt : rest.totalDegree < lead.totalDegree := by
      rw [hlead_deg]
      dsimp only [rest]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (Nat.mul_pos hm_pos hdeg_pos)]
      intro k hk
      simp only [Finset.mem_range] at hk
      by_cases hck : q.coeff k = 0
      · simp [hck, Nat.mul_pos hm_pos hdeg_pos]
      · have hCk_ne : (MvPolynomial.C (q.coeff k) : MvPolynomial σ ℚ) ≠ 0 := by
          simpa using hck
        have hPk := mvPolynomial_pow_totalDegree P hP_ne k
        rw [MvPolynomial.totalDegree_mul_of_isDomain hCk_ne hPk.1, MvPolynomial.totalDegree_C,
          zero_add, hPk.2]
        exact Nat.mul_lt_mul_of_pos_right hk hdeg_pos
    have htot : (Polynomial.aeval P q).totalDegree = m * P.totalDegree := by
      rw [hsplit, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hrest_deg_lt, hlead_deg]
    rw [haeval_zero, MvPolynomial.totalDegree_zero] at htot
    have : 0 < m * P.totalDegree := Nat.mul_pos hm_pos hdeg_pos
    omega

/-- **Universal Nonconstant Multivariate Polynomial Transcendence Reduction**:
Under `AlgebraicIndependentEulerPi`, for **every** bivariate polynomial
`P : MvPolynomial (Fin 2) ℚ` of positive total degree (`1 ≤ P.totalDegree`), the real number
`P(e, π)` is transcendental over `ℚ` (and hence irrational). -/
theorem transcendental_aeval_of_algebraicIndependentEulerPi
    (hindep : AlgebraicIndependentEulerPi)
    (P : MvPolynomial (Fin 2) ℚ) (hdeg : 1 ≤ P.totalDegree) :
    Transcendental ℚ (MvPolynomial.aeval ![(Real.exp 1 : ℝ), Real.pi] P) := by
  intro halg
  rcases halg with ⟨q, hq_ne, hq_eval⟩
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval ![(Real.exp 1 : ℝ), Real.pi]
  have hcomp : Polynomial.aeval (ev P) q = ev (Polynomial.aeval P q) :=
    Polynomial.aeval_algHom_apply ev P q
  change Polynomial.aeval (ev P) q = 0 at hq_eval
  rw [hcomp, ← map_zero ev] at hq_eval
  have hpoly_zero : Polynomial.aeval P q = 0 := hindep hq_eval
  exact mvPolynomial_poly_aeval_ne_zero P hdeg q hq_ne hpoly_zero

/-- Under `AlgebraicIndependentEulerPi`, both `π + e` and `π · e` (as well as `π - e` and `π / e`)
are simultaneously transcendental over `ℚ` and irrational. -/
theorem simultaneous_transcendence_and_irrationality_of_algebraicIndependentEulerPi
    (hindep : AlgebraicIndependentEulerPi) :
    Transcendental ℚ piPlusE ∧
    Transcendental ℚ piTimesE ∧
    Transcendental ℚ piMinusE ∧
    Transcendental ℚ piDivE ∧
    Irrational piPlusE ∧
    Irrational piTimesE := by
  have hplus : Transcendental ℚ piPlusE := by
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 + MvPolynomial.X 0
    have hdeg : 1 ≤ P.totalDegree := by
      have hc : P.coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h
          have := congrArg (fun f => f 0) h
          simp at this
        dsimp [P]
        simp [MvPolynomial.coeff_X, hne]
      have hmem : Finsupp.single (1 : Fin 2) 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
      have hle := Finset.le_sup (f := fun s => s.sum (fun _ e => e)) hmem
      simpa [MvPolynomial.totalDegree] using hle
    have htr := transcendental_aeval_of_algebraicIndependentEulerPi hindep P hdeg
    simpa [P, piPlusE] using htr
  have htimes : Transcendental ℚ piTimesE := by
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 * MvPolynomial.X 0
    have hdeg : 1 ≤ P.totalDegree := by
      have h0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
      have h1_ne : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 1
      dsimp only [P]
      rw [MvPolynomial.totalDegree_mul_of_isDomain h1_ne h0_ne,
        MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      omega
    have htr := transcendental_aeval_of_algebraicIndependentEulerPi hindep P hdeg
    simpa [P, piTimesE] using htr
  have hminus : Transcendental ℚ piMinusE := by
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 - MvPolynomial.X 0
    have hdeg : 1 ≤ P.totalDegree := by
      have hc : P.coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h
          have := congrArg (fun f => f 0) h
          simp at this
        dsimp [P]
        simp [MvPolynomial.coeff_X, hne]
      have hmem : Finsupp.single (1 : Fin 2) 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
      have hle := Finset.le_sup (f := fun s => s.sum (fun _ e => e)) hmem
      simpa [MvPolynomial.totalDegree] using hle
    have htr := transcendental_aeval_of_algebraicIndependentEulerPi hindep P hdeg
    simpa [P, piMinusE] using htr
  have hdiv : Transcendental ℚ piDivE := by
    intro hdiv_alg
    rcases hdiv_alg with ⟨q, hq_ne, hq_eval⟩
    let m : ℕ := q.natDegree
    let P : MvPolynomial (Fin 2) ℚ :=
      ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C (q.coeff k) * (MvPolynomial.X 1) ^ k * (MvPolynomial.X 0) ^ (m - k)
    have hP_eval : MvPolynomial.aeval ![(Real.exp 1 : ℝ), Real.pi] P = 0 := by
      dsimp only [P]
      rw [map_sum]
      have hq_sum : Polynomial.aeval piDivE q =
          ∑ k ∈ Finset.range (m + 1), (q.coeff k : ℝ) * piDivE ^ k := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self m)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Algebra.smul_def]
      have hmul_zero : (Real.exp 1) ^ m * Polynomial.aeval piDivE q = 0 := by
        rw [hq_eval, mul_zero]
      rw [hq_sum, Finset.mul_sum] at hmul_zero
      rw [← hmul_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_ratCast]
      unfold piDivE
      have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      rw [div_pow]
      have hexp_split : Real.exp 1 ^ m = Real.exp 1 ^ k * Real.exp 1 ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hk)]
      rw [hexp_split]
      field_simp [he_ne]
    have hP_zero : P = 0 := hindep (hP_eval.trans (map_zero _).symm)
    have hlc_ne : q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hcoeff_m :
        P.coeff (Finsupp.single (1 : Fin 2) m) = q.coeff m := by
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m ?_ (fun hnot => absurd (Finset.self_mem_range_succ m) hnot)]
      · simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
      · intro k hk hkm
        simp only [Finset.mem_range] at hk
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.coeff_monomial]
        rw [ite_eq_right_iff]
        intro heq
        exfalso
        have h0 := congrArg (fun f => f (0 : Fin 2)) heq
        simp at h0
        omega
    rw [hP_zero] at hcoeff_m
    simp at hcoeff_m
    exact hlc_ne hcoeff_m.symm
  exact ⟨hplus, htimes, hminus, hdiv, hplus.irrational, htimes.irrational⟩

end TruthMines.PiPlusEAndHermiteLindemann

end
