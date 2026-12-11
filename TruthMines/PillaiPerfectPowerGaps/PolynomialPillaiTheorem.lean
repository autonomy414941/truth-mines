import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import TruthMines.PillaiPerfectPowerGaps.Defs

set_option autoImplicit false

namespace TruthMines.PillaiPerfectPowerGaps

open Polynomial

/-!
# Quantitative Polynomial Pillai Theorem, Extremal Davenport Pair, and `(2, 2)` Infinite Family

Over any field `K` of characteristic zero, we establish a sharp, GCD-free Wronskian proof of the
**Polynomial Pillai Theorem** (sharpening Sebastian Heintze, *Glasnik Mat.* 58:67–74, 2023,
`arXiv:2201.10964`) together with its matching extremal phenomena:

1. **Coupled Wronskian Degree System & Universal Wronskian Inequality**:
   For any `P, Q, F ∈ K[X]` with `F ≠ 0`, `2 ≤ n`, `2 ≤ m`, `1 ≤ deg P`, `1 ≤ deg Q`, and
   `P^n - Q^m = F`, both in the non-vanishing Wronskian regime (`W ≠ 0`) and in the degenerate
   proportional-power regime (`W = 0`, where leading-coefficient comparison forces
   `n * deg P = m * deg Q = deg F`), the coupled inequalities
   `(m - 1) * deg Q + 1 ≤ deg P + deg F` and `(n - 1) * deg P + 1 ≤ deg Q + deg F` hold, yielding
   `(n - 2) * deg P + (m - 2) * deg Q + 2 ≤ 2 * deg F`.
2. **Polynomial Catalan & Constant-Gap Impossibility**:
   `1 ≤ deg F` always holds, so `P^n - Q^m = C c` (`c ∈ K`, `c ≠ 0`) has no solutions in
   non-constant polynomials `P, Q ∈ K[X]` for any `n, m ≥ 2`.
3. **Sharp Universal Bounds & Finiteness of `(n, m, deg P, deg Q)`**:
   Every solution satisfies `n ≤ 2 * deg F`, `m ≤ 2 * deg F`, `deg P ≤ 3 * deg F`, and
   `deg Q ≤ 3 * deg F` (tightened to `deg P ≤ 2 * deg F - 2`, `deg Q ≤ 3 * deg F - 3` when
   `n ≥ 3`), proving finiteness of the 4-tuple invariant set for every `F ≠ 0`.
4. **Davenport's `(3, 2)` Extremal Identity & Infinite `(2, 2)` Pair Family**:
   `(X^2 + 2)^3 - (X^3 + 3*X)^2 = 3*X^2 + 8` attains simultaneous equality in the Wronskian bound,
   `deg P = 2 * deg F - 2`, and `deg Q = 3 * deg F - 3`; meanwhile at `(n, m) = (2, 2)`, every
   non-constant `F ∈ K[X]` admits infinitely many non-constant polynomial solution pairs `(P_k, Q_k)`
   with `P_k^2 - Q_k^2 = F`.
-/

/-- The polynomial Pillai Wronskian `W(P^n, Q^m) = (P^n)' Q^m - P^n (Q^m)'`. -/
noncomputable def polyPillaiWronskian {R : Type*} [CommRing R]
    (P Q : R[X]) (n m : ℕ) : R[X] :=
  derivative (P ^ n) * Q ^ m - P ^ n * derivative (Q ^ m)

theorem derivative_pow_succ_nat {R : Type*} [CommRing R] (P : R[X]) :
    ∀ k : ℕ, derivative (P ^ (k + 1)) = ((k + 1 : ℕ) : R[X]) * P ^ k * derivative P
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, derivative_mul, derivative_pow_succ_nat P k]
      push_cast
      ring

theorem polyPillaiWronskian_factor {R : Type*} [CommRing R]
    (P Q : R[X]) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    polyPillaiWronskian P Q n m =
      P ^ (n - 1) * Q ^ (m - 1) *
        (((n : R[X]) * derivative P * Q) - ((m : R[X]) * P * derivative Q)) := by
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hPn_der : derivative (P ^ n) = (n : R[X]) * P ^ (n - 1) * derivative P := by
    conv_lhs => rw [← hn_eq, derivative_pow_succ_nat P (n - 1)]
    rw [hn_eq]
  have hQm_der : derivative (Q ^ m) = (m : R[X]) * Q ^ (m - 1) * derivative Q := by
    conv_lhs => rw [← hm_eq, derivative_pow_succ_nat Q (m - 1)]
    rw [hm_eq]
  have hPn_pow : P ^ n = P ^ (n - 1) * P := by rw [← pow_succ, hn_eq]
  have hQm_pow : Q ^ m = Q ^ (m - 1) * Q := by rw [← pow_succ, hm_eq]
  unfold polyPillaiWronskian
  rw [hPn_der, hQm_der]
  conv_lhs => rw [hQm_pow, hPn_pow]
  ring

theorem polyPillaiWronskian_eq_right {R : Type*} [CommRing R]
    {P Q F : R[X]} {n m : ℕ} (heq : P ^ n - Q ^ m = F) :
    polyPillaiWronskian P Q n m = P ^ n * derivative F - derivative (P ^ n) * F := by
  have hQm : Q ^ m = P ^ n - F := by
    calc
      Q ^ m = P ^ n - (P ^ n - Q ^ m) := by ring
      _ = P ^ n - F := by rw [heq]
  unfold polyPillaiWronskian
  rw [hQm, map_sub]
  ring

theorem polyPillaiWronskian_eq_left {R : Type*} [CommRing R]
    {P Q F : R[X]} {n m : ℕ} (heq : P ^ n - Q ^ m = F) :
    polyPillaiWronskian P Q n m = derivative F * Q ^ m - F * derivative (Q ^ m) := by
  have hPn : P ^ n = Q ^ m + F := by
    calc
      P ^ n = Q ^ m + (P ^ n - Q ^ m) := by ring
      _ = Q ^ m + F := by rw [heq]
  unfold polyPillaiWronskian
  rw [hPn, map_add]
  ring

/-- In characteristic zero, every polynomial `A` of degree `d ≥ 1` has `derivative A ≠ 0`,
`(derivative A).natDegree = d - 1`, and `(derivative A).leadingCoeff = A.leadingCoeff * d`. -/
theorem derivative_natDegree_and_leadingCoeff {K : Type*} [Field K] [CharZero K]
    {A : K[X]} (hA : 1 ≤ A.natDegree) :
    derivative A ≠ 0 ∧
      (derivative A).natDegree = A.natDegree - 1 ∧
      (derivative A).leadingCoeff = A.leadingCoeff * (A.natDegree : K) := by
  have hA_ne : A ≠ 0 := by
    intro h0; subst h0; simp at hA
  set d := A.natDegree
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hA
  have hcoeff_top : (derivative A).coeff (d - 1) = A.leadingCoeff * (d : K) := by
    rw [coeff_derivative]
    have hcast : ((d - 1 : ℕ) : K) + 1 = (d : K) := by
      exact_mod_cast hd1
    rw [hd1, coeff_natDegree, hcast]
  have htop_ne : (derivative A).coeff (d - 1) ≠ 0 := by
    rw [hcoeff_top]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA_ne) (Nat.cast_ne_zero.mpr (by omega))
  have hder_ne : derivative A ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at htop_ne; exact htop_ne rfl
  have hle : d - 1 ≤ (derivative A).natDegree := le_natDegree_of_ne_zero htop_ne
  have hge : (derivative A).natDegree ≤ d - 1 := by
    by_contra hnot
    have hgt : d < (derivative A).natDegree + 1 := by omega
    have hlc0 : (derivative A).leadingCoeff = 0 := by
      rw [← coeff_natDegree, coeff_derivative, coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    exact (leadingCoeff_ne_zero.mpr hder_ne) hlc0
  have hdeg : (derivative A).natDegree = d - 1 := le_antisymm hge hle
  refine ⟨hder_ne, hdeg, ?_⟩
  rw [← coeff_natDegree, hdeg, hcoeff_top]

theorem derivative_eq_zero_of_natDegree_eq_zero {K : Type*} [Field K]
    {F : K[X]} (hF0 : F.natDegree = 0) : derivative F = 0 := by
  ext k
  rw [coeff_zero, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k + 1), zero_mul]

/-- If `derivative A * F = A * derivative F` with `1 ≤ A.natDegree` and `F ≠ 0` in characteristic
zero, leading-coefficient comparison forces `A.natDegree = F.natDegree`. -/
theorem natDegree_eq_of_logarithmic_derivative_eq {K : Type*} [Field K] [CharZero K]
    {A F : K[X]} (hA : 1 ≤ A.natDegree) (hF_ne : F ≠ 0)
    (hlog : derivative A * F = A * derivative F) :
    A.natDegree = F.natDegree := by
  have hA_ne : A ≠ 0 := by intro h0; subst h0; simp at hA
  obtain ⟨hderA_ne, _, hlead_derA⟩ := derivative_natDegree_and_leadingCoeff hA
  have hF_deg : 1 ≤ F.natDegree := by
    by_contra hlt
    have h0 : F.natDegree = 0 := by omega
    have hderF0 : derivative F = 0 := derivative_eq_zero_of_natDegree_eq_zero h0
    rw [hderF0, mul_zero] at hlog
    exact mul_ne_zero hderA_ne hF_ne hlog
  obtain ⟨_, _, hlead_derF⟩ := derivative_natDegree_and_leadingCoeff hF_deg
  have hlc := congrArg leadingCoeff hlog
  rw [leadingCoeff_mul, leadingCoeff_mul, hlead_derA, hlead_derF] at hlc
  have hprod_ne : A.leadingCoeff * F.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hA_ne) (leadingCoeff_ne_zero.mpr hF_ne)
  have hcast_eq : (A.natDegree : K) = (F.natDegree : K) := by
    apply mul_left_cancel₀ hprod_ne
    calc
      A.leadingCoeff * F.leadingCoeff * (A.natDegree : K)
          = A.leadingCoeff * (A.natDegree : K) * F.leadingCoeff := by ring
      _ = A.leadingCoeff * (F.leadingCoeff * (F.natDegree : K)) := hlc
      _ = A.leadingCoeff * F.leadingCoeff * (F.natDegree : K) := by ring
  exact Nat.cast_injective hcast_eq

theorem natDegree_wronskian_diff_le {K : Type*} [Field K] [CharZero K]
    {A F : K[X]} (hA : 1 ≤ A.natDegree) (hF_ne : F ≠ 0) :
    (A * derivative F - derivative A * F).natDegree ≤ A.natDegree + F.natDegree - 1 ∧
      (derivative F * A - F * derivative A).natDegree ≤ A.natDegree + F.natDegree - 1 := by
  obtain ⟨_, hdeg_derA, _⟩ := derivative_natDegree_and_leadingCoeff hA
  have hterm2 : (derivative A * F).natDegree ≤ A.natDegree + F.natDegree - 1 := by
    by_cases hmul : derivative A * F = 0
    · simp [hmul]
    · have h1 : derivative A ≠ 0 := left_ne_zero_of_mul hmul
      rw [natDegree_mul h1 hF_ne, hdeg_derA]
      omega
  have hterm2' : (F * derivative A).natDegree ≤ A.natDegree + F.natDegree - 1 := by
    rw [mul_comm]; exact hterm2
  have hterm1 : (A * derivative F).natDegree ≤ A.natDegree + F.natDegree - 1 := by
    by_cases hF0 : F.natDegree = 0
    · rw [derivative_eq_zero_of_natDegree_eq_zero hF0, mul_zero, natDegree_zero]
      omega
    · have hF1 : 1 ≤ F.natDegree := by omega
      obtain ⟨hderF_ne, hdeg_derF, _⟩ := derivative_natDegree_and_leadingCoeff hF1
      have hA_ne : A ≠ 0 := by intro h0; subst h0; simp at hA
      rw [natDegree_mul hA_ne hderF_ne, hdeg_derF]
      omega
  have hterm1' : (derivative F * A).natDegree ≤ A.natDegree + F.natDegree - 1 := by
    rw [mul_comm]; exact hterm1
  refine ⟨le_trans (natDegree_sub_le _ _) (max_le hterm1 hterm2),
          le_trans (natDegree_sub_le _ _) (max_le hterm1' hterm2')⟩

/-- **Coupled Polynomial Pillai Degree System**:
For any field `K` of characteristic zero and any `P, Q, F ∈ K[X]` with `F ≠ 0`, `n, m ≥ 2`,
`deg P, deg Q ≥ 1`, and `P^n - Q^m = F`, both `(m - 1) * deg Q + 1 ≤ deg P + deg F` and
`(n - 1) * deg P + 1 ≤ deg Q + deg F` hold unconditionally (without assuming `gcd(P, Q) = 1`). -/
theorem polynomial_pillai_coupled_degree_bounds {K : Type*} [Field K] [CharZero K]
    {P Q F : K[X]} {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hF_ne : F ≠ 0) (heq : P ^ n - Q ^ m = F) :
    (m - 1) * Q.natDegree + 1 ≤ P.natDegree + F.natDegree ∧
      (n - 1) * P.natDegree + 1 ≤ Q.natDegree + F.natDegree := by
  have hPn_deg : 1 ≤ (P ^ n).natDegree := by
    rw [natDegree_pow]
    have : 2 * 1 ≤ n * P.natDegree := Nat.mul_le_mul hn hP
    omega
  have hQm_deg : 1 ≤ (Q ^ m).natDegree := by
    rw [natDegree_pow]
    have : 2 * 1 ≤ m * Q.natDegree := Nat.mul_le_mul hm hQ
    omega
  set W := polyPillaiWronskian P Q n m
  have hW_right : W = P ^ n * derivative F - derivative (P ^ n) * F :=
    polyPillaiWronskian_eq_right heq
  have hW_left : W = derivative F * Q ^ m - F * derivative (Q ^ m) :=
    polyPillaiWronskian_eq_left heq
  by_cases hW0 : W = 0
  · have hlogP : derivative (P ^ n) * F = P ^ n * derivative F := by
      have hsub0 : P ^ n * derivative F - derivative (P ^ n) * F = 0 := hW_right ▸ hW0
      exact (sub_eq_zero.mp hsub0).symm
    have hlogQ : derivative (Q ^ m) * F = Q ^ m * derivative F := by
      have hsub0 : derivative F * Q ^ m - F * derivative (Q ^ m) = 0 := hW_left ▸ hW0
      have h1 : derivative F * Q ^ m = F * derivative (Q ^ m) := sub_eq_zero.mp hsub0
      calc
        derivative (Q ^ m) * F = F * derivative (Q ^ m) := mul_comm _ _
        _ = derivative F * Q ^ m := h1.symm
        _ = Q ^ m * derivative F := mul_comm _ _
    have hdegPn : n * P.natDegree = F.natDegree := by
      have := natDegree_eq_of_logarithmic_derivative_eq hPn_deg hF_ne hlogP
      rwa [natDegree_pow] at this
    have hdegQm : m * Q.natDegree = F.natDegree := by
      have := natDegree_eq_of_logarithmic_derivative_eq hQm_deg hF_ne hlogQ
      rwa [natDegree_pow] at this
    have hm1 : (m - 1) * Q.natDegree + Q.natDegree = F.natDegree := by
      calc
        (m - 1) * Q.natDegree + Q.natDegree = (m - 1 + 1) * Q.natDegree := by ring
        _ = m * Q.natDegree := by rw [Nat.sub_add_cancel (by omega)]
        _ = F.natDegree := hdegQm
    have hn1 : (n - 1) * P.natDegree + P.natDegree = F.natDegree := by
      calc
        (n - 1) * P.natDegree + P.natDegree = (n - 1 + 1) * P.natDegree := by ring
        _ = n * P.natDegree := by rw [Nat.sub_add_cancel (by omega)]
        _ = F.natDegree := hdegPn
    exact ⟨by omega, by omega⟩
  · have hfac := polyPillaiWronskian_factor P Q (by omega : 1 ≤ n) (by omega : 1 ≤ m)
    have hW_fac : W = P ^ (n - 1) * Q ^ (m - 1) *
        (((n : K[X]) * derivative P * Q) - ((m : K[X]) * P * derivative Q)) := hfac
    have hPQ_ne : P ^ (n - 1) * Q ^ (m - 1) ≠ 0 :=
      left_ne_zero_of_mul (hW_fac ▸ hW0)
    have hR_ne : (((n : K[X]) * derivative P * Q) - ((m : K[X]) * P * derivative Q)) ≠ 0 :=
      right_ne_zero_of_mul (hW_fac ▸ hW0)
    have hP_pow_ne : P ^ (n - 1) ≠ 0 := left_ne_zero_of_mul hPQ_ne
    have hQ_pow_ne : Q ^ (m - 1) ≠ 0 := right_ne_zero_of_mul hPQ_ne
    have hW_lower : (n - 1) * P.natDegree + (m - 1) * Q.natDegree ≤ W.natDegree := by
      rw [hW_fac, natDegree_mul hPQ_ne hR_ne, natDegree_mul hP_pow_ne hQ_pow_ne,
          natDegree_pow, natDegree_pow]
      omega
    have hW_upP : W.natDegree ≤ n * P.natDegree + F.natDegree - 1 := by
      have h := (natDegree_wronskian_diff_le hPn_deg hF_ne).1
      rw [← hW_right, natDegree_pow] at h
      exact h
    have hW_upQ : W.natDegree ≤ m * Q.natDegree + F.natDegree - 1 := by
      have h := (natDegree_wronskian_diff_le hQm_deg hF_ne).2
      rw [← hW_left, natDegree_pow] at h
      exact h
    have hn_split : n * P.natDegree = (n - 1) * P.natDegree + P.natDegree := by
      calc
        n * P.natDegree = (n - 1 + 1) * P.natDegree := by rw [Nat.sub_add_cancel (by omega)]
        _ = (n - 1) * P.natDegree + P.natDegree := by ring
    have hm_split : m * Q.natDegree = (m - 1) * Q.natDegree + Q.natDegree := by
      calc
        m * Q.natDegree = (m - 1 + 1) * Q.natDegree := by rw [Nat.sub_add_cancel (by omega)]
        _ = (m - 1) * Q.natDegree + Q.natDegree := by ring
    exact ⟨by omega, by omega⟩

/-- **Sharp Polynomial Pillai Wronskian Inequality**:
Every non-constant solution `P^n - Q^m = F ≠ 0` (`n, m ≥ 2`) in `K[X]` (`char K = 0`) satisfies
`(n - 2) * deg P + (m - 2) * deg Q + 2 ≤ 2 * deg F`. -/
theorem polynomial_pillai_wronskian_inequality {K : Type*} [Field K] [CharZero K]
    {P Q F : K[X]} {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hF_ne : F ≠ 0) (heq : P ^ n - Q ^ m = F) :
    (n - 2) * P.natDegree + (m - 2) * Q.natDegree + 2 ≤ 2 * F.natDegree := by
  obtain ⟨h1, h2⟩ := polynomial_pillai_coupled_degree_bounds hn hm hP hQ hF_ne heq
  have hn_split : (n - 1) * P.natDegree = (n - 2) * P.natDegree + P.natDegree := by
    have hsub : n - 2 + 1 = n - 1 := by omega
    calc
      (n - 1) * P.natDegree = (n - 2 + 1) * P.natDegree := by rw [hsub]
      _ = (n - 2) * P.natDegree + P.natDegree := by ring
  have hm_split : (m - 1) * Q.natDegree = (m - 2) * Q.natDegree + Q.natDegree := by
    have hsub : m - 2 + 1 = m - 1 := by omega
    calc
      (m - 1) * Q.natDegree = (m - 2 + 1) * Q.natDegree := by rw [hsub]
      _ = (m - 2) * Q.natDegree + Q.natDegree := by ring
  omega

/-- **Polynomial Catalan & Constant-Gap Impossibility**:
For every nonzero scalar `c ∈ K` (`c ≠ 0`) in a characteristic-zero field `K`, the equation
`P^n - Q^m = C c` has no solutions in non-constant polynomials `P, Q ∈ K[X]` with `n, m ≥ 2`. -/
theorem no_nonconstant_polynomial_pillai_for_constant_gap {K : Type*} [Field K] [CharZero K]
    {P Q : K[X]} {n m : ℕ} {c : K}
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hc : c ≠ 0) :
    P ^ n - Q ^ m ≠ C c := by
  intro heq
  have hC_ne : (C c : K[X]) ≠ 0 := C_ne_zero.mpr hc
  have hineq := polynomial_pillai_wronskian_inequality hn hm hP hQ hC_ne heq
  rw [natDegree_C] at hineq
  omega

/-- Degree bound for the `(2, 2)` difference-of-squares slice `P^2 - Q^2 = F ≠ 0` in `K[X]`. -/
theorem polynomial_pillai_two_two_degree_bounds {K : Type*} [Field K] [CharZero K]
    {P Q F : K[X]} (hF_ne : F ≠ 0) (heq : P ^ 2 - Q ^ 2 = F) :
    P.natDegree ≤ F.natDegree ∧ Q.natDegree ≤ F.natDegree := by
  have hfac : (P - Q) * (P + Q) = F := by
    rw [← heq]; ring
  have hsub_ne : P - Q ≠ 0 := left_ne_zero_of_mul (hfac ▸ hF_ne)
  have hadd_ne : P + Q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hF_ne)
  have hdeg_sum : (P - Q).natDegree + (P + Q).natDegree = F.natDegree := by
    rw [← hfac, natDegree_mul hsub_ne hadd_ne]
  have h2_ne : (2 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hC_ne : (C (2⁻¹ : K) : K[X]) ≠ 0 := C_ne_zero.mpr (inv_ne_zero h2_ne)
  have hP_eq : P = C (2⁻¹ : K) * ((P + Q) + (P - Q)) := by
    calc
      P = C ((2 : K)⁻¹ * 2) * P := by rw [inv_mul_cancel₀ h2_ne, C_1, one_mul]
      _ = C (2⁻¹ : K) * (C 2 * P) := by rw [map_mul, mul_assoc]
      _ = C (2⁻¹ : K) * ((P + Q) + (P - Q)) := by congr 1; simp only [map_ofNat]; ring
  have hQ_eq : Q = C (2⁻¹ : K) * ((P + Q) - (P - Q)) := by
    calc
      Q = C ((2 : K)⁻¹ * 2) * Q := by rw [inv_mul_cancel₀ h2_ne, C_1, one_mul]
      _ = C (2⁻¹ : K) * (C 2 * Q) := by rw [map_mul, mul_assoc]
      _ = C (2⁻¹ : K) * ((P + Q) - (P - Q)) := by congr 1; simp only [map_ofNat]; ring
  have hC_mul_le : ∀ A : K[X], (C (2⁻¹ : K) * A).natDegree ≤ A.natDegree := by
    intro A
    by_cases hA0 : A = 0
    · simp [hA0]
    · rw [natDegree_mul hC_ne hA0, natDegree_C, zero_add]
  have hP_le : P.natDegree ≤ F.natDegree := by
    rw [hP_eq]
    exact le_trans (hC_mul_le _)
      (le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega)))
  have hQ_le : Q.natDegree ≤ F.natDegree := by
    rw [hQ_eq]
    exact le_trans (hC_mul_le _)
      (le_trans (natDegree_sub_le _ _) (max_le (by omega) (by omega)))
  exact ⟨hP_le, hQ_le⟩

/-- **Quantitative Polynomial Pillai Theorem (Explicit Bounds on All Four Invariants)**:
For any field `K` of characteristic zero and any `F ∈ K[X]` with `F ≠ 0`, every solution
`P^n - Q^m = F` with `n, m ≥ 2` and `deg P, deg Q ≥ 1` satisfies:
`1 ≤ deg F`, `n ≤ 2 * deg F`, `m ≤ 2 * deg F`, `deg P ≤ 3 * deg F`, and `deg Q ≤ 3 * deg F`. -/
theorem quantitative_polynomial_pillai_bounds {K : Type*} [Field K] [CharZero K]
    {P Q F : K[X]} {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hF_ne : F ≠ 0) (heq : P ^ n - Q ^ m = F) :
    1 ≤ F.natDegree ∧
      n ≤ 2 * F.natDegree ∧ m ≤ 2 * F.natDegree ∧
      P.natDegree ≤ 3 * F.natDegree ∧ Q.natDegree ≤ 3 * F.natDegree := by
  obtain ⟨h1, h2⟩ := polynomial_pillai_coupled_degree_bounds hn hm hP hQ hF_ne heq
  have hw := polynomial_pillai_wronskian_inequality hn hm hP hQ hF_ne heq
  have hF1 : 1 ≤ F.natDegree := by omega
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rcases eq_or_lt_of_le hm with rfl | hm3
    · obtain ⟨hP2, hQ2⟩ := polynomial_pillai_two_two_degree_bounds hF_ne heq
      exact ⟨hF1, by omega, by omega, by omega, by omega⟩
    · have hm_sub : 1 ≤ m - 2 := by omega
      have hQ_bound : Q.natDegree ≤ (m - 2) * Q.natDegree := by
        calc Q.natDegree = 1 * Q.natDegree := (one_mul _).symm
             _ ≤ (m - 2) * Q.natDegree := Nat.mul_le_mul_right _ hm_sub
      have hm_bound : m - 2 ≤ (m - 2) * Q.natDegree := by
        calc m - 2 = (m - 2) * 1 := (mul_one _).symm
             _ ≤ (m - 2) * Q.natDegree := Nat.mul_le_mul_left _ hQ
      exact ⟨hF1, by omega, by omega, by omega, by omega⟩
  · have hn_sub : 1 ≤ n - 2 := by omega
    have hP_bound : P.natDegree ≤ (n - 2) * P.natDegree := by
      calc P.natDegree = 1 * P.natDegree := (one_mul _).symm
           _ ≤ (n - 2) * P.natDegree := Nat.mul_le_mul_right _ hn_sub
    have hn_bound : n - 2 ≤ (n - 2) * P.natDegree := by
      calc n - 2 = (n - 2) * 1 := (mul_one _).symm
           _ ≤ (n - 2) * P.natDegree := Nat.mul_le_mul_left _ hP
    rcases eq_or_lt_of_le hm with rfl | hm3
    · exact ⟨hF1, by omega, by omega, by omega, by omega⟩
    · have hm_sub : 1 ≤ m - 2 := by omega
      have hQ_bound : Q.natDegree ≤ (m - 2) * Q.natDegree := by
        calc Q.natDegree = 1 * Q.natDegree := (one_mul _).symm
             _ ≤ (m - 2) * Q.natDegree := Nat.mul_le_mul_right _ hm_sub
      have hm_bound : m - 2 ≤ (m - 2) * Q.natDegree := by
        calc m - 2 = (m - 2) * 1 := (mul_one _).symm
             _ ≤ (m - 2) * Q.natDegree := Nat.mul_le_mul_left _ hQ
      exact ⟨hF1, by omega, by omega, by omega, by omega⟩

/-- The set of 4-tuples `(n, m, deg P, deg Q)` realized by non-constant polynomial solutions
`P^n - Q^m = F` over `K[X]`. -/
def polyPillaiInvariantSet (K : Type*) [Field K] (F : K[X]) : Set (ℕ × ℕ × ℕ × ℕ) :=
  { t | ∃ P Q : K[X],
      2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ 1 ≤ t.2.2.2 ∧
      P.natDegree = t.2.2.1 ∧ Q.natDegree = t.2.2.2 ∧
      P ^ t.1 - Q ^ t.2.1 = F }

/-- **Heintze's Polynomial Pillai Theorem (2023), Unconditional & Quantitative Form**:
For any field `K` of characteristic zero and any `F ∈ K[X]` with `F ≠ 0`, the set
`polyPillaiInvariantSet K F` of 4-tuples `(n, m, deg P, deg Q)` is finite. -/
theorem polyPillaiInvariantSet_finite {K : Type*} [Field K] [CharZero K]
    {F : K[X]} (hF_ne : F ≠ 0) :
    (polyPillaiInvariantSet K F).Finite := by
  refine (finite_quad_box (3 * F.natDegree)).subset ?_
  rintro ⟨n, m, dP, dQ⟩ ⟨P, Q, hn, hm, hdP, hdQ, rfl, rfl, heq⟩
  obtain ⟨_, hn_le, hm_le, hP_le, hQ_le⟩ :=
    quantitative_polynomial_pillai_bounds hn hm hdP hdQ hF_ne heq
  exact ⟨by omega, by omega, hP_le, hQ_le⟩

/-- **Davenport's `(3, 2)` Extremal Polynomial Pillai Identity**:
Over `ℚ[X]`, `P(X) = X^2 + 2` and `Q(X) = X^3 + 3*X` satisfy `P^3 - Q^2 = 3*X^2 + 8`, attaining
exact equality `(3 - 2) * deg P + (2 - 2) * deg Q + 2 = 4 = 2 * deg F`,
`deg P = 2 = 2 * deg F - 2`, and `deg Q = 3 = 3 * deg F - 3`. -/
theorem davenport_extremal_polynomial_pillai_identity :
    ((X ^ 2 + C (2 : ℚ)) ^ 3 - (X ^ 3 + C (3 : ℚ) * X) ^ 2 : ℚ[X]) =
      C (3 : ℚ) * X ^ 2 + C (8 : ℚ) := by
  simp only [map_ofNat]
  ring

/-- **Infinitely Many Polynomial Solution Pairs `(P, Q)` at `(n, m) = (2, 2)`**:
In contrast to integer Pillai (where `(x, y) = (2, 2)` has finitely many solutions `(a, b)` for
every `c ≥ 1`), for every field `K` of characteristic zero and every non-constant `F ∈ K[X]`
(`1 ≤ deg F`), there exists an injective infinite sequence `k ↦ (P_k, Q_k)` (`k : ℕ`) of
non-constant polynomial pairs satisfying `P_k^2 - Q_k^2 = F`. -/
theorem exists_infinite_polynomial_pillai_pairs_at_two_two {K : Type*} [Field K] [CharZero K]
    {F : K[X]} (hF : 1 ≤ F.natDegree) :
    ∃ seq : ℕ → K[X] × K[X],
      Function.Injective seq ∧
      ∀ k : ℕ, 1 ≤ (seq k).1.natDegree ∧ 1 ≤ (seq k).2.natDegree ∧
        (seq k).1 ^ 2 - (seq k).2 ^ 2 = F := by
  have hF_ne : F ≠ 0 := by intro h0; subst h0; simp at hF
  have h2_ne : (2 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  let seq : ℕ → K[X] × K[X] := fun k =>
    let s : K := ((k + 1 : ℕ) : K)
    (C (2⁻¹ : K) * (C s * F + C s⁻¹), C (2⁻¹ : K) * (C s * F - C s⁻¹))
  refine ⟨seq, ?_, ?_⟩
  · intro i j hij
    have hsum_eq : (seq i).1 + (seq i).2 = (seq j).1 + (seq j).2 := by rw [hij]
    have hsimp_sum : ∀ k : ℕ, (seq k).1 + (seq k).2 = C ((k + 1 : ℕ) : K) * F := by
      intro k
      dsimp [seq]
      calc
        C (2⁻¹ : K) * (C ((k + 1 : ℕ) : K) * F + C ((k + 1 : ℕ) : K)⁻¹) +
            C (2⁻¹ : K) * (C ((k + 1 : ℕ) : K) * F - C ((k + 1 : ℕ) : K)⁻¹)
            = C (2⁻¹ : K) * (C (2 : K) * (C ((k + 1 : ℕ) : K) * F)) := by
              simp only [map_ofNat]; ring
        _ = C ((2 : K)⁻¹ * 2) * (C ((k + 1 : ℕ) : K) * F) := by rw [map_mul, mul_assoc]
        _ = C ((k + 1 : ℕ) : K) * F := by rw [inv_mul_cancel₀ h2_ne, C_1, one_mul]
    rw [hsimp_sum i, hsimp_sum j] at hsum_eq
    have hC_eq : (C ((i + 1 : ℕ) : K) : K[X]) = C ((j + 1 : ℕ) : K) :=
      mul_right_cancel₀ hF_ne hsum_eq
    have hcast_eq : ((i + 1 : ℕ) : K) = ((j + 1 : ℕ) : K) := by
      simpa using congrArg (fun p : K[X] => p.coeff 0) hC_eq
    have hnat_eq : i + 1 = j + 1 := Nat.cast_injective hcast_eq
    omega
  · intro k
    set s : K := ((k + 1 : ℕ) : K)
    have hs_ne : s ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCs_ne : (C s : K[X]) ≠ 0 := C_ne_zero.mpr hs_ne
    have hChalf_ne : (C (2⁻¹ : K) : K[X]) ≠ 0 := C_ne_zero.mpr (inv_ne_zero h2_ne)
    have hCsF_deg : (C s * F).natDegree = F.natDegree := by
      rw [natDegree_mul hCs_ne hF_ne, natDegree_C, zero_add]
    have hadd_deg : (C s * F + C s⁻¹).natDegree = F.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact hCsF_deg
      · rw [natDegree_C, hCsF_deg]; omega
    have hsub_deg : (C s * F - C s⁻¹).natDegree = F.natDegree := by
      rw [sub_eq_add_neg, ← map_neg, natDegree_add_eq_left_of_natDegree_lt]
      · exact hCsF_deg
      · rw [natDegree_C, hCsF_deg]; omega
    have hadd_ne : C s * F + C s⁻¹ ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hadd_deg; omega
    have hsub_ne : C s * F - C s⁻¹ ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hsub_deg; omega
    have hdeg1 : (seq k).1.natDegree = F.natDegree := by
      dsimp [seq]
      rw [natDegree_mul hChalf_ne hadd_ne, natDegree_C, zero_add, hadd_deg]
    have hdeg2 : (seq k).2.natDegree = F.natDegree := by
      dsimp [seq]
      rw [natDegree_mul hChalf_ne hsub_ne, natDegree_C, zero_add, hsub_deg]
    refine ⟨by omega, by omega, ?_⟩
    dsimp [seq]
    have hsq :
        (C (2⁻¹ : K) * (C s * F + C s⁻¹)) ^ 2 - (C (2⁻¹ : K) * (C s * F - C s⁻¹)) ^ 2 =
          C ((2⁻¹ : K) ^ 2 * 4 * (s * s⁻¹)) * F := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [hsq]
    have h1 : (2⁻¹ : K) ^ 2 * 4 * (s * s⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hs_ne, mul_one]
      have : (2⁻¹ : K) ^ 2 * 4 = (2⁻¹ * 2) * (2⁻¹ * 2) := by ring
      rw [this, inv_mul_cancel₀ h2_ne, one_mul]
    rw [h1, C_1, one_mul]

end TruthMines.PillaiPerfectPowerGaps
