-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Artin/Blaschke.lean. Bound power sums for arbitrary polynomials of equal degree.
module

public import TruthMines.Results.TwistPatterns.Local.PowerSum

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

theorem multichoose_le (a j : ℕ) (ha : 1 ≤ a) : (a.multichoose j : ℝ) ≤ (1 + j : ℝ) ^ a := by
  rw [Nat.multichoose_eq]
  have e : a + j - 1 = j + (a - 1) := by omega
  rw [e, Nat.choose_symm_add]
  have h := Nat.choose_add_le_add_one_pow j (a - 1)
  calc ((j + (a - 1)).choose (a - 1) : ℝ) ≤ (((j + 1) ^ (a - 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (((j + 1) ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    _ = (1 + (j : ℝ)) ^ a := by push_cast; ring

theorem norm_coeff_mul_le {F G : ℂ⟦X⟧} {m : ℕ} {a b : ℝ}
    (hF : ∀ i ≤ m, ‖PowerSeries.coeff i F‖ ≤ a) (hG : ∀ j ≤ m, ‖PowerSeries.coeff j G‖ ≤ b)
    (ha : 0 ≤ a) : ‖PowerSeries.coeff m (F * G)‖ ≤ (m + 1) * (a * b) := by
  rw [PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x ∈ antidiagonal m,
      ‖PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G‖ ≤ a * b := by
    intro x hx
    have hx' := mem_antidiagonal.mp hx
    rw [norm_mul]
    exact mul_le_mul (hF _ (by omega)) (hG _ (by omega)) (norm_nonneg _) ha
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  rfl


/-- A coefficientwise perturbation of a unitary polynomial gives a
polynomial-in-k perturbation of its k-th reciprocal power sum. -/
theorem powerSum_lip {P P' : ℂ[X]} (hP : UnitPoly P) (hP' : UnitPoly P')
    {D k : ℕ} (hdeg : P.natDegree = D) (hdeg' : P'.natDegree = D) (hD1 : 1 ≤ D)
    (hk : 1 ≤ k) {K : ℝ} (hK0 : 0 ≤ K) (hKc : ∀ j, ‖P'.coeff j - P.coeff j‖ ≤ K) :
    ‖recipPowerSum P k - recipPowerSum P' k‖ ≤
      (2 ^ D + 1) * (k : ℝ) ^ (2 * D + 3) * K := by
  have hKc' : ∀ j, ‖P.coeff j - P'.coeff j‖ ≤ K := fun j => by
    rw [norm_sub_rev]; exact hKc j
  rw [recipPowerSum_eq_coeff hP.coeff_zero hk, recipPowerSum_eq_coeff hP'.coeff_zero hk,
    show ∀ a b : ℂ, -a - -b = -(a - b) from fun a b => by ring, norm_neg, ← map_sub]
  have e : d⁄dX (P : ℂ⟦X⟧) * (P : ℂ⟦X⟧)⁻¹ - d⁄dX (P' : ℂ⟦X⟧) * (P' : ℂ⟦X⟧)⁻¹ =
      d⁄dX (P : ℂ⟦X⟧) * ((P : ℂ⟦X⟧)⁻¹ - (P' : ℂ⟦X⟧)⁻¹) +
        d⁄dX ((P : ℂ⟦X⟧) - (P' : ℂ⟦X⟧)) * (P' : ℂ⟦X⟧)⁻¹ := by
    rw [map_sub]; ring
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : ∀ i ≤ k - 1, (i : ℝ) + 1 ≤ k := by
    intro i hi
    have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hi
    linarith
  have b1 : ∀ i ≤ k - 1, ‖PowerSeries.coeff i (d⁄dX (P : ℂ⟦X⟧))‖ ≤ 2 ^ D * k := by
    intro i hi'
    rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, norm_mul]
    have h1 := hP.coeff_le_two_pow (i + 1)
    rw [hdeg] at h1
    have h2 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by norm_cast
    rw [h2]
    exact mul_le_mul h1 (hi i hi') (by positivity) (by positivity)
  have b2 : ∀ j ≤ k - 1, ‖PowerSeries.coeff j ((P : ℂ⟦X⟧)⁻¹ - (P' : ℂ⟦X⟧)⁻¹)‖ ≤
      K * (k : ℝ) ^ (2 * D + 1) := by
    intro j hj
    rw [map_sub]
    refine (norm_inv_sub_le hP hP' hKc j).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [hdeg, hdeg', show D + D + 1 = 2 * D + 1 by ring]
    refine (multichoose_le _ _ (by omega)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith [hi j hj]) _
  have b3 : ∀ i ≤ k - 1, ‖PowerSeries.coeff i (d⁄dX ((P : ℂ⟦X⟧) - (P' : ℂ⟦X⟧)))‖ ≤ K * k := by
    intro i hi'
    rw [PowerSeries.coeff_derivative, map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, norm_mul]
    have h2 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by norm_cast
    rw [h2]
    exact mul_le_mul (hKc' (i + 1)) (hi i hi') (by positivity) hK0
  have b4 : ∀ j ≤ k - 1, ‖PowerSeries.coeff j ((P' : ℂ⟦X⟧)⁻¹)‖ ≤ (k : ℝ) ^ D := by
    intro j hj
    refine (hP'.inverse_bound j).trans ?_
    rw [hdeg']
    refine (multichoose_le _ _ hD1).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith [hi j hj]) _
  rw [e, map_add]
  refine (norm_add_le _ _).trans ?_
  have t1 := norm_coeff_mul_le b1 b2 (by positivity)
  have t2 := norm_coeff_mul_le b3 b4 (by positivity)
  rw [hk1] at t1 t2
  have hp1 : (k : ℝ) ^ (D + 2) ≤ (k : ℝ) ^ (2 * D + 3) := pow_le_pow_right₀ hkr (by omega)
  have e1 : (k : ℝ) * (2 ^ D * k * (K * k ^ (2 * D + 1))) =
      2 ^ D * K * k ^ (2 * D + 3) := by ring
  have e2 : (k : ℝ) * (K * k * k ^ D) = K * k ^ (D + 2) := by ring
  rw [e1] at t1
  rw [e2] at t2
  have hKk : K * (k : ℝ) ^ (D + 2) ≤ K * k ^ (2 * D + 3) := mul_le_mul_of_nonneg_left hp1 hK0
  calc _ ≤ 2 ^ D * K * (k : ℝ) ^ (2 * D + 3) + K * k ^ (2 * D + 3) := by linarith
    _ = _ := by ring

end TruthMines.Results.TwistPatterns.LocalTheory
