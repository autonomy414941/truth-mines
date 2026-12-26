-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Artin/LocalData, Blaschke.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Local.Lipschitz

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

theorem norm_recipPowerSum_le {P : ℂ[X]} (hP : UnitPoly P) (k : ℕ) :
    ‖recipPowerSum P k‖ ≤ P.natDegree := by
  unfold recipPowerSum
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    have hn := hP.unit_root r ((mem_roots hP.ne_zero).mp hr)
    simp [hn]
  · rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    exact_mod_cast card_roots' _

theorem recipPowerSum_conj {P : ℂ[X]} (h : P.roots.map (starRingEnd ℂ) = P.roots) (k : ℕ) :
    conj (recipPowerSum P k) = recipPowerSum P k := by
  unfold recipPowerSum
  conv_rhs => rw [← h]
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp [map_inv₀, map_pow]
theorem logderiv_low {P R F : ℂ⟦X⟧} {m : ℕ} (hP : PowerSeries.constantCoeff P = 1)
    (hR : PowerSeries.constantCoeff R = 1) (h : P = R + PowerSeries.X ^ (m + 1) * F) {j : ℕ}
    (hj : j < m) :
    PowerSeries.coeff j (d⁄dX P * P⁻¹) = PowerSeries.coeff j (d⁄dX R * R⁻¹) := by
  have hPP : P⁻¹ * P = 1 := PowerSeries.inv_mul_cancel P (by rw [hP]; exact one_ne_zero)
  have hRR : R⁻¹ * R = 1 := PowerSeries.inv_mul_cancel R (by rw [hR]; exact one_ne_zero)
  set Y : ℂ⟦X⟧ := PowerSeries.X
  have hinv : P⁻¹ = R⁻¹ - Y ^ (m + 1) * F * P⁻¹ * R⁻¹ := by
    apply inv_eq_of_mul_eq_one
    linear_combination R⁻¹ * h + hRR - (Y ^ (m + 1) * F * R⁻¹) * hPP
  have hd : d⁄dX P = d⁄dX R + Y ^ m * (((m : ℂ⟦X⟧) + 1) * F + Y * d⁄dX F) := by
    rw [h, map_add, Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have key : d⁄dX P * P⁻¹ = d⁄dX R * R⁻¹ + Y ^ m *
      ((((m : ℂ⟦X⟧) + 1) * F + Y * d⁄dX F) * (R⁻¹ - Y ^ (m + 1) * F * P⁻¹ * R⁻¹) -
        d⁄dX R * Y * F * P⁻¹ * R⁻¹) := by
    conv_lhs => rw [hd, hinv]
    ring
  rw [key, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

theorem coeff_logderiv_linearFactors (W : List ℂ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff (k - 1) (d⁄dX (linearFactors W : ℂ⟦X⟧) * (linearFactors W : ℂ⟦X⟧)⁻¹) =
      -(W.map fun w => w ^ k).sum := by
  have hc : PowerSeries.constantCoeff (linearFactors W : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      linearFactors_coeff_zero]
  have h1 := derivative_logFactors_mul W
  have h2 : d⁄dX (logFactors W) = d⁄dX (linearFactors W : ℂ⟦X⟧) * (linearFactors W : ℂ⟦X⟧)⁻¹ := by
    rw [← h1, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero), mul_one]
  rw [← h2, PowerSeries.coeff_derivative, Nat.sub_add_cancel hk]
  simp only [logFactors, PowerSeries.coeff_mk, show k ≠ 0 by omega, ↓reduceIte]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcast : ((k - 1 : ℕ) : ℂ) + 1 = k := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  rw [hcast, div_mul_cancel₀ _ hk0]

end TruthMines.Results.TwistPatterns.LocalTheory
