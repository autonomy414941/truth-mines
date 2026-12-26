-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Prescription/TwistPolyRoots.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Local.Coefficient

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

def recipPowerSum (P : ℂ[X]) (k : ℕ) : ℂ := (P.roots.map fun r => r⁻¹ ^ k).sum

theorem norm_sq_one_sub_mul_sub (z T : ℂ) :
    ‖1 - z * T‖ ^ 2 - ‖T - conj z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖T‖ ^ 2) := by
  have h : (((‖1 - z * T‖ ^ 2 - ‖T - conj z‖ ^ 2 : ℝ)) : ℂ) =
      (((1 - ‖z‖ ^ 2) * (1 - ‖T‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
    simp only [map_sub, map_mul, map_one, Complex.conj_conj]
    ring
  exact_mod_cast h

theorem sum_map_toList (s : Multiset ℂ) (g : ℂ → ℂ) : (s.toList.map g).sum = (s.map g).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

theorem eq_linearFactors_roots {P : ℂ[X]} (hP : P.coeff 0 = 1) :
    P = linearFactors (P.roots.map Inv.inv).toList := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hcard : Multiset.card P.roots = P.natDegree :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hnz : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have := (mem_roots hP0).mp hr
    rw [IsRoot, ← coeff_zero_eq_eval_zero, hP] at this
    exact one_ne_zero this
  have hfac : ∀ r ∈ P.roots, (X - C r : ℂ[X]) = C (-r) * (1 - C r⁻¹ * X) := by
    intro r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz r hr)]
    simp only [map_neg, C_1, neg_mul, one_mul, sub_neg_eq_add]
    ring
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [Multiset.map_congr rfl hfac, Multiset.prod_map_mul] at hprod
  have hL : linearFactors (P.roots.map Inv.inv).toList =
      (P.roots.map fun r => 1 - C r⁻¹ * X).prod := by
    rw [linearFactors, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
      Multiset.map_map]
    rfl
  rw [hL]
  set Q := (P.roots.map fun r => 1 - C r⁻¹ * X).prod
  have hQ0 : Q.coeff 0 = 1 := by
    simp [Q, coeff_zero_eq_eval_zero, eval_multiset_prod]
  have hc : (P.roots.map fun r => (C (-r) : ℂ[X])).prod = C (P.roots.map fun r => -r).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  set c := (P.roots.map fun r => -r).prod
  have hPQ : P = C (P.leadingCoeff * c) * Q := by
    rw [C_mul, mul_assoc, ← hc]
    exact hprod.symm
  have hc1 : P.leadingCoeff * c = 1 := by
    have := congrArg (fun R : ℂ[X] => R.coeff 0) hPQ
    simp only [coeff_C_mul, hQ0, mul_one, hP] at this
    exact this.symm
  rw [hc1, C_1, one_mul] at hPQ
  exact hPQ

theorem recipPowerSum_eq_coeff {P : ℂ[X]} (hP : P.coeff 0 = 1) {k : ℕ} (hk : 1 ≤ k) :
    recipPowerSum P k = -PowerSeries.coeff (k - 1) (d⁄dX (P : ℂ⟦X⟧) * (P : ℂ⟦X⟧)⁻¹) := by
  set l := (P.roots.map Inv.inv).toList with hl
  have hPl := eq_linearFactors_roots hP
  have hc : PowerSeries.constantCoeff (P : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hP]
  have h1 := derivative_logFactors_mul l
  rw [← hPl] at h1
  have h2 : d⁄dX (logFactors l) = d⁄dX (P : ℂ⟦X⟧) * (P : ℂ⟦X⟧)⁻¹ := by
    rw [← h1, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero), mul_one]
  rw [← h2, PowerSeries.coeff_derivative, Nat.sub_add_cancel hk]
  simp only [logFactors, PowerSeries.coeff_mk, show k ≠ 0 by omega, ↓reduceIte]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcast : ((k - 1 : ℕ) : ℂ) + 1 = k := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  rw [hcast, div_mul_cancel₀ _ hk0, neg_neg, hl, sum_map_toList, Multiset.map_map]
  rfl

end TruthMines.Results.TwistPatterns.LocalTheory
