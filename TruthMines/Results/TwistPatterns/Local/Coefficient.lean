-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Prescription/UnitCircle.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Local.Inverse

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

theorem linearFactors_coeff_bound (α : List ℂ) (hα : ∀ a ∈ α, ‖a‖ = 1) (n : ℕ) :
    ‖(linearFactors α).coeff n‖ ≤ (α.length.choose n : ℝ) := by
  induction α generalizing n with
  | nil =>
    cases n <;> simp [linearFactors, coeff_one]
  | cons a α ih =>
    have ha := hα a (by simp)
    have hα' (b : ℂ) (hb : b ∈ α) := hα b (List.mem_cons_of_mem _ hb)
    cases n with
    | zero => simp
    | succ n =>
      change ‖((1 - C a * X) * linearFactors α).coeff (n+1)‖ ≤ _
      rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul,
        mul_comm X (linearFactors α), coeff_mul_X]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, ha, one_mul, List.length_cons, Nat.choose_succ_succ, Nat.cast_add]
      simpa [add_comm] using add_le_add (ih hα' n.succ) (ih hα' n)

theorem UnitPoly.coeff_bound {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖P.coeff n‖ ≤ (P.natDegree.choose n : ℝ) := by
  obtain ⟨α, hn, hu, he⟩ := hP.factorization
  rw [← hn, he]
  exact linearFactors_coeff_bound α hu n

theorem UnitPoly.coeff_le_two_pow {P : ℂ[X]} (hP : UnitPoly P) (n : ℕ) :
    ‖P.coeff n‖ ≤ 2 ^ P.natDegree :=
  (hP.coeff_bound n).trans (by exact_mod_cast Nat.choose_le_two_pow _ _)

theorem UnitPoly.mul {P Q : ℂ[X]} (hP : UnitPoly P) (hQ : UnitPoly Q) : UnitPoly (P * Q) := by
  refine ⟨by rw [mul_coeff_zero, hP.coeff_zero, hQ.coeff_zero, one_mul], ?_⟩
  intro z hz
  change (P * Q).eval z = 0 at hz
  rw [eval_mul, mul_eq_zero] at hz
  exact hz.elim (hP.unit_root z) (hQ.unit_root z)

theorem norm_inv_sub_le {P Q : ℂ[X]} (hP : UnitPoly P) (hQ : UnitPoly Q) {K : ℝ}
    (hK : ∀ j, ‖Q.coeff j - P.coeff j‖ ≤ K) (n : ℕ) :
    ‖PowerSeries.coeff n ((P : ℂ⟦X⟧)⁻¹) - PowerSeries.coeff n ((Q : ℂ⟦X⟧)⁻¹)‖ ≤
      K * ((P.natDegree + Q.natDegree + 1).multichoose n : ℝ) := by
  let U : ℂ⟦X⟧ := P
  let V : ℂ⟦X⟧ := Q
  have hU : U⁻¹ * U = 1 := PowerSeries.inv_mul_cancel U (by simp [U, hP.coeff_zero])
  have hV : V⁻¹ * V = 1 := PowerSeries.inv_mul_cancel V (by simp [V, hQ.coeff_zero])
  have hPQ := hP.mul hQ
  have hUV : U * V * (U * V)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    change PowerSeries.constantCoeff ((P : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)) ≠ 0
    rw [← Polynomial.coe_mul]
    simp [hP.coeff_zero, hQ.coeff_zero])
  have hdelta : U⁻¹ - V⁻¹ = (V-U) * (U*V)⁻¹ := by
    calc
      _ = ((U⁻¹ - V⁻¹) * (U*V)) * (U*V)⁻¹ := by rw [mul_assoc, hUV, mul_one]
      _ = _ := by
        rw [sub_mul, ← mul_assoc (U⁻¹) U V, mul_comm U V, ← mul_assoc (V⁻¹) V U,
          hU, hV, one_mul, one_mul]
  have hcoeff : PowerSeries.coeff n U⁻¹ - PowerSeries.coeff n V⁻¹ =
      ∑ ij ∈ antidiagonal n, (Q.coeff ij.1 - P.coeff ij.1) *
        PowerSeries.coeff ij.2 (((P * Q : ℂ[X]) : ℂ⟦X⟧)⁻¹) := by
    rw [← map_sub, hdelta, PowerSeries.coeff_mul]
    simp only [U, V, ← Polynomial.coe_mul, map_sub, Polynomial.coeff_coe]
  let D := P.natDegree + Q.natDegree
  have hdeg : (P * Q).natDegree = D := natDegree_mul hP.ne_zero hQ.ne_zero
  change ‖PowerSeries.coeff n U⁻¹ - PowerSeries.coeff n V⁻¹‖ ≤ _
  rw [hcoeff]
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, K * (D.multichoose ij.2 : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun ij _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hK ij.1) (by simpa only [hdeg] using hPQ.inverse_bound ij.2)
        (norm_nonneg _) ((norm_nonneg _).trans (hK 0))
    _ = _ := by
      rw [← mul_sum, ← Nat.sum_antidiagonal_swap]
      change K * (∑ ij ∈ antidiagonal n, (D.multichoose ij.1 : ℝ)) =
        K * ((D+1).multichoose n : ℝ)
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (D.multichoose i : ℝ)),
        ← Nat.cast_sum, Nat.sum_range_multichoose]
      simp only [Nat.multichoose_eq]
      rw [show D + 1 + n - 1 = n + D by omega, Nat.choose_symm_of_eq_add (add_comm n D)]

def logFactors (α : List ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else -((α.map fun a => a ^ n).sum) / n

theorem logFactors_cons (a : ℂ) (α : List ℂ) :
    logFactors (a :: α) = logFactors [a] + logFactors α := by
  ext n
  simp only [logFactors, PowerSeries.coeff_mk, map_add, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, add_zero]
  split_ifs <;> ring

theorem derivative_logFactors_single (a : ℂ) :
    d⁄dX (logFactors [a]) = PowerSeries.C (-a) * geometricFactor a := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [logFactors, geometricFactor, PowerSeries.coeff_mk, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Nat.succ_ne_zero, ite_false]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.cast_succ]
  field_simp
  ring

theorem derivative_logFactors_mul (α : List ℂ) :
    d⁄dX (logFactors α) * (linearFactors α : ℂ⟦X⟧) = d⁄dX (linearFactors α : ℂ⟦X⟧) := by
  induction α with
  | nil =>
    have h0 : logFactors [] = 0 := by ext n; simp [logFactors]
    simp [h0, linearFactors]
  | cons a α ih =>
    rw [logFactors_cons, linearFactors_cons, Polynomial.coe_mul, map_add, Derivation.leibniz,
      derivative_logFactors_single]
    have hg := geometricFactor_mul a
    have hd : d⁄dX (((1 - C a * X : ℂ[X]) : ℂ⟦X⟧)) = PowerSeries.C (-a) := by
      rw [PowerSeries.derivative_coe]
      simp
    rw [hd]
    simp only [smul_eq_mul]
    calc (PowerSeries.C (-a) * geometricFactor a + d⁄dX (logFactors α)) *
          ((((1 - C a * X : ℂ[X])) : ℂ⟦X⟧) * (linearFactors α : ℂ⟦X⟧))
        = PowerSeries.C (-a) * (geometricFactor a * (((1 - C a * X : ℂ[X])) : ℂ⟦X⟧)) *
            (linearFactors α : ℂ⟦X⟧) +
          (d⁄dX (logFactors α) * (linearFactors α : ℂ⟦X⟧)) *
            (((1 - C a * X : ℂ[X])) : ℂ⟦X⟧) := by ring
      _ = _ := by rw [hg, ih]; ring

end TruthMines.Results.TwistPatterns.LocalTheory
