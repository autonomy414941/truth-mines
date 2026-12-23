module

public import TruthMines.ThermalPressure.Passage

/-!
# Weighted column norms and errors in thermal averages
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Mean square column norm on the full thermal state. -/
def thermalSq (p : ℕ) (A : H →L[ℂ] H) : ℝ := (T.pair p 0 0 A).re

theorem thermalSq_sum (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun i => T.mass p i * ‖A (T.basis i)‖ ^ 2) (thermalSq T p A) :=
  columns_sum T hp A

theorem thermalSq_weights (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (T.weight p 0 0 A) (thermalSq T p A) :=
  (T.lehmann (by simpa using hp) A).1

theorem thermalSq_nonneg (hp : 0 < p) (A : H →L[ℂ] H) : 0 ≤ thermalSq T p A :=
  (thermalSq_weights T hp A).tsum_eq ▸ tsum_nonneg (T.weight_nonneg hp 0 0 A)

theorem thermalSq_le (hp : 0 < p) (A : H →L[ℂ] H) : thermalSq T p A ≤ ‖A‖^2 := by
  simpa only [one_mul] using hasSum_le (fun i =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (show ‖A (T.basis i)‖ ≤ ‖A‖ from
      (A.le_opNorm _).trans (by rw [T.basis.orthonormal.norm_eq_one, mul_one])) 2)
      (T.mass_nonneg hp i)) (thermalSq_sum T hp A) ((T.hasSum_mass hp).mul_right (‖A‖^2))

theorem thermalSq_product (hp : 0 < p) (A B : H →L[ℂ] H) :
    thermalSq T p (A*B) ≤ ‖A‖^2 * thermalSq T p B := by
  refine hasSum_le (fun i => ?_) (thermalSq_sum T hp (A*B))
    ((thermalSq_sum T hp B).mul_left (‖A‖^2))
  rw [mul_apply_eq_comp, mul_left_comm (‖A‖^2)]
  apply mul_le_mul_of_nonneg_left _ (T.mass_nonneg hp _)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (A.le_opNorm (B (T.basis i))) 2

theorem triangle_sq {X : Type*} [SeminormedAddCommGroup X] (x y : X)
    {u : ℝ} (hu : 0 < u) :
    ‖x + y‖^2 ≤ (1+u)*‖x‖^2 + (1+u⁻¹)*‖y‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  apply le_of_mul_le_mul_left _ hu
  field_simp
  nlinarith [sq_nonneg (u * ‖x‖ - ‖y‖)]

theorem thermalSq_add (hp : 0 < p) (A B : H →L[ℂ] H) {u : ℝ} (hu : 0 < u) :
    thermalSq T p (A+B) ≤ (1+u)*thermalSq T p A + (1+u⁻¹)*thermalSq T p B := by
  refine hasSum_le (fun i => ?_) (thermalSq_sum T hp _)
    (((thermalSq_sum T hp A).mul_left (1+u)).add ((thermalSq_sum T hp B).mul_left (1+u⁻¹)))
  rw [add_apply, mul_left_comm (1+u), mul_left_comm (1+u⁻¹), ← mul_add]
  exact mul_le_mul_of_nonneg_left (triangle_sq _ _ hu) (T.mass_nonneg hp _)

theorem thermalSq_double (hp : 0 < p) (A B : H →L[ℂ] H) :
    thermalSq T p (A+B) ≤ 2*thermalSq T p A + 2*thermalSq T p B := by
  simpa only [inv_one, one_add_one_eq_two] using thermalSq_add T hp A B one_pos

theorem thermalSq_neg (hp : 0 < p) (A : H →L[ℂ] H) : thermalSq T p (-A) = thermalSq T p A := by
  refine (thermalSq_sum T hp (-A)).unique ?_
  exact (thermalSq_sum T hp A).congr_fun (fun _ => by simp)

end TruthMines.ThermalPressure
